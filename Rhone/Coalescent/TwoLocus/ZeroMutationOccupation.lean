/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.PolynomialMeanComparison
public import Rhone.Diffusion.TwoLocus.AlleleOccupationTest

/-! # Uniform occupation bounds at zero mutation -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Topology
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

noncomputable def twoLocusTimeOccupation
    (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)) (T : ℝ) :
    Measure (ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ)) :=
  (volume.restrict (Ioc 0 T)).prod P

private theorem eval_allelePolynomial (x : Fin KA × Fin KB → ℝ)
    (q : MvPolynomial (Fin KA × Fin KB) ℝ) (p : Polynomial ℝ) :
    eval x (p.eval₂ C q) = p.eval (eval x q) := by
  induction p using Polynomial.induction_on with
  | C r => simp
  | add r s hr hs => simp [Polynomial.eval₂_add, hr, hs]
  | monomial n r ih => simp

theorem IsTwoLocusProcessLaw.rare_allele_occupation_le
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (q : MvPolynomial (Fin KA × Fin KB) ℝ)
    (hunit : ∀ x : gameteSimplex KA KB, eval x.val q ∈ Icc (0 : ℝ) 1)
    (n : ℕ)
    (hdrift : ∀ x : gameteSimplex KA KB,
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q) ≤ (n + 1 : ℝ) / 2 * eval x.val q)
    (hpoly : ∀ (x : gameteSimplex KA KB) (p : Polynomial ℝ),
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C q)) =
        p.derivative.eval (eval x.val q) *
          eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ q) +
        p.derivative.derivative.eval (eval x.val q) * (eval x.val q * (1 - eval x.val q)))
    {T : ℝ} (hT : 0 ≤ T) :
    twoLocusTimeOccupation P T {p | eval (p.2 p.1.toNNReal) q ∈ Ioc (0 : ℝ) (1 / 2)} ≤
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  let E := ℝ × C(ℝ≥0, Fin KA × Fin KB → ℝ)
  let M := twoLocusTimeOccupation P T
  let x (z : E) := z.2 z.1.toNNReal
  let y (z : E) := eval (x z) q
  let S : Set E := y ⁻¹' Ioc 0 (1 / 2)
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsFiniteMeasure M := by
    dsimp only [M, twoLocusTimeOccupation]
    infer_instance
  have hx : Continuous x :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  have hy : Continuous y := (MvPolynomial.continuous_eval q).comp hx
  have hS : MeasurableSet S := hy.measurable measurableSet_Ioc
  have hsupport : ∀ᵐ z ∂M, x z ∈ gameteSimplex KA KB := by
    change ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod P, x z ∈ gameteSimplex KA KB
    exact ((Measure.quasiMeasurePreserving_snd).ae hP.mem).mono fun z hz => hz _
  let R (m : ℕ) (z : E) : ℝ :=
    (1 / 2 : ℝ) * (1 - y z) ^ (n + 1) * (1 - (1 - y z) ^ m)
  have hRcont (m : ℕ) : Continuous (R m) := by
    dsimp only [R]
    exact (continuous_const.mul ((continuous_const.sub hy).pow _)).mul
      (continuous_const.sub ((continuous_const.sub hy).pow m))
  have hR0 (m : ℕ) : 0 ≤ᵐ[M] R m := by
    filter_upwards [hsupport] with z hz
    have hb := hunit ⟨x z, hz⟩
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hb.2) _))
      (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hb.2) (sub_le_self 1 hb.1)))
  have hRle (m : ℕ) : R m ≤ᵐ[M] fun _ => 1 := by
    filter_upwards [hsupport] with z hz
    have hb := hunit ⟨x z, hz⟩
    have h0 : 0 ≤ 1 - y z := sub_nonneg.mpr hb.2
    have h1 : 1 - y z ≤ 1 := sub_le_self 1 hb.1
    have htail : 1 - (1 - y z) ^ m ≤ 1 := sub_le_self 1 (pow_nonneg h0 _)
    change (1 / 2 : ℝ) * (1 - y z) ^ (n + 1) * (1 - (1 - y z) ^ m) ≤ 1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (by norm_num))
      htail (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (by positivity)).trans (by norm_num)
  have hInt (m : ℕ) : ∫⁻ z, ENNReal.ofReal (R m z) ∂M ≤ 1 := by
    let p := alleleOccupationTest n m
    let f := p.eval₂ C q
    let g := twoLocusGenerator θA θB ρ πA πB i₀ σ f
    have hG : Integrable (fun z : E => eval (x z) g) M := by
      obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex g
      refine Integrable.of_bound
        ((MvPolynomial.continuous_eval g).comp hx).aestronglyMeasurable B ?_
      exact hsupport.mono fun z hz => hB _ hz
    have hR : Integrable (R m) M := by
      refine Integrable.of_bound (hRcont m).aestronglyMeasurable 1 ?_
      filter_upwards [hR0 m, hRle m] with z hz0 hz1
      rw [Real.norm_eq_abs, abs_of_nonneg hz0]
      exact hz1
    have hcomp : R m ≤ᵐ[M] fun z => eval (x z) g := by
      filter_upwards [hsupport] with z hz
      have hh := alleleOccupationTest_generator_lower n m (hunit ⟨x z, hz⟩) (hdrift ⟨x z, hz⟩)
      exact hh.trans_eq (hpoly ⟨x z, hz⟩ p).symm
    have hf0 : 0 ≤ twoLocusPolynomialMean P f 0 := by
      apply integral_nonneg_of_ae
      filter_upwards [hP.mem] with w hw
      rw [show eval (w (0 : ℝ).toNNReal) f = p.eval (eval (w (0 : ℝ).toNNReal) q) from
        eval_allelePolynomial _ q p]
      exact (alleleOccupationTest_eval_mem_unitInterval n m (hunit ⟨_, hw _⟩)).1
    have hfT : twoLocusPolynomialMean P f T ≤ 1 := by
      have hI : Integrable (fun w : C(ℝ≥0, Fin KA × Fin KB → ℝ) => eval (w T.toNNReal) f) P := by
        refine Integrable.of_bound
          ((MvPolynomial.continuous_eval f).comp
            (continuous_eval_const T.toNNReal)).aestronglyMeasurable
          1 ?_
        filter_upwards [hP.mem] with w hw
        rw [Real.norm_eq_abs, eval_allelePolynomial]
        have h := alleleOccupationTest_eval_mem_unitInterval n m (hunit ⟨_, hw T.toNNReal⟩)
        rw [abs_of_nonneg h.1]
        exact h.2
      have hi := integral_mono_ae hI (integrable_const (1 : ℝ)) (by
        filter_upwards [hP.mem] with w hw
        change eval (w T.toNNReal) f ≤ 1
        rw [show eval (w T.toNNReal) f = p.eval (eval (w T.toNNReal) q) from
          eval_allelePolynomial _ q p]
        exact (alleleOccupationTest_eval_mem_unitInterval n m (hunit ⟨_, hw T.toNNReal⟩)).2)
      simpa only [twoLocusPolynomialMean, integral_const, probReal_univ, one_smul] using hi
    have hEq : (∫ z, eval (x z) g ∂M) =
        ∫ u in (0 : ℝ)..T, twoLocusPolynomialMean P g u := by
      rw [intervalIntegral.integral_of_le hT]
      exact integral_prod (fun z : E => eval (x z) g) hG
    have hDyn := hP.polynomialMean_eq_initial_add_integral f hT
    change twoLocusPolynomialMean P f T = twoLocusPolynomialMean P f 0 +
      ∫ u in (0 : ℝ)..T, twoLocusPolynomialMean P g u at hDyn
    have hsum : (∫ z, eval (x z) g ∂M) ≤ 1 := by
      rw [hEq]
      linarith only [hDyn, hf0, hfT]
    rw [← ofReal_integral_eq_lintegral_ofReal hR (hR0 m)]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      ((integral_mono_ae hR hG hcomp).trans hsum)
  let L (z : E) : ℝ≥0∞ := if 0 < y z then ENNReal.ofReal ((1 / 2 : ℝ) * (1 - y z) ^ (n + 1)) else 0
  have hLim : ∀ᵐ z ∂M, Tendsto (fun m => ENNReal.ofReal (R m z)) atTop (𝓝 (L z)) := by
    filter_upwards [hsupport] with z hz
    have hb := hunit ⟨x z, hz⟩
    by_cases hpos : 0 < y z
    · have hpow : Tendsto (fun m : ℕ => (1 - y z) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hb.2) (by linarith)
      have h := (tendsto_const_nhds (x := (1 / 2 : ℝ) * (1 - y z) ^ (n + 1))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
      simp only [sub_zero, mul_one] at h
      simpa only [L, hpos, ite_true, R, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto _).comp h
    · have hzero : y z = 0 := le_antisymm (le_of_not_gt hpos) hb.1
      simp [R, L, hzero]
  have hdom : ∀ m, (fun z => ENNReal.ofReal (R m z)) ≤ᵐ[M] fun _ => 1 := by
    intro m
    filter_upwards [hRle m] with z hz
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hz
  have hLimInt := tendsto_lintegral_of_dominated_convergence (μ := M) (fun _ => 1)
    (fun m => (hRcont m).measurable.ennreal_ofReal) hdom (by simp) hLim
  have hL : (∫⁻ z, L z ∂M) ≤ 1 := le_of_tendsto hLimInt (Eventually.of_forall hInt)
  let c := ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hpoint (z : E) : S.indicator (fun _ => c) z ≤ L z := by
    by_cases hz : z ∈ S
    · have hp : y z ∈ Ioc (0 : ℝ) (1 / 2) := hz
      rw [indicator_of_mem hz]
      simp only [L, hp.1, ite_true]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ (1 / 2 : ℝ) (n + 1), mul_comm ((1 / 2 : ℝ) ^ (n + 1))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hp.2]) _) (by norm_num)
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hcS : c * M S ≤ 1 := by
    have hl := (lintegral_mono hpoint).trans hL
    rwa [lintegral_indicator_const hS] at hl
  have hinv : c⁻¹ * (c * M S) ≤ c⁻¹ * 1 := mul_le_mul_right hcS _
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hctop, one_mul, mul_one] at hinv
  exact hinv

theorem IsTwoLocusProcessLaw.rare_locusA_allele_occupation_le_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hπB : ∑ j, πB j = 1) (a : Fin KA) (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2)
    {T : ℝ} (hT : 0 ≤ T) :
    twoLocusTimeOccupation P T
      {p | eval (p.2 p.1.toNNReal) (margA (KB := KB) a) ∈ Ioc (0 : ℝ) (1 / 2)} ≤
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  apply hP.rare_allele_occupation_le (margA (KB := KB) a)
    (fun x => eval_margA_mem_unitInterval x a) n _
    (fun x p => eval_twoLocusGenerator_margAPolynomial a x.val p) hT
  intro x
  have hb := (eval_twoLocusGenerator_margA_zero_weight_bounds (fun _ => 0) hπB
    i₀ a σ rfl x (θA := 0) (θB := θB) (ρ := ρ)).2
  have hle : eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ (margA (KB := KB) a)) ≤
      |σ| * eval x.val (margA (KB := KB) a) := by
    simpa [twoLocusGenerator, neutralGenerator, neutralDrift] using hb
  exact hle.trans (mul_le_mul_of_nonneg_right hn (eval_margA_mem_unitInterval x a).1)

theorem IsTwoLocusProcessLaw.rare_locusB_allele_occupation_le_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (b : Fin KB) (n : ℕ) (hn : |σ| ≤ (n + 1 : ℝ) / 2)
    {T : ℝ} (hT : 0 ≤ T) :
    twoLocusTimeOccupation P T
      {p | eval (p.2 p.1.toNNReal) (margB (KA := KA) b) ∈ Ioc (0 : ℝ) (1 / 2)} ≤
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)))⁻¹ := by
  apply hP.rare_allele_occupation_le (margB (KA := KA) b)
    (fun x => eval_margB_mem_unitInterval x b) n _
    (fun x p => eval_twoLocusGenerator_margBPolynomial b x.val p) hT
  intro x
  have hb := (eval_twoLocusGenerator_margB_zero_weight_bounds (fun _ => 0) hπA
    i₀ b σ rfl x (θA := θA) (θB := 0) (ρ := ρ)).2
  have hle : eval x.val (twoLocusGenerator θA 0 ρ πA πB i₀ σ (margB (KA := KA) b)) ≤
      |σ| * eval x.val (margB (KA := KA) b) := by
    simpa [twoLocusGenerator, neutralGenerator, neutralDrift] using hb
  exact hle.trans (mul_le_mul_of_nonneg_right hn (eval_margB_mem_unitInterval x b).1)

end Rhone.Coalescent
