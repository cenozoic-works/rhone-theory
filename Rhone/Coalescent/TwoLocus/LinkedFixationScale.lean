/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.FixedFaceMixtureConvergence
public import Rhone.Diffusion.TwoLocus.LinkedFixationGenerator
public import Rhone.Diffusion.WrightFisher.EntropyProduction

/-! # Fixation probability from a smooth scalar linkage correction -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped NNReal

variable {KA KB : ℕ} {ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

local notation "G" => Fin KA × Fin KB
local notation "Path" => C(ℝ≥0, G → ℝ)
local notation "Poly" => MvPolynomial G ℝ
local notation "L" => twoLocusGenerator 0 0 ρ πA πB i₀ σ

noncomputable def twoLocusLinkedFixationObservable (i : Fin KA) (b : Fin KB)
    (f : ℝ → ℝ) (x : G → ℝ) : ℝ :=
  eval x (margB b) + eval x (twoLocusMarkerLDPolynomial i b) * f (eval x (margA i))

theorem continuous_twoLocusLinkedFixationObservable (i : Fin KA) (b : Fin KB)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (twoLocusLinkedFixationObservable i b f) :=
  (MvPolynomial.continuous_eval _).add
    ((MvPolynomial.continuous_eval _).mul (hf.comp (MvPolynomial.continuous_eval _)))

private theorem eval_linked_polynomial (i : Fin KA) (b : Fin KB) (p : Polynomial ℝ)
    (x : G → ℝ) :
    eval x (margB b + twoLocusMarkerLDPolynomial i b * p.eval₂ C (margA i)) =
      twoLocusLinkedFixationObservable i b (fun y => p.eval y) x := by
  have h (q : Polynomial ℝ) : eval x (q.eval₂ C (margA i)) = q.eval (eval x (margA i)) := by
    induction q using Polynomial.induction_on with
    | C c => simp
    | add r s hr hs => simp [Polynomial.eval₂_add, hr, hs]
    | monomial n c ih => simp
  simp only [map_add, map_mul, h, twoLocusLinkedFixationObservable]

private theorem abs_linked_operator_error (ρ σ y ε : ℝ) (hρ : 0 ≤ ρ)
    (hy : y ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : twoLocusLinkedFixationOperator ρ σ f y + σ = 0)
    (p : Polynomial ℝ)
    (hp : ‖p.eval y - f y‖ ≤ ε ∧ ‖p.derivative.eval y - deriv f y‖ ≤ ε ∧
      ‖p.derivative.derivative.eval y - deriv (deriv f) y‖ ≤ ε) :
    |y * (1 - y) * p.derivative.derivative.eval y +
      (σ * (y * (1 - y)) + 2 * (1 - 2 * y)) * p.derivative.eval y +
      (σ * (1 - 2 * y) - (2 + ρ)) * p.eval y + σ| ≤ (5 + 2 * |σ| + ρ) * ε := by
  let a := y * (1 - y)
  let b := σ * a + 2 * (1 - 2 * y)
  let c := σ * (1 - 2 * y) - (2 + ρ)
  have ha : |a| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]
    exact (mul_le_mul hy.2 (sub_le_self 1 hy.1) (sub_nonneg.mpr hy.2) zero_le_one).trans_eq
      (one_mul _)
  have hs : |1 - 2 * y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hb : |b| ≤ |σ| + 2 := by
    calc
      _ ≤ |σ * a| + |2 * (1 - 2 * y)| := abs_add_le _ _
      _ = |σ| * |a| + 2 * |1 - 2 * y| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg σ),
          mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (2 : ℝ))]
  have hc : |c| ≤ |σ| + (2 + ρ) := by
    calc
      _ ≤ |σ * (1 - 2 * y)| + |2 + ρ| := abs_sub _ _
      _ = |σ| * |1 - 2 * y| + (2 + ρ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 + ρ)]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg σ)]
  change a * deriv (deriv f) y + b * deriv f y + c * f y + σ = 0 at hf
  change |a * p.derivative.derivative.eval y + b * p.derivative.eval y + c * p.eval y + σ| ≤ _
  rw [show a * p.derivative.derivative.eval y + b * p.derivative.eval y + c * p.eval y + σ =
    a * (p.derivative.derivative.eval y - deriv (deriv f) y) +
      b * (p.derivative.eval y - deriv f y) + c * (p.eval y - f y) by linarith only [hf]]
  simp only [Real.norm_eq_abs] at hp
  calc
    _ ≤ |a * (p.derivative.derivative.eval y - deriv (deriv f) y) +
          b * (p.derivative.eval y - deriv f y)| + |c * (p.eval y - f y)| := abs_add_le _ _
    _ ≤ |a| * |p.derivative.derivative.eval y - deriv (deriv f) y| +
        |b| * |p.derivative.eval y - deriv f y| + |c| * |p.eval y - f y| := by
      simp only [← abs_mul]
      exact add_le_add_left (abs_add_le _ _) _
    _ ≤ 1 * ε + (|σ| + 2) * ε + (|σ| + (2 + ρ)) * ε :=
      add_le_add (add_le_add (mul_le_mul ha hp.2.2 (abs_nonneg _) zero_le_one)
        (mul_le_mul hb hp.2.1 (abs_nonneg _) (by positivity)))
        (mul_le_mul hc hp.1 (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem integrable_continuous_path_eval
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P)
    {f : (G → ℝ) → ℝ} (hf : Continuous f) (s : ℝ≥0) :
    Integrable (fun w => f (w s)) P := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.comp (continuous_eval_const s)).aestronglyMeasurable B
    (hP.mem.mono fun w hw => hB (w s) (hw s))

theorem IsTwoLocusProcessLaw.linked_scale_mean_eq_initial
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P) (b : Fin KB)
    (hρ : 0 ≤ ρ) (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hODE : ∀ y ∈ Icc (0 : ℝ) 1, twoLocusLinkedFixationOperator ρ σ f y + σ = 0)
    (t : ℝ≥0) :
    (∫ w, twoLocusLinkedFixationObservable i₀ b f (w t) ∂P) =
      ∫ x : gameteSimplex KA KB, twoLocusLinkedFixationObservable i₀ b f x.val ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure ν := ⟨by
    have hh := congrArg (fun m : Measure (G → ℝ) => m univ) hP.initial
    rwa [Measure.map_apply (ContinuousMap.measurable_eval 0) MeasurableSet.univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      preimage_univ, measure_univ, eq_comm] at hh⟩
  let F := twoLocusLinkedFixationObservable i₀ b f
  have hF : Continuous F := continuous_twoLocusLinkedFixationObservable i₀ b hf.continuous
  let U := ∫ w, F (w t) ∂P
  let V := ∫ x : gameteSimplex KA KB, F x.val ∂ν
  change U = V
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  let B := 5 + 2 * |σ| + ρ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let ε := δ / (2 + B * (t : ℝ))
  have hden : 0 < 2 + B * (t : ℝ) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_approx_contDiff_two_on_unit hf (div_pos hδ hden)
  let K := margB b + twoLocusMarkerLDPolynomial i₀ b * p.eval₂ C (margA i₀)
  have hLD (x : gameteSimplex KA KB) : |eval x.val (twoLocusMarkerLDPolynomial i₀ b)| ≤ 1 := by
    have h := eval_margB_mem_unitInterval x b
    refine (abs_eval_twoLocusMarkerLDPolynomial_le_margB_heterozygosity i₀ b x).trans ?_
    rw [eval_twoLocusHeterozygosityPolynomial]
    exact (mul_le_mul h.2 (sub_le_self 1 h.1) (sub_nonneg.mpr h.2) zero_le_one).trans_eq
      (one_mul _)
  have hPoint (x : gameteSimplex KA KB) : |F x.val - eval x.val K| ≤ ε := by
    rw [show K = _ from rfl, eval_linked_polynomial]
    dsimp only [F, twoLocusLinkedFixationObservable]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_sub_comm]
    have h := (hp _ (eval_margA_mem_unitInterval x i₀)).1
    rw [Real.norm_eq_abs] at h
    simpa only [one_mul] using mul_le_mul (hLD x) h (abs_nonneg _) zero_le_one
  have hGen (x : gameteSimplex KA KB) : |eval x.val (L K)| ≤ B * ε := by
    rw [show K = _ from rfl, eval_twoLocusGenerator_linked_weight_polynomial hπA hπB b p x, abs_mul]
    have hy := eval_margA_mem_unitInterval x i₀
    have h := abs_linked_operator_error ρ σ _ ε hρ hy (hODE _ hy) p (hp _ hy)
    simpa only [one_mul] using mul_le_mul (hLD x) h (abs_nonneg _) zero_le_one
  have hAt : |U - twoLocusPolynomialMean P K (t : ℝ)| ≤ ε := by
    change |(∫ w, F (w t) ∂P) - ∫ w, eval (w (t : ℝ).toNNReal) K ∂P| ≤ ε
    rw [Real.toNNReal_coe, ← integral_sub (integrable_continuous_path_eval hP hF t)
      (integrable_continuous_path_eval hP (MvPolynomial.continuous_eval K) t), ← Real.norm_eq_abs]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (C := ε)
        (f := fun w => F (w t) - eval (w t) K) (hP.mem.mono fun w hw => by
          simpa only [Real.norm_eq_abs] using hPoint ⟨w t, hw t⟩))
  let W := ∫ x : gameteSimplex KA KB, eval x.val K ∂ν
  have hInit : |W - V| ≤ ε := by
    change |(∫ x : gameteSimplex KA KB, eval x.val K ∂ν) -
      ∫ x : gameteSimplex KA KB, F x.val ∂ν| ≤ ε
    have h₁ : Integrable (fun x : gameteSimplex KA KB => F x.val) ν :=
      (hF.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h₂ : Integrable (fun x : gameteSimplex KA KB => eval x.val K) ν :=
      ((MvPolynomial.continuous_eval K).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [abs_sub_comm, ← integral_sub h₁ h₂, ← Real.norm_eq_abs]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := ν) (C := ε)
        (f := fun x : gameteSimplex KA KB => F x.val - eval x.val K)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hPoint x))
  have hTime : |twoLocusPolynomialMean P K (t : ℝ) - W| ≤ B * ε * (t : ℝ) := by
    rw [hP.polynomialMean_eq_initial_add_integral K t.coe_nonneg, hP.polynomialMean_eq_initial,
      show W = _ from rfl, add_sub_cancel_left, ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := B * ε) (f := twoLocusPolynomialMean P (L K))
      (fun u _ => by
        simpa only [twoLocusPolynomialMean, Measure.real, measure_univ, ENNReal.toReal_one,
          mul_one] using
          (norm_integral_le_of_norm_le_const (μ := P) (C := B * ε)
            (f := fun w => eval (w u.toNNReal) (L K)) (hP.mem.mono fun w hw => by
              simpa only [Real.norm_eq_abs] using hGen ⟨w u.toNNReal, hw u.toNNReal⟩)))
    simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using h
  exact (abs_sub_le U (twoLocusPolynomialMean P K (t : ℝ)) V).trans
    ((add_le_add hAt ((abs_sub_le _ W V).trans (add_le_add hTime hInit))).trans_eq
      (by rw [show ε + (B * ε * (t : ℝ) + ε) = ε * (2 + B * (t : ℝ)) by ring]
          exact div_mul_cancel₀ _ hden.ne'))

private theorem linked_fixation_on_fixedBFace
    (x : gameteSimplex KA KB) {a : Fin KB} (hx : x ∈ twoLocusFixedBFace a)
    (i : Fin KA) (b : Fin KB) (f : ℝ → ℝ) :
    twoLocusLinkedFixationObservable i b f x.val = if b = a then 1 else 0 := by
  have hZero (j : Fin KB) (hj : j ≠ a) : eval x.val (margB (KA := KA) j) = 0 := by
    simp [margB, show ∀ k, x.val (k, j) = 0 from hx j hj]
  have hMarg : eval x.val (margB (KA := KA) b) = if b = a then 1 else 0 := by
    by_cases hb : b = a
    · subst b
      have hSum := sum_eval_margB x.property.2
      rw [sum_eq_single a (fun j _ hj => hZero j hj) (fun h => (h (mem_univ a)).elim)] at hSum
      simpa only [eq_self, ite_true] using hSum
    · simp only [hZero b hb, hb, ite_false]
  have hBound := abs_eval_twoLocusMarkerLDPolynomial_le_margB_heterozygosity i b x
  rw [eval_twoLocusHeterozygosityPolynomial, hMarg] at hBound
  have hLD : eval x.val (twoLocusMarkerLDPolynomial i b) = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_cases hb : b = a <;> simpa [hb] using hBound
  simp only [twoLocusLinkedFixationObservable, hMarg, hLD, zero_mul, add_zero]

theorem IsTwoLocusProcessLaw.fixedBFace_weight_eq_linked_scale
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ σ ν P) (b : Fin KB)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hODE : ∀ y ∈ Icc (0 : ℝ) 1, twoLocusLinkedFixationOperator ρ σ f y + σ = 0) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace b)) =
      ∫ x : gameteSimplex KA KB, twoLocusLinkedFixationObservable i₀ b f x.val ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E := twoLocusEventuallyInAlleleFace (twoLocusFixedBFace (KA := KA) b)
  have hE : MeasurableSet E :=
    measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedBFace b)
  let F := twoLocusLinkedFixationObservable i₀ b f
  have hF : Continuous F := continuous_twoLocusLinkedFixationObservable i₀ b hf.continuous
  have hFinal : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      F (w (n : ℝ≥0)) = E.indicator (fun _ => (1 : ℝ)) w := by
    filter_upwards [hP.eventually_forever_fixedB_of_zero_mutation (le_refl 0) hρ
      hπA0 hπB0 hπA hπB] with w hw
    obtain ⟨m, a, ha⟩ := hw
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
    obtain ⟨x, hx, he⟩ := ha ((n : ℝ≥0) - m)
    rw [add_tsub_cancel_of_le hmn] at he
    rw [← he, show F = twoLocusLinkedFixationObservable i₀ b f from rfl,
      linked_fixation_on_fixedBFace x hx i₀ b f]
    by_cases h : b = a
    · subst a
      rw [ite_eq_left rfl, indicator_of_mem (show w ∈ E from ⟨m, ha⟩)]
    · have hnot : w ∉ E := by
        rintro ⟨k, hk⟩
        obtain ⟨u, hu, huEq⟩ := hk (m : ℝ≥0)
        obtain ⟨v, hv, hvEq⟩ := ha (k : ℝ≥0)
        rw [add_comm] at huEq
        have huEqV : u = v := Subtype.ext (huEq.trans hvEq.symm)
        exact (Set.disjoint_left.1 (disjoint_twoLocusFixedBFace h)) hu (huEqV.symm ▸ hv)
      rw [ite_eq_right h, indicator_of_notMem hnot]
  obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hF.continuousOn
  have hLim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (n : ℕ) (w : Path) => F (w (n : ℝ≥0))) (fun _ => B)
    (fun n => (hF.comp (continuous_eval_const (n : ℝ≥0))).aestronglyMeasurable)
    (integrable_const _) (fun n => hP.mem.mono fun w hw => hB _ (hw (n : ℝ≥0)))
    (hFinal.mono fun _ hw => (tendsto_congr' hw).2 tendsto_const_nhds)
  simp_rw [show F = twoLocusLinkedFixationObservable i₀ b f from rfl,
    hP.linked_scale_mean_eq_initial b hρ hπA hπB hf hODE,
    integral_indicator_const _ hE, smul_eq_mul, mul_one] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

end Rhone.Coalescent
