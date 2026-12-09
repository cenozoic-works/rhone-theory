/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.TwoLocus.SelectedConditioning
public import Rhone.Diffusion.TwoLocus.ExponentialTilt
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerMean
public import Rhone.Diffusion.TwoLocus.StoppedDynkin
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual conditional terminal marker mean tail -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_mean_tail_le
    (sigma : ℝ) (hSigma : 1 ≤ sigma)
    {KA KB : ℕ} {rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j : Fin KB} {x0 : gameteSimplex KA KB}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hp0 : 0 < MvPolynomial.eval (x0 : Fin KA × Fin KB → ℝ)
      (margA (KB := KB) i0)) :
    let Y : (Fin KA × Fin KB → ℝ) → ℝ := fun z =>
      MvPolynomial.eval z (margA (KB := KB) i0)
    let B : (Fin KA × Fin KB → ℝ) → ℝ := fun z => ∑ i : Fin KA, z (i, j)
    let tau : C(ℝ≥0, Fin KA × Fin KB → ℝ) → ℝ≥0∞ := fun w =>
      wfFirstBoundaryTime (twoLocusFavoredHalfPath i0 w) / (2 : ℝ≥0∞)
    let Q := ProbabilityTheory.cond P
      ((twoLocusFavoredHalfPath (KB := KB) i0) ⁻¹' wfFirstOneBeforeZero)
    Integrable (fun w => B (w (tau w).toNNReal)) Q ∧
      ∀ t : ℝ≥0,
        Integrable (fun w => B (w t)) Q ∧
        Integrable (fun w => Y (w t)) Q ∧
        |(∫ w, B (w (tau w).toNNReal) ∂Q) - ∫ w, B (w t) ∂Q| ≤
          1 - ∫ w, Y (w t) ∂Q := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let Y : (G → ℝ) → ℝ := fun z => MvPolynomial.eval z (margA (KB := KB) i0)
  let B : (G → ℝ) → ℝ := fun z => ∑ i : Fin KA, z (i, j)
  let Z : (G → ℝ) → ℝ := fun z => z (i0, j)
  let D : (G → ℝ) → ℝ := fun z => Z z - Y z * B z
  let V : E → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath i0
  let F : Set E := V ⁻¹' wfFirstOneBeforeZero
  let tau : E → ℝ≥0∞ := fun w => wfFirstBoundaryTime (V w) / 2
  let Q := ProbabilityTheory.cond P F
  have : IsProbabilityMeasure P := hP.1
  have hSig : 0 < sigma := lt_of_lt_of_le zero_lt_one hSigma
  have _hPhysicalRho : 0 ≤ rho := hRho
  let nuB : Fin KB → ℝ := Pi.single j 1
  have hnuB : ∑ i, nuB i = 1 := by simp [nuB]
  have hgen (sg : ℝ) (q : MvPolynomial G ℝ) :
      twoLocusGenerator 0 0 rho piA piB i0 sg q =
        twoLocusGenerator 0 0 rho piA nuB i0 sg q := by
    simp [twoLocusGenerator, neutralGenerator, neutralDrift]
  have hNorm : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : G → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ q : MvPolynomial G ℝ, ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ a, r a ≤ s) →
        ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) q - MvPolynomial.eval (w s) q -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA nuB i0 sigma q)) *
                h (fun a => w (r a)) ∂P) = 0) := by
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    intro q s t hst k r hr h
    simpa only [hgen] using hP.2.2.2 q s t hst k r hr h
  have hYc : Continuous Y := MvPolynomial.continuous_eval _
  have hBc : Continuous B := by dsimp only [B]; fun_prop
  have hDc : Continuous D := by dsimp only [D, Z]; fun_prop
  have hYunit : ∀ z ∈ gameteSimplex KA KB, Y z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have he : Y z = ∑ j, z (i0, j) := by simp [Y, margA]
    rw [he]
    refine ⟨Finset.sum_nonneg fun j _ => hz.1 _, ?_⟩
    calc
      ∑ j, z (i0, j) ≤ ∑ i, ∑ j, z (i, j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hz.1 _)
          (Finset.mem_univ i0)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
  have hBunit : ∀ z ∈ gameteSimplex KA KB, B z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    refine ⟨Finset.sum_nonneg fun i _ => hz.1 _, ?_⟩
    calc
      B z ≤ ∑ k, ∑ i, z (i, k) := by
        change (∑ i, z (i, j)) ≤ ∑ k, ∑ i, z (i, k)
        exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => hz.1 (i, k))
          (Finset.mem_univ j)
      _ = 1 := by
        rw [Finset.sum_comm]
        simpa only [Fintype.sum_prod_type] using hz.2
  have hVc : Continuous V :=
    (ContinuousMap.continuous_postcomp ⟨Y, hYc⟩).comp
      (ContinuousMap.continuous_precomp
        ⟨fun u : ℝ≥0 => (1 / 2 : ℝ≥0) * u, continuous_const.mul continuous_id⟩)
  have hScalar : IsWrightFisherSelectionMutationDiffusionLaw (sigma / 2) 0 0
      (Y x0) (P.map V) := by
    have hs := twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
      (rho := rho) (sigma := sigma) (piA := piA) (i0 := i0) hnuB hNorm
    simpa only [zero_mul, twoLocusFavoredHalfLaw] using hs
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero.preimage hVc.measurable
  let hfun := kimuraFixationFn (sigma / 2)
  let p := hfun (Y x0)
  have hmass : P F = ENNReal.ofReal p := by
    have he := hScalar.first_one_before_zero_probability
    change (P.map V) wfFirstOneBeforeZero = ENNReal.ofReal p at he
    rw [Measure.map_apply hVc.measurable measurableSet_wfFirstOneBeforeZero] at he
    exact he
  obtain ⟨hκ, m, M, hm, _, hgeometry⟩ := kimuraFixationFn_geometry (sigma / 2)
  have hp : 0 < p :=
    (mul_pos hm hp0).trans_le (hgeometry (Y x0) hScalar.start_mem).2.2.1
  have hmasspos : P F ≠ 0 := by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hmasspos
  let d : ℝ := 1 - Real.exp (-sigma)
  let e : (G → ℝ) → ℝ := fun z => Real.exp (-sigma * Y z)
  let K : (G → ℝ) → ℝ := fun z => sigma * (1 + e z) / d
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hSig))
  have hec : Continuous e := by dsimp only [e]; fun_prop
  have hKc : Continuous K := by dsimp only [K]; fun_prop
  have hK0 (z : G → ℝ) : 0 ≤ K z := by dsimp only [K]; positivity
  have hh : Continuous hfun := hκ.continuous
  have hformula (y : ℝ) : hfun y = (1 - Real.exp (-sigma * y)) / d := by
    dsimp only [hfun, kimuraFixationFn, d]
    rw [ite_eq_right (div_ne_zero hSig.ne' (by norm_num))]
    dsimp only [kimuraFixation]
    congr 1 <;> ring_nf
  have hQmem : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hP.2.2.1
  have hStateInt (R : Measure E) [IsFiniteMeasure R]
      (hR : ∀ᵐ w ∂ R, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB)
      (f : (G → ℝ) → ℝ) (hf : Continuous f)
      (U : E → ℝ≥0) (hU : Measurable U) : Integrable (fun w => f (w (U w))) R := by
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hf.continuousOn
    have hm : Measurable (fun w : E => f (w (U w))) :=
      hf.measurable.comp (continuous_eval.measurable.comp (measurable_id.prodMk hU))
    refine Integrable.of_bound hm.aestronglyMeasurable |C| ?_
    filter_upwards [hR] with w hw
    exact (hC _ (hw _)).trans (le_abs_self C)
  have hDensity (A : (G → ℝ) → ℝ) (hA : Continuous A)
      (hAu : ∀ z ∈ gameteSimplex KA KB, A z ∈ Icc (0 : ℝ) 1)
      (t : ℝ≥0) :
      (∫ w, A (w t) ∂Q) = (∫ w, hfun (Y (w t)) * A (w t) ∂P) / p := by
    let c : (Fin 1 → G → ℝ) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z => clampUnit (A (z 0)))
        (continuous_clampUnit.comp (hA.comp (continuous_apply 0))) 1
        (fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (clampUnit_mem _).1]
          exact (clampUnit_mem _).2)
    have he := twoLocus_integral_cond_favored_first_one_cylinder hnuB hNorm hp0
      t 1 (fun _ => t) (fun _ => le_rfl) c
    have heP : (fun w : E => hfun (Y (w t)) * c (fun _ => w t)) =ᵐ[P]
        fun w => hfun (Y (w t)) * A (w t) := by
      filter_upwards [hP.2.2.1] with w hw
      change hfun (Y (w t)) * clampUnit (A (w t)) = _
      rw [clampUnit_of_mem (hAu _ (hw t))]
    have heQ : (fun w : E => c (fun _ => w t)) =ᵐ[Q] fun w => A (w t) := by
      filter_upwards [hQmem] with w hw
      change clampUnit (A (w t)) = _
      exact clampUnit_of_mem (hAu _ (hw t))
    change (∫ w, c (fun _ => w t) ∂Q) =
      (∫ w, hfun (Y (w t)) * c (fun _ => w t) ∂P) / p at he
    rw [integral_congr_ae heP, integral_congr_ae heQ] at he
    exact he
  let MP (f g : (G → ℝ) → ℝ) : Prop := ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ a, r a ≤ s) →
    ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
      (∫ w, (f (w t) - f (w s) - ∫ u in (s : ℝ)..t, g (w u.toNNReal)) *
        h (fun a => w (r a)) ∂P) = 0
  have hDefI (f g : (G → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
      (s t : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0)
      (h : (Fin k → G → ℝ) →ᵇ ℝ) :
      Integrable (fun w : E =>
        (f (w t) - f (w s) - ∫ u in (s : ℝ)..t, g (w u.toNNReal)) *
          h (fun a => w (r a))) P := by
    let H : E → ℝ := fun w => h (fun a => w (r a))
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun a => continuous_eval_const (r a))
    have hHb : ∀ᵐ w ∂P, ‖H w‖ ≤ ‖h‖ := Eventually.of_forall fun w => h.norm_coe_le_norm _
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hg.continuousOn
    have hJc : Continuous (fun w : E => ∫ u in (s : ℝ)..t, g (w u.toNNReal)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => g (w u.toNNReal))
        (hg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, g (w u.toNNReal)) P := by
      refine Integrable.of_bound hJc.aestronglyMeasurable (|C| * |(t : ℝ) - s|) ?_
      filter_upwards [hP.2.2.1] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hC _ (hw _)).trans (le_abs_self C)
    exact (((hStateInt P hP.2.2.1 f hf (fun _ => t) measurable_const).sub
      (hStateInt P hP.2.2.1 f hf (fun _ => s) measurable_const)).sub hJi).mul_bdd
        hHc.aestronglyMeasurable hHb
  have hMPlinear (f₁ g₁ f₂ g₂ : (G → ℝ) → ℝ)
      (hf₁ : Continuous f₁) (hg₁ : Continuous g₁)
      (hf₂ : Continuous f₂) (hg₂ : Continuous g₂)
      (h₁ : MP f₁ g₁) (h₂ : MP f₂ g₂) :
      MP (fun z => (f₁ z - f₂ z) / d) (fun z => (g₁ z - g₂ z) / d) := by
    intro s t hst k r hr h
    have hi₁ := hDefI f₁ g₁ hf₁ hg₁ s t k r h
    have hi₂ := hDefI f₂ g₂ hf₂ hg₂ s t k r h
    have he (w : E) :
        (((f₁ (w t) - f₂ (w t)) / d - (f₁ (w s) - f₂ (w s)) / d) -
          ∫ u in (s : ℝ)..t, (g₁ (w u.toNNReal) - g₂ (w u.toNNReal)) / d) *
          h (fun a => w (r a)) =
        (((f₁ (w t) - f₁ (w s) - ∫ u in (s : ℝ)..t, g₁ (w u.toNNReal)) *
            h (fun a => w (r a))) -
          ((f₂ (w t) - f₂ (w s) - ∫ u in (s : ℝ)..t, g₂ (w u.toNNReal)) *
            h (fun a => w (r a)))) / d := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub
          (f := fun u : ℝ => g₁ (w u.toNNReal))
          (g := fun u : ℝ => g₂ (w u.toNNReal))
          ((hg₁.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
          ((hg₂.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)]
      ring
    change (∫ w, (((f₁ (w t) - f₂ (w t)) / d - (f₁ (w s) - f₂ (w s)) / d) -
      ∫ u in (s : ℝ)..t, (g₁ (w u.toNNReal) - g₂ (w u.toNNReal)) / d) *
        h (fun a => w (r a)) ∂P) = 0
    simp_rw [he]
    rw [integral_div, integral_sub hi₁ hi₂, h₁ s t hst k r hr h, h₂ s t hst k r hr h]
    simp
  have hLift (q : MvPolynomial G ℝ) (U A : (G → ℝ) → ℝ)
      (hU : Continuous U) (hA : Continuous A)
      (heval : ∀ z, MvPolynomial.eval z q = U z)
      (hOp : ∀ sg z, z ∈ gameteSimplex KA KB →
        MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA nuB i0 sg q) = sg * A z) :
      MP (fun z => hfun (Y z) * U z) (fun z => K z * A z) := by
    have h₁ : MP U (fun z => sigma * A z) := by
      intro s t hst k r hr h
      have hm := hNorm.2.2.2 q s t hst k r hr h
      refine (integral_congr_ae ?_).trans hm
      filter_upwards [hP.2.2.1] with w hw
      have hI : (∫ u in (s : ℝ)..t, sigma * A (w u.toNNReal)) =
          ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
            (twoLocusGenerator 0 0 rho piA nuB i0 sigma q) := by
        exact intervalIntegral.integral_congr fun u _ => (hOp _ _ (hw _)).symm
      rw [hI]
      simp only [heval]
    have h₂ : MP (fun z => e z * U z) (fun z => e z * ((-sigma) * A z)) := by
      intro s t hst k r hr h
      have hm := twoLocus_exponential_polynomial_cylinder_identity
        ⟨hNorm.1, hNorm.2.2.1, hNorm.2.2.2⟩ q s t hst k r hr h
      change (∫ w, (e (w t) * MvPolynomial.eval (w t) q -
        e (w s) * MvPolynomial.eval (w s) q -
          ∫ u in (s : ℝ)..t, e (w u.toNNReal) * MvPolynomial.eval (w u.toNNReal)
            (twoLocusGenerator 0 0 rho piA nuB i0 (-sigma) q)) *
              h (fun a => w (r a)) ∂P) = 0 at hm
      refine (integral_congr_ae ?_).trans hm
      filter_upwards [hP.2.2.1] with w hw
      have hI : (∫ u in (s : ℝ)..t, e (w u.toNNReal) * ((-sigma) * A (w u.toNNReal))) =
          ∫ u in (s : ℝ)..t, e (w u.toNNReal) * MvPolynomial.eval (w u.toNNReal)
            (twoLocusGenerator 0 0 rho piA nuB i0 (-sigma) q) := by
        exact intervalIntegral.integral_congr fun u _ => by rw [hOp _ _ (hw _)]
      rw [hI]
      simp only [heval]
    have he₁ : (fun z => (U z - e z * U z) / d) = fun z => hfun (Y z) * U z := by
      funext z
      rw [hformula]
      dsimp only [e]
      ring
    have he₂ : (fun z => (sigma * A z - e z * ((-sigma) * A z)) / d) =
        fun z => K z * A z := by
      funext z
      dsimp only [K]
      ring
    have hi := hMPlinear U (fun z => sigma * A z) (fun z => e z * U z)
      (fun z => e z * ((-sigma) * A z)) hU (continuous_const.mul hA)
      (hec.mul hU) (hec.mul (continuous_const.mul hA)) h₁ h₂
    simpa only [he₁, he₂] using hi
  have hWeightedI (A : (G → ℝ) → ℝ) (hA : Continuous A) (v : ℝ≥0) :
      Integrable (fun w : E => A (w v)) P :=
    hStateInt P hP.2.2.1 A hA (fun _ => v) measurable_const
  have hDynkinMean (f g : (G → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfg : MP f g) (s t : ℝ≥0) (hst : s ≤ t) :
      ((∫ w, f (w t) ∂P) - (∫ w, f (w s) ∂P) =
        ∫ w, (∫ u in (s : ℝ)..t, g (w u.toNNReal)) ∂P) ∧
      ((∫ w, f (w t) ∂P) - (∫ w, f (w s) ∂P) =
        ∫ u in (s : ℝ)..t, ∫ w, g (w u.toNNReal) ∂P) := by
    have hm := hfg s t hst 0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
      (1 : (Fin 0 → G → ℝ) →ᵇ ℝ)
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] at hm
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hg.continuousOn
    have hFc : Continuous (fun z : E × ℝ => g (z.1 z.2.toNNReal)) :=
      hg.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hJc : Continuous (fun w : E => ∫ u in (s : ℝ)..t, g (w u.toNNReal)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
    have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, g (w u.toNNReal)) P := by
      refine Integrable.of_bound hJc.aestronglyMeasurable (|C| * |(t : ℝ) - s|) ?_
      filter_upwards [hP.2.2.1] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hC _ (hw _)).trans (le_abs_self C)
    rw [integral_sub
        (f := fun w : E => f (w t) - f (w s))
        (g := fun w : E => ∫ u in (s : ℝ)..t, g (w u.toNNReal))
        ((hWeightedI f hf t).sub (hWeightedI f hf s)) hJi,
      integral_sub (f := fun w : E => f (w t)) (g := fun w : E => f (w s))
        (hWeightedI f hf t) (hWeightedI f hf s)] at hm
    have hraw := sub_eq_zero.mp hm
    refine ⟨hraw, ?_⟩
    have hswap : (∫ w : E, (∫ u in (s : ℝ)..t, g (w u.toNNReal)) ∂P) =
        ∫ u in (s : ℝ)..t, ∫ w : E, g (w u.toNNReal) ∂P := by
      simp only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
      apply integral_integral_swap
      refine Integrable.of_bound hFc.aestronglyMeasurable |C| ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP.2.2.1] with z hz
      change ‖g (z.1 z.2.toNNReal)‖ ≤ |C|
      exact (hC _ (hz _)).trans (le_abs_self C)
    rw [hswap] at hm
    exact sub_eq_zero.mp hm
  let W : (G → ℝ) → ℝ := fun z => Y z * (1 - Y z)
  have hWc : Continuous W := by dsimp only [W]; fun_prop
  let fB : (G → ℝ) → ℝ := fun z => hfun (Y z) * B z
  let fY : (G → ℝ) → ℝ := fun z => hfun (Y z) * Y z
  let gB : (G → ℝ) → ℝ := fun z => K z * D z
  let gY : (G → ℝ) → ℝ := fun z => K z * W z
  have hfBc : Continuous fB := (hh.comp hYc).mul hBc
  have hfYc : Continuous fY := (hh.comp hYc).mul hYc
  have hgBc : Continuous gB := hKc.mul hDc
  have hgYc : Continuous gY := hKc.mul hWc
  have hMeanC (g : (G → ℝ) → ℝ) (hg : Continuous g) :
      Continuous (fun u : ℝ => ∫ w : E, g (w u.toNNReal) ∂P) := by
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hg.continuousOn
    refine continuous_of_dominated
      (fun u => (hWeightedI g hg u.toNNReal).aestronglyMeasurable)
      (fun u => ?_) (integrable_const |C|) (Eventually.of_forall fun w => ?_)
    · filter_upwards [hP.2.2.1] with w hw
      exact (hC _ (hw _)).trans (le_abs_self C)
    · exact hg.comp (w.continuous.comp continuous_real_toNNReal)
  have hCompare (hMPB : MP fB gB) (hMPY : MP fY gY)
      (hDbar : ∀ z ∈ gameteSimplex KA KB, |D z| ≤ W z)
      (s t : ℝ≥0) (hst : s ≤ t) :
      |(∫ w, B (w t) ∂Q) - ∫ w, B (w s) ∂Q| ≤
        (∫ w, Y (w t) ∂Q) - ∫ w, Y (w s) ∂Q := by
    have hpoint (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) :
        -gY z ≤ gB z ∧ gB z ≤ gY z := by
      have hb := (abs_le.mp (hDbar z hz))
      dsimp only [gB, gY]
      constructor
      · simpa only [mul_neg] using mul_le_mul_of_nonneg_left hb.1 (hK0 z)
      · exact mul_le_mul_of_nonneg_left hb.2 (hK0 z)
    have hu (v : ℝ) : (∫ w : E, gB (w v.toNNReal) ∂P) ≤
        ∫ w : E, gY (w v.toNNReal) ∂P := by
      apply integral_mono_ae (hWeightedI gB hgBc _) (hWeightedI gY hgYc _)
      filter_upwards [hP.2.2.1] with w hw
      exact (hpoint _ (hw _)).2
    have hl (v : ℝ) : -(∫ w : E, gY (w v.toNNReal) ∂P) ≤
        ∫ w : E, gB (w v.toNNReal) ∂P := by
      rw [← integral_neg]
      apply integral_mono_ae (hWeightedI gY hgYc _).neg (hWeightedI gB hgBc _)
      filter_upwards [hP.2.2.1] with w hw
      exact (hpoint _ (hw _)).1
    have hiB : IntervalIntegrable (fun u : ℝ => ∫ w : E, gB (w u.toNNReal) ∂P)
        volume (s : ℝ) t := (hMeanC gB hgBc).intervalIntegrable _ _
    have hiY : IntervalIntegrable (fun u : ℝ => ∫ w : E, gY (w u.toNNReal) ∂P)
        volume (s : ℝ) t := (hMeanC gY hgYc).intervalIntegrable _ _
    have hupper := intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
      hiB hiY (fun u _ => hu u)
    have hlower : -(∫ u in (s : ℝ)..t, ∫ w : E, gY (w u.toNNReal) ∂P) ≤
        ∫ u in (s : ℝ)..t, ∫ w : E, gB (w u.toNNReal) ∂P := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
        hiY.neg hiB (fun u _ => hl u)
    have hDB := (hDynkinMean fB gB hfBc hgBc hMPB s t hst).2
    have hDY := (hDynkinMean fY gY hfYc hgYc hMPY s t hst).2
    rw [← hDB, ← hDY] at hupper hlower
    rw [hDensity B hBc hBunit t, hDensity B hBc hBunit s,
      hDensity Y hYc hYunit t, hDensity Y hYc hYunit s,
      ← sub_div, ← sub_div]
    apply abs_le.mpr
    constructor
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right hlower hp.le
    · exact div_le_div_of_nonneg_right hupper hp.le
  have hOpB0 (sg : ℝ) (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA nuB i0 sg (margB j)) =
        sg * (z (i0, j) - MvPolynomial.eval z (margA i0) *
          MvPolynomial.eval z (margB j)) := by
    have hsum := sum_eval_margA hz.2
    have hn : MvPolynomial.eval z (neutralGenerator 0 0 rho piA nuB (margB j)) = 0 := by
      have hdd (g h : Fin KA × Fin KB) : pderiv g (pderiv h (margB j)) = 0 := by
        rw [pderiv_margB]
        split_ifs <;> simp
      rw [neutralGenerator]
      simp only [hdd, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [pderiv_margB]
      suffices hcancel : rho * (∑ i, MvPolynomial.eval z (margA i) * (∑ k, z (k, j))) -
          rho * (∑ k, z (k, j)) = 0 by
        simpa [neutralDrift, Fintype.sum_prod_type, map_sum, mul_sub,
          Finset.sum_sub_distrib, ← Finset.mul_sum, margB] using hcancel
      rw [← Finset.sum_mul, hsum]
      ring
    rw [twoLocusGenerator, map_add, hn, zero_add, map_mul, eval_C, selDrift_margB]
    simp only [map_sub, map_mul, eval_X]
    ring
  have hOpY0 (sg : ℝ) (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA nuB i0 sg (margA i0)) =
        sg * MvPolynomial.eval z (margA i0) * (1 - MvPolynomial.eval z (margA i0)) := by
    have hsum := sum_eval_margB hz.2
    have hn : MvPolynomial.eval z (neutralGenerator 0 0 rho piA nuB (margA i0)) = 0 := by
      have hdd (g h : Fin KA × Fin KB) : pderiv g (pderiv h (margA i0)) = 0 := by
        rw [pderiv_margA]
        split_ifs <;> simp
      rw [neutralGenerator]
      simp only [hdd, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [pderiv_margA]
      simp [neutralDrift, Fintype.sum_prod_type, map_sum, mul_sub, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum, margA]
    rw [twoLocusGenerator, map_add, hn, zero_add, map_mul, eval_C, selDrift_margA]
    simp only [ite_true, map_mul, map_sub, map_one]
    ring
  have hDbar0 (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) :
      |z (i0, j) - MvPolynomial.eval z (margA i0) * MvPolynomial.eval z (margB j)| ≤
        MvPolynomial.eval z (margA i0) * (1 - MvPolynomial.eval z (margA i0)) := by
    let Y : ℝ := ∑ k, z (i0, k)
    let B : ℝ := ∑ i, z (i, j)
    have hrow (i : Fin KA) : 0 ≤ ∑ k, z (i, k) :=
      Finset.sum_nonneg fun k _ => hz.1 (i, k)
    have hcell (i : Fin KA) : z (i, j) ≤ ∑ k, z (i, k) :=
      Finset.single_le_sum (fun k _ => hz.1 (i, k)) (Finset.mem_univ j)
    have hY : 0 ≤ Y := hrow i0
    have hZY : z (i0, j) ≤ Y := hcell i0
    have hZB : z (i0, j) ≤ B :=
      Finset.single_le_sum (fun i _ => hz.1 (i, j)) (Finset.mem_univ i0)
    have hsum : ∑ i, ∑ k, z (i, k) = 1 := by
      simpa only [Fintype.sum_prod_type] using hz.2
    have hrem : B - z (i0, j) ≤ 1 - Y := by
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i0) => hcell i
      have hcol := Finset.sum_erase_add Finset.univ (fun i => z (i, j))
        (Finset.mem_univ i0)
      have hrows := Finset.sum_erase_add Finset.univ (fun i => ∑ k, z (i, k))
        (Finset.mem_univ i0)
      change (∑ i ∈ Finset.univ.erase i0, z (i, j)) ≤
        ∑ i ∈ Finset.univ.erase i0, ∑ k, z (i, k) at hle
      change (∑ i ∈ Finset.univ.erase i0, z (i, j)) + z (i0, j) = B at hcol
      rw [hsum] at hrows
      change (∑ i ∈ Finset.univ.erase i0, ∑ k, z (i, k)) + Y = 1 at hrows
      linarith
    have hY1 : 0 ≤ 1 - Y := by linarith
    simp only [margA, margB, map_sum, eval_X]
    change |z (i0, j) - Y * B| ≤ Y * (1 - Y)
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (hz.1 (i0, j)) hY1,
        mul_le_mul_of_nonneg_left hrem hY]
    · nlinarith [mul_nonneg hY (sub_nonneg.mpr hZB),
        mul_le_mul_of_nonneg_right hZY hY1]
  have hevalB (z : G → ℝ) : MvPolynomial.eval z (margB j) = B z := by
    simp [B, margB]
  have hDbar : ∀ z ∈ gameteSimplex KA KB, |D z| ≤ W z := by
    intro z hz
    simpa only [D, Z, Y, W, hevalB] using hDbar0 z hz
  have hMPB : MP fB gB := by
    apply hLift (margB j) B D hBc hDc hevalB
    intro sg z hz
    simpa only [D, Z, Y, hevalB] using hOpB0 sg z hz
  have hMPY : MP fY gY := by
    apply hLift (margA i0) Y W hYc hWc (fun _ => rfl)
    intro sg z hz
    simpa only [W, Y, mul_assoc] using hOpY0 sg z hz
  let theta : E → ℝ≥0∞ := fun w => wfFirstBoundaryTime (V w)
  have hthetam : Measurable theta := measurable_wfFirstBoundaryTime.comp hVc.measurable
  have htaum : Measurable tau := hthetam.div_const 2
  obtain ⟨Cτ, _, hMean⟩ := selected_firstBoundaryTime_bound (sigma / 2)
  have hfinite : ∀ᵐ w ∂P, theta w ≠ ⊤ :=
    ae_of_ae_map hVc.measurable.aemeasurable
      ((ae_lt_top measurable_wfFirstBoundaryTime
        (ne_top_of_le_ne_top (by finiteness) (hMean hScalar))).mono fun _ h => h.ne)
  have htauf : ∀ᵐ w ∂P, tau w ≠ ⊤ := hfinite.mono fun w hw => by
    exact ENNReal.div_ne_top hw (by norm_num)
  have hclock (w : E) : (tau w).toNNReal = (1 / 2 : ℝ≥0) * (theta w).toNNReal := by
    dsimp [tau]
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]
    ring
  have hVraw (w : E) (t : ℝ≥0) : V w (2 * t) = Y (w t) := by
    change Y (w ((1 / 2 : ℝ≥0) * (2 * t))) = Y (w t)
    have he : (1 / 2 : ℝ≥0) * (2 * t) = t := by ring
    rw [he]
  have hAtClock (w : E) : V w (theta w).toNNReal = Y (w (tau w).toNNReal) := by
    change Y (w ((1 / 2 : ℝ≥0) * (theta w).toNNReal)) = _
    rw [← hclock]
  have hAbsorbScalar : ∀ᵐ w ∂P,
      (∀ s t : ℝ≥0, s ≤ t → V w s = 0 → V w t = 0) ∧
      (∀ s t : ℝ≥0, s ≤ t → V w s = 1 → V w t = 1) :=
    ae_of_ae_map hVc.measurable.aemeasurable hScalar.boundary_absorbing_ae
  have hAfter : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      (tau w).toNNReal ≤ t → Y (w t) = 0 ∨ Y (w t) = 1 := by
    filter_upwards [hfinite, hAbsorbScalar] with w hw ha
    intro t ht
    have hle : theta w ≤ ((theta w).toNNReal : ℝ≥0∞) :=
      le_of_eq (ENNReal.coe_toNNReal hw).symm
    have hh := (wfFirstBoundaryTime_le_iff (V w) (theta w).toNNReal).mp hle
    have h2 : (theta w).toNNReal ≤ 2 * t := by
      have he : (theta w).toNNReal = 2 * (tau w).toNNReal := by rw [hclock]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    rcases hh with ⟨u, hu, hu0⟩ | ⟨u, hu, hu1⟩
    · have he := ha.1 u (2 * t) (hu.trans h2) hu0
      exact Or.inl (by simpa only [hVraw] using he)
    · have he := ha.2 u (2 * t) (hu.trans h2) hu1
      exact Or.inr (by simpa only [hVraw] using he)
  have hEvent : ∀ᵐ w ∂P, w ∈ F ↔ Y (w (tau w).toNNReal) = 1 := by
    filter_upwards [hfinite, hAbsorbScalar, hAfter] with w hw ha hafter
    constructor
    · intro hFw
      obtain ⟨t1, ht1, hbefore⟩ := hFw
      have hfirst := (wfFirstBoundaryTime_le_iff (V w) t1).mpr (Or.inr ⟨t1, le_rfl, ht1⟩)
      change theta w ≤ (t1 : ℝ≥0∞) at hfirst
      rw [← ENNReal.coe_toNNReal hw] at hfirst
      have hqt : (theta w).toNNReal ≤ t1 := by exact_mod_cast hfirst
      rcases hafter (tau w).toNNReal le_rfl with h0 | h1
      · have hz : V w (theta w).toNNReal = 0 := (hAtClock w).trans h0
        exact (hbefore _ hqt hz).elim
      · exact h1
    · intro h1
      refine ⟨(theta w).toNNReal, (hAtClock w).trans h1, ?_⟩
      intro u hu hu0
      have he := ha.1 u (theta w).toNNReal hu hu0
      rw [hAtClock, h1] at he
      exact one_ne_zero he
  have hLate : ∀ᵐ w ∂P, w ∈ F → ∀ t : ℝ≥0,
      (tau w).toNNReal ≤ t → Y (w t) = 1 := by
    filter_upwards [hEvent, hAbsorbScalar] with w he ha
    intro hwF t ht
    have h1 := (he.mp hwF)
    have hθ1 : V w (theta w).toNNReal = 1 := (hAtClock w).trans h1
    have h2 : (theta w).toNNReal ≤ 2 * t := by
      have hclock' : (theta w).toNNReal = 2 * (tau w).toNNReal := by rw [hclock]; ring
      rw [hclock']
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    have hh := ha.2 _ _ h2 hθ1
    simpa only [hVraw] using hh
  have hTerminalId : (fun w : E => fB (w (tau w).toNNReal)) =ᵐ[P]
      F.indicator (fun w => B (w (tau w).toNNReal)) := by
    filter_upwards [hEvent, hAfter] with w he ha
    by_cases hwF : w ∈ F
    · rw [Set.indicator_of_mem hwF]
      dsimp only [fB, hfun]
      rw [he.mp hwF, kimuraFixationFn_one, one_mul]
    · rw [Set.indicator_of_notMem hwF]
      have h0 : Y (w (tau w).toNNReal) = 0 := by
        rcases ha _ le_rfl with h0 | h1
        · exact h0
        · exact (hwF (he.mpr h1)).elim
      dsimp only [fB, hfun]
      rw [h0, kimuraFixationFn_zero, zero_mul]
  have hCond (J : E → ℝ) : (∫ w, J w ∂Q) = (∫ w, F.indicator J w ∂P) / p := by
    dsimp only [Q, ProbabilityTheory.cond]
    rw [integral_smul_measure, hmass, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
      smul_eq_mul, ← integral_indicator hF]
    exact inv_mul_eq_div _ _
  have hTerminalMean : (∫ w, B (w (tau w).toNNReal) ∂Q) =
      (∫ w, fB (w (tau w).toNNReal) ∂P) / p := by
    rw [hCond, ← integral_congr_ae hTerminalId]
  let clip (T : ℝ≥0) (w : E) : ℝ≥0 := (min (tau w) (T : ℝ≥0∞)).toNNReal
  have hClipm (T : ℝ≥0) : Measurable (clip T) :=
    (htaum.min measurable_const).ennreal_toNNReal
  have hgAfter : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (tau w).toNNReal ≤ t → gB (w t) = 0 := by
    filter_upwards [hAfter, hP.2.2.1] with w ha hw
    intro t ht
    have hb := hDbar _ (hw t)
    have hW0 : W (w t) = 0 := by
      rcases ha t ht with h0 | h1
      · simp only [W, h0, zero_mul]
      · simp only [W, h1, sub_self, mul_zero]
    rw [hW0] at hb
    have hz : D (w t) = 0 := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
    dsimp only [gB]
    rw [hz, mul_zero]
  have hCompClip (T : ℝ≥0) : (fun w : E =>
      ∫ u in (0 : ℝ)..(clip T w : ℝ), gB (w u.toNNReal)) =ᵐ[P]
      fun w => ∫ u in (0 : ℝ)..T, gB (w u.toNNReal) := by
    filter_upwards [htauf, hgAfter] with w hw ha
    by_cases hτT : tau w ≤ (T : ℝ≥0∞)
    · have haT : ((tau w).toNNReal : ℝ) ≤ T := by
        rw [← ENNReal.coe_toNNReal hw] at hτT
        exact_mod_cast hτT
      have hclip : clip T w = (tau w).toNNReal := by simp only [clip, min_eq_left hτT]
      rw [hclip]
      have hzero : (∫ u in ((tau w).toNNReal : ℝ)..T, gB (w u.toNNReal)) = 0 := by
        calc
          _ = ∫ u in ((tau w).toNNReal : ℝ)..T, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro u hu
            have hau : ((tau w).toNNReal : ℝ) ≤ u :=
              (show u ∈ Icc ((tau w).toNNReal : ℝ) T from by
                simpa only [uIcc_of_le haT] using hu).1
            have hu0 : 0 ≤ u := (tau w).toNNReal.2.trans hau
            have hn : (tau w).toNNReal ≤ u.toNNReal := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
              exact hau
            exact ha u.toNNReal hn
          _ = 0 := intervalIntegral.integral_zero
      have hcont : Continuous (fun u : ℝ => gB (w u.toNNReal)) :=
        hgBc.comp (w.continuous.comp continuous_real_toNNReal)
      have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable (0 : ℝ) ((tau w).toNNReal : ℝ))
        (hcont.intervalIntegrable ((tau w).toNNReal : ℝ) T)
      rwa [hzero, add_zero] at hs
    · have hclip : clip T w = T := by
        dsimp only [clip]
        rw [min_eq_right (le_of_not_ge hτT), ENNReal.toNNReal_coe]
      rw [hclip]
  have hFixedMean (T : ℝ≥0) :
      (∫ w, fB (w T) ∂P) = ∫ w, fB (w (clip T w)) ∂P := by
    have hs := (twoLocus_integral_bounded_stopped_dynkin hP
      fB gB hfBc hgBc hMPB T).2.2
    change (∫ w, fB (w (clip T w)) ∂P) = fB x0 +
      ∫ w, (∫ u in (0 : ℝ)..(clip T w : ℝ), gB (w u.toNNReal)) ∂P at hs
    have he := (hDynkinMean fB gB hfBc hgBc hMPB 0 T (by positivity)).1
    have hstart : (∫ w, fB (w 0) ∂P) = fB x0 := by
      rw [integral_congr_ae (hP.2.1.mono fun w hw => congrArg fB hw)]
      simp
    rw [hstart] at he
    simp only [NNReal.coe_zero] at he
    rw [integral_congr_ae (hCompClip T)] at hs
    linarith only [he, hs]
  have hStopLimit : Tendsto (fun n : ℕ => ∫ w, fB (w (n : ℝ≥0)) ∂P) atTop
      (𝓝 (∫ w, fB (w (tau w).toNNReal) ∂P)) := by
    obtain ⟨C, hC⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hfBc.continuousOn
    have hi (n : ℕ) : Integrable (fun w => fB (w (clip n w))) P :=
      hStateInt P hP.2.2.1 fB hfBc (clip n) (hClipm n)
    have hb (n : ℕ) : ∀ᵐ w ∂P, ‖fB (w (clip n w))‖ ≤ |C| := by
      filter_upwards [hP.2.2.1] with w hw
      exact (hC _ (hw _)).trans (le_abs_self C)
    have ht : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => fB (w (clip n w))) atTop
        (𝓝 (fB (w (tau w).toNNReal))) := by
      filter_upwards [htauf] with w hw
      obtain ⟨N, hN⟩ := exists_nat_ge (tau w).toNNReal
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : tau w ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hw]
        exact_mod_cast hN.trans (show (N : ℝ≥0) ≤ (n : ℝ≥0) by exact_mod_cast hn)
      simp only [clip, min_eq_left hle]
    have hlim := tendsto_integral_of_dominated_convergence (fun _ => |C|)
      (fun n => (hi n).aestronglyMeasurable) (integrable_const |C|) hb ht
    simpa only [← hFixedMean] using hlim
  have hBMeanLimit : Tendsto (fun n : ℕ => ∫ w, B (w (n : ℝ≥0)) ∂Q) atTop
      (𝓝 (∫ w, B (w (tau w).toNNReal) ∂Q)) := by
    simpa only [hDensity B hBc hBunit, hTerminalMean, fB] using hStopLimit.div_const p
  have hYMeanLimit : Tendsto (fun n : ℕ => ∫ w, Y (w (n : ℝ≥0)) ∂Q) atTop (𝓝 1) := by
    have hlateQ : ∀ᵐ w ∂Q, w ∈ F → ∀ t : ℝ≥0,
        (tau w).toNNReal ≤ t → Y (w t) = 1 :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le hLate
    have hFQ : ∀ᵐ w ∂Q, w ∈ F := ProbabilityTheory.ae_cond_mem hF
    have ht : ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => Y (w (n : ℝ≥0))) atTop (𝓝 1) := by
      filter_upwards [hlateQ, hFQ] with w hl hwF
      obtain ⟨N, hN⟩ := exists_nat_ge (tau w).toNNReal
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hl hwF (n : ℝ≥0)
        (hN.trans (show (N : ℝ≥0) ≤ (n : ℝ≥0) by exact_mod_cast hn))).symm
    have hi (n : ℕ) : Integrable (fun w => Y (w (n : ℝ≥0))) Q :=
      hStateInt Q hQmem Y hYc (fun _ => n) measurable_const
    have hb (n : ℕ) : ∀ᵐ w ∂Q, ‖Y (w (n : ℝ≥0))‖ ≤ 1 := by
      filter_upwards [hQmem] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (hYunit _ (hw _)).1]
      exact (hYunit _ (hw _)).2
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hi n).aestronglyMeasurable) (integrable_const 1) hb ht
  change Integrable (fun w => B (w (tau w).toNNReal)) Q ∧ ∀ t : ℝ≥0,
    Integrable (fun w => B (w t)) Q ∧ Integrable (fun w => Y (w t)) Q ∧
      |(∫ w, B (w (tau w).toNNReal) ∂Q) - ∫ w, B (w t) ∂Q| ≤
        1 - ∫ w, Y (w t) ∂Q
  refine ⟨hStateInt Q hQmem B hBc (fun w => (tau w).toNNReal) htaum.ennreal_toNNReal, ?_⟩
  intro t
  refine ⟨hStateInt Q hQmem B hBc (fun _ => t) measurable_const,
    hStateInt Q hQmem Y hYc (fun _ => t) measurable_const, ?_⟩
  have hlimL := (hBMeanLimit.sub_const (∫ w, B (w t) ∂Q)).abs
  have hlimR := hYMeanLimit.sub_const (∫ w, Y (w t) ∂Q)
  apply le_of_tendsto_of_tendsto hlimL hlimR
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hCompare hMPB hMPY hDbar t n (hN.trans (by exact_mod_cast hn))

end Rhone.Diffusion
