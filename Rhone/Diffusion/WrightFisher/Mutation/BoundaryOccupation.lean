/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.OccupationPolynomial
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Zero boundary occupation under positive Wright–Fisher mutation -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_boundary_occupation_integral_zero
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 0 < theta1) (h2 : 0 ≤ theta2) (T : ℝ≥0) :
    let O : C(ℝ≥0, ℝ) → ℝ := fun w => ∫ u in (0 : ℝ)..(T : ℝ),
      ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)
    Integrable O P ∧ (∫ w, O w ∂P) = 0 := by
  classical
  intro O
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let p : ℕ → ℝ[X] := fun n => C (1/((n : ℝ)+1)) * (1-(1-X)^(n+1))
  have ha := wrightFisher_lowerOccupation_polynomial_approximation s theta1 theta2
  change (∀ n : ℕ, ∀ z ∈ Icc (0 : ℝ) 1,
      (p n).eval z ∈ Icc (0 : ℝ) (1/((n : ℝ)+1)) ∧
        ‖wfSelectionMutationGenerator s theta1 theta2 (fun y => (p n).eval y) z‖ ≤
          |s|+|theta1|/2+|theta2|/2+1/2) ∧ _ at ha
  obtain ⟨hb, hlimit⟩ := ha
  let C0 : ℝ := |s|+theta1/2+theta2/2+1/2
  let A (n : ℕ) : ℝ → ℝ :=
    wfSelectionMutationGenerator s theta1 theta2 (fun y => (p n).eval y)
  let F (n : ℕ) (v : ℝ≥0) (w : E) := (p n).eval (w v)
  let G (n : ℕ) (w : E) (u : ℝ) := A n (w u.toNNReal)
  let J (n : ℕ) (w : E) := ∫ u in (0 : ℝ)..(T : ℝ), G n w u
  have hAb (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ‖A n z‖ ≤ C0 := by
    simpa only [A, C0, abs_of_nonneg h1.le, abs_of_nonneg h2] using (hb n z hz).2
  have hAc (n : ℕ) : Continuous (A n) := by
    have hfc : ContDiff ℝ 2 (fun y => (p n).eval y) := by
      simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (p n) 2
    have h0 := continuous_wfGenerator hfc
    have h1c : Continuous (deriv (fun y => (p n).eval y)) := by
      have he : deriv (fun y => (p n).eval y) = fun z => (p n).derivative.eval z :=
        funext fun z => (p n).deriv (x := z)
      rw [he]
      exact (p n).derivative.continuous
    change Continuous (fun z => wfGenerator (fun y => (p n).eval y) z +
      (s*z*(1-z)+(theta1*(1-z)-theta2*z)/2)*deriv (fun y => (p n).eval y) z)
    fun_prop
  have hGc (n : ℕ) : Continuous (G n).uncurry :=
    (hAc n).comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hJc (n : ℕ) : Continuous (J n) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hGc n) _ _
  have hJb (n : ℕ) : ∀ᵐ w ∂P, ‖J n w‖ ≤ C0*T := by
    filter_upwards [hP.mem] with w hw
    simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (T : ℝ)) (C := C0) (fun u _ => hAb n _ (hw _)))
  have hJi (n : ℕ) : Integrable (J n) P :=
    Integrable.mono' (integrable_const (C0*T)) (hJc n).aestronglyMeasurable (hJb n)
  have hFb (n : ℕ) (v : ℝ≥0) : ∀ᵐ w ∂P, ‖F n v w‖ ≤ 1/((n : ℝ)+1) := by
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hb n _ (hw _)).1.1]
    exact (hb n _ (hw _)).1.2
  have hFi (n : ℕ) (v : ℝ≥0) : Integrable (F n v) P :=
    Integrable.of_bound ((p n).continuous.comp (continuous_eval_const v)).aestronglyMeasurable
      (1/((n : ℝ)+1)) (hFb n v)
  have hFmean (v : ℝ≥0) : Tendsto (fun n => ∫ w, F n v w ∂P) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (hFb n v)
  have hJmean (n : ℕ) :
      (∫ w, J n w ∂P) = (∫ w, F n T w ∂P) - ∫ w, F n 0 w ∂P := by
    have hm := hP.martingale (fun y => (p n).eval y) ⟨p n, rfl⟩
      0 T zero_le 0 Fin.elim0 (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] at hm
    change (∫ w, F n T w - F n 0 w - J n w ∂P) = 0 at hm
    have hd : Integrable (fun w => F n T w - F n 0 w) P := by
      convert (hFi n T).sub (hFi n 0) using 1
    rw [integral_sub hd (hJi n), integral_sub (hFi n T) (hFi n 0)] at hm
    linarith
  have hJmeanlim : Tendsto (fun n => ∫ w, J n w ∂P) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hJmean, sub_zero] using (hFmean T).sub (hFmean 0)
  have hJlim : ∀ᵐ w ∂P, Tendsto (fun n => J n w) atTop (𝓝 (theta1/2*O w)) := by
    filter_upwards [hP.mem] with w hw
    have hi : Tendsto (fun n => J n w) atTop
        (𝓝 (∫ u in (0 : ℝ)..(T : ℝ),
          theta1/2*({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => C0)
      · exact Eventually.of_forall fun n =>
          ((hAc n).comp (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => hAb n _ (hw _)
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun u _ => hlimit _ (hw _)
    simpa only [intervalIntegral.integral_const_mul] using hi
  have hLmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hJc n).aestronglyMeasurable) hJlim
  have hOmeas : AEStronglyMeasurable O P := by
    have hh := hLmeas.const_mul (theta1/2)⁻¹
    have hne : theta1/2 ≠ 0 := by positivity
    convert hh using 1
    funext w
    field_simp
  have hOnorm (w : E) : ‖O w‖ ≤ (T : ℝ) := by
    have hi (z : ℝ) : ‖({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) z‖ ≤ 1 := by
      by_cases hz : z=0 <;> simp [hz]
    simpa only [one_mul, sub_zero, abs_of_nonneg T.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ)) (fun u _ => hi _))
  have hOi : Integrable O P := Integrable.of_bound hOmeas T (ae_of_all _ hOnorm)
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : E => C0*T)
    (fun n => (hJc n).aestronglyMeasurable) (integrable_const _) hJb hJlim
  have he : (∫ w, theta1/2*O w ∂P) = 0 := tendsto_nhds_unique hlim hJmeanlim
  rw [integral_const_mul] at he
  refine ⟨hOi, ?_⟩
  rcases mul_eq_zero.mp he with hh | hh
  · exfalso
    exact (ne_of_gt (half_pos h1)) hh
  · exact hh

theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_boundary_occupation_zero_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 0 < theta1) (h2 : 0 ≤ theta2) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      (∫ u in (0 : ℝ)..(T : ℝ),
        ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)) = 0 := by
  classical
  have hnon (w : C(ℝ≥0, ℝ)) (u : ℝ) :
      0 ≤ ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal) := by
    by_cases h : w u.toNNReal=0 <;> simp [h]
  have hint (w : C(ℝ≥0, ℝ)) (a b : ℝ) :
      IntervalIntegrable
        (fun u : ℝ => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal))
        volume a b := by
    apply intervalIntegrable_iff.mpr
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      Real.isFiniteMeasure_restrict_Ioc _ _
    have hi : Measurable (fun z : ℝ => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) z) :=
      measurable_const.indicator (measurableSet_singleton (0 : ℝ))
    apply Integrable.of_bound
      (hi.comp (w.continuous.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable 1
    exact ae_of_all _ fun u : ℝ => by
      by_cases h : w u.toNNReal=0 <;> simp [h]
  have hn (n : ℕ) : ∀ᵐ w ∂P,
      (∫ u in (0 : ℝ)..(n : ℝ),
        ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)) = 0 := by
    have hm := hP.lower_boundary_occupation_integral_zero h1 h2 (n : ℝ≥0)
    exact (integral_eq_zero_iff_of_nonneg (fun w =>
      intervalIntegral.integral_nonneg (by positivity) (fun u _ => hnon w u)) hm.1).mp hm.2
  filter_upwards [ae_all_iff.mpr hn] with w hw
  intro T
  obtain ⟨n, hnT⟩ := exists_nat_ge T
  have hle := intervalIntegral.integral_mono_interval (a := (0 : ℝ)) (b := (T : ℝ))
    (c := (0 : ℝ)) (d := (n : ℝ)) le_rfl T.coe_nonneg (by exact_mod_cast hnT)
    (ae_of_all _ fun u => hnon w u) (hint w 0 n)
  rw [hw n] at hle
  exact le_antisymm hle (intervalIntegral.integral_nonneg T.coe_nonneg (fun u _ => hnon w u))

theorem IsWrightFisherSelectionMutationDiffusionLaw.upper_boundary_occupation_integral_zero
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h2 : 0 < theta2) (T : ℝ≥0) :
    let O : C(ℝ≥0, ℝ) → ℝ := fun w => ∫ u in (0 : ℝ)..(T : ℝ),
      ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)
    Integrable O P ∧ (∫ w, O w ∂P) = 0 := by
  classical
  intro O
  let OL : C(ℝ≥0, ℝ) → ℝ := fun w => ∫ u in (0 : ℝ)..(T : ℝ),
    ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)
  have hr := hP.reflect.lower_boundary_occupation_integral_zero h2 h1 T
  change Integrable OL (wfSMReflectLaw P) ∧ (∫ w, OL w ∂wfSMReflectLaw P) = 0 at hr
  have heq (w : C(ℝ≥0, ℝ)) : OL (wfSMReflectPath w) = O w := by
    apply intervalIntegral.integral_congr
    intro u _
    change ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (1-w u.toNNReal) =
      ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)
    by_cases h : w u.toNNReal=1
    · simp [h]
    · have h' : 1-w u.toNNReal ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, h']
  have hri : Integrable OL (P.map wfSMReflectPath) := hr.1
  have hi := hri.comp_measurable continuous_wfSMReflectPath.measurable
  have hOi : Integrable O P := hi.congr (ae_of_all _ heq)
  have he := integral_map continuous_wfSMReflectPath.measurable.aemeasurable
    hri.aestronglyMeasurable
  have hz : (∫ w, OL (wfSMReflectPath w) ∂P) = 0 := by
    rw [← he]
    exact hr.2
  refine ⟨hOi, ?_⟩
  rw [integral_congr_ae (ae_of_all _ heq)] at hz
  exact hz

theorem IsWrightFisherSelectionMutationDiffusionLaw.upper_boundary_occupation_zero_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h2 : 0 < theta2) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      (∫ u in (0 : ℝ)..(T : ℝ),
        ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)) = 0 := by
  classical
  have hr := hP.reflect.lower_boundary_occupation_zero_ae h2 h1
  have hap := ae_of_ae_map continuous_wfSMReflectPath.measurable.aemeasurable hr
  filter_upwards [hap] with w hw
  intro T
  have hh := hw T
  have heq : (∫ u in (0 : ℝ)..(T : ℝ),
      ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) ((wfSMReflectPath w) u.toNNReal)) =
      ∫ u in (0 : ℝ)..(T : ℝ),
        ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal) := by
    apply intervalIntegral.integral_congr
    intro u _
    change ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (1-w u.toNNReal) =
      ({1} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w u.toNNReal)
    by_cases h : w u.toNNReal=1
    · simp [h]
    · have h' : 1-w u.toNNReal ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, h']
  rw [← heq]
  exact hh

end Rhone.Diffusion
