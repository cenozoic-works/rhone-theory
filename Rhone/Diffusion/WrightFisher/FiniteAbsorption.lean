/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.AbsorptionPolynomial
public import Rhone.Diffusion.Boundary.ContinuousPathHitting
public import Rhone.Diffusion.MartingaleProblem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite boundary absorption of the neutral Wright–Fisher diffusion -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

noncomputable def wfInteriorOccupation (T : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..(T : ℝ),
    (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => 1) (w u.toNNReal)

theorem IsWrightFisherDiffusionLaw.interiorOccupation_le
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (T : ℝ≥0) :
    (∫ w, wfInteriorOccupation T w ∂P) ≤ 2 := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let F (n : ℕ) (w : E) := (wfAbsorptionPolynomial n).eval (w T)
  let G (n : ℕ) (w : E) (u : ℝ) :=
    (wfInteriorPolynomial (n + 1)).eval (w u.toNNReal)
  let O (n : ℕ) (w : E) := ∫ u in (0 : ℝ)..(T : ℝ), G n w u
  have hGc : ∀ n, Continuous (G n).uncurry := fun n =>
    (wfInteriorPolynomial (n + 1)).continuous.comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hOc : ∀ n, Continuous (O n) := fun n =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hGc n) _ _
  have hGtime : ∀ n w, Continuous (G n w) := fun n w =>
    (hGc n).comp (continuous_const.prodMk continuous_id)
  have hOb : ∀ n, ∀ᵐ w ∂P, ‖O n w‖ ≤ (T : ℝ) := by
    intro n
    filter_upwards [hP.mem] with w hw
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := G n w) (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ))
      (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..(T : ℝ), G n w u‖ ≤ (T : ℝ)
      calc
        _ ≤ 1 * |(T : ℝ) - 0| := hb
        _ = (T : ℝ) := by
          rw [one_mul, sub_zero]
          exact abs_of_nonneg (show (0 : ℝ) ≤ (T : ℝ) from T.2)
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
  have hOi : ∀ n, Integrable (O n) P := fun n =>
    Integrable.mono' (integrable_const (T : ℝ)) (hOc n).aestronglyMeasurable (hOb n)
  have hFi : ∀ n, Integrable (F n) P := by
    intro n
    refine Integrable.mono' (integrable_const (2 : ℝ))
      ((wfAbsorptionPolynomial n).continuous.comp
        (continuous_eval_const T)).aestronglyMeasurable ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfAbsorptionPolynomial_bounds n (hw T)).2
    · exact (wfAbsorptionPolynomial_bounds n (hw T)).1
  have hstarti : ∀ n, Integrable
      (fun w : E => (wfAbsorptionPolynomial n).eval (w 0)) P := by
    intro n
    apply (integrable_const ((wfAbsorptionPolynomial n).eval x)).congr
    filter_upwards [hP.start] with w hw
    rw [hw]
  have hEn : ∀ n, (∫ w, O n w ∂P) ≤ 2 := by
    intro n
    have hm := hP.martingale (fun y => (wfAbsorptionPolynomial n).eval y)
      ⟨wfAbsorptionPolynomial n, rfl⟩ 0 T zero_le 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      wfGenerator_wfAbsorptionPolynomial, intervalIntegral.integral_neg, sub_neg_eq_add] at hm
    have he := integral_add ((hFi n).sub (hstarti n)) (hOi n)
    have hs := integral_sub (hFi n) (hstarti n)
    simp only [Pi.sub_apply] at he hs
    change (∫ w, F n w - (wfAbsorptionPolynomial n).eval (w 0) + O n w ∂P) = 0 at hm
    rw [he, hs] at hm
    have hx : (∫ w : E, (wfAbsorptionPolynomial n).eval (w 0) ∂P) =
        (wfAbsorptionPolynomial n).eval x := by
      calc
        _ = ∫ _w : E, (wfAbsorptionPolynomial n).eval x ∂P :=
          integral_congr_ae (hP.start.mono fun w hw =>
            congrArg (fun y => (wfAbsorptionPolynomial n).eval y) hw)
        _ = (wfAbsorptionPolynomial n).eval x := by
          simpa only [probReal_univ, one_smul] using
            (integral_const (μ := P) ((wfAbsorptionPolynomial n).eval x))
    rw [hx] at hm
    have hn : 0 ≤ ∫ w, F n w ∂P := integral_nonneg_of_ae
      (hP.mem.mono fun w hw => (wfAbsorptionPolynomial_bounds n (hw T)).1)
    have hxbound := (wfAbsorptionPolynomial_bounds n hP.start_mem).2
    linarith
  have hconv : ∀ᵐ w ∂P, Tendsto (fun n => O n w) atTop
      (𝓝 (wfInteriorOccupation T w)) := by
    filter_upwards [hP.mem] with w hw
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (1 : ℝ))
    · exact Eventually.of_forall fun n => (hGtime n w).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
        · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun u _ => tendsto_wfInteriorPolynomial_eval (hw _)
  have hlim := tendsto_integral_of_dominated_convergence
    (fun _ : E => (T : ℝ)) (fun n => (hOc n).aestronglyMeasurable)
    (integrable_const _) hOb hconv
  exact le_of_tendsto hlim (Eventually.of_forall hEn)

theorem IsWrightFisherDiffusionLaw.boundary_hit_ae
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    ∀ᵐ w ∂P, ∃ t : ℝ≥0, w t = 0 ∨ w t = 1 := by
  classical
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let A : Set E := (⋃ n : ℕ,
    wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0))ᶜ
  have hAm : MeasurableSet A :=
    (MeasurableSet.iUnion fun n : ℕ =>
      (isClosed_wfHitsBy 0 (n : ℝ≥0)).measurableSet.union
        (isClosed_wfHitsBy 1 (n : ℝ≥0)).measurableSet).compl
  have hno : ∀ w ∈ A, ∀ t : ℝ≥0, w t ≠ 0 ∧ w t ≠ 1 := by
    intro w hw t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hnot : w ∉ wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0) := by
      intro hh
      exact hw (mem_iUnion.mpr ⟨n, hh⟩)
    exact ⟨fun h => hnot (Or.inl ⟨t, hn, h⟩),
      fun h => hnot (Or.inr ⟨t, hn, h⟩)⟩
  have hnonneg : ∀ T w, 0 ≤ wfInteriorOccupation T w := by
    intro T w
    exact intervalIntegral.integral_nonneg_of_forall T.2 fun u =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hi : ∀ T, Integrable (wfInteriorOccupation T) P := by
    intro T
    have hc : Continuous (fun p : E × ℝ => p.1 p.2.toNNReal) :=
      continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    have hm : StronglyMeasurable (fun p : E × ℝ =>
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (p.1 p.2.toNNReal)) :=
      ((measurable_const.indicator measurableSet_Ioo).comp hc.measurable).stronglyMeasurable
    have hmi := hm.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
    have hmeas : AEStronglyMeasurable (wfInteriorOccupation T) P := by
      change AEStronglyMeasurable (fun w : E => ∫ u in (0 : ℝ)..(T : ℝ),
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) P
      have heq : (fun w : E => ∫ u in (0 : ℝ)..(T : ℝ),
          (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) =
          (fun w : E => ∫ u in Ioc (0 : ℝ) (T : ℝ),
          (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) := by
        funext w
        exact intervalIntegral.integral_of_le T.2
      rw [heq]
      exact hmi.aestronglyMeasurable
    refine Integrable.mono' (integrable_const (T : ℝ)) hmeas (ae_of_all _ fun w => ?_)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal))
      (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ)) (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..(T : ℝ),
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)‖ ≤ (T : ℝ)
      calc
        _ ≤ 1 * |(T : ℝ) - 0| := hb
        _ = (T : ℝ) := by
          rw [one_mul, sub_zero]
          exact abs_of_nonneg (show (0 : ℝ) ≤ (T : ℝ) from T.2)
    · by_cases hu : w u.toNNReal ∈ Ioo (0 : ℝ) 1 <;> simp [hu]
  have hbound : ∀ n : ℕ, (n : ℝ) * P.real A ≤ 2 := by
    intro n
    have hind : Integrable (A.indicator (fun _ : E => (n : ℝ))) P :=
      (integrable_const _).indicator hAm
    have hle : ∀ᵐ w ∂P, A.indicator (fun _ : E => (n : ℝ)) w ≤
        wfInteriorOccupation (n : ℝ≥0) w := by
      filter_upwards [hP.mem] with w hw
      by_cases hwa : w ∈ A
      · have he : wfInteriorOccupation (n : ℝ≥0) w = (n : ℝ) := by
          unfold wfInteriorOccupation
          have hh : ∀ u : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))
              (w u.toNNReal) = 1 := by
            intro u
            have hunit := hw u.toNNReal
            have hn := hno w hwa u.toNNReal
            exact indicator_of_mem (show w u.toNNReal ∈ Ioo (0 : ℝ) 1 from
              ⟨lt_of_le_of_ne hunit.1 (Ne.symm hn.1),
                lt_of_le_of_ne hunit.2 hn.2⟩) _
          simp_rw [hh]
          simp
        simp only [indicator_of_mem hwa]
        exact le_of_eq he.symm
      · simpa only [indicator_of_notMem hwa] using hnonneg (n : ℝ≥0) w
    have hh := (integral_mono_ae hind (hi (n : ℝ≥0)) hle).trans
      (hP.interiorOccupation_le (n : ℝ≥0))
    simpa only [integral_indicator_const _ hAm, smul_eq_mul, mul_comm] using hh
  have hzero : P.real A = 0 := by
    by_contra hh
    have hp : 0 < P.real A := lt_of_le_of_ne (measureReal_nonneg) (Ne.symm hh)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / P.real A)
    have hg : 2 < (n : ℝ) * P.real A := (div_lt_iff₀ hp).mp hn
    exact (not_lt_of_ge (hbound n)) hg
  have hz : P A = 0 := (measureReal_eq_zero_iff).mp hzero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with w hw
  by_contra hn
  apply hw
  change w ∉ ⋃ n : ℕ, wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0)
  intro hu
  obtain ⟨n, hnn⟩ := mem_iUnion.mp hu
  rcases hnn with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact hn ⟨t, Or.inl ht⟩
  · exact hn ⟨t, Or.inr ht⟩

end Rhone.Diffusion
