/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeExtinction
public import Rhone.Diffusion.WrightFisher.Selection.UnboundedDual
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection

/-! # Boundary moment bounds from ancestral degree extinction -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal

theorem wfSelected_oneWay_upper_moment_defect_le
    {b a x : ℝ} (hb : 0 < b) (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a 0 x P)
    (n : ℕ) (t : ℝ≥0) :
    1 - (∫ w, w t ^ n ∂P) ≤ 2 * Real.exp (-wfDegreeExtinctionRate b a * t) := by
  let Q := wfUnboundedTransition b a hb.le ha.le
  let H (m : ℕ) := x ^ m
  have h0 (m : ℕ) : 0 ≤ H m := pow_nonneg hP.start_mem.1 _
  have h1 (m : ℕ) : |H m| ≤ 1 := by
    rw [abs_of_nonneg (h0 m)]
    exact pow_le_one₀ hP.start_mem.1 hP.start_mem.2
  have hSum := hasSum_wfUnboundedTransition_mul b a hb.le ha.le H zero_le_one h1 n t.property
  have hLe : Q t n 0 ≤ (∫ w, w t ^ n ∂P) := by
    rw [integral_pow_eq_wfSelected_unboundedDual hb.le ha.le hP]
    have h := hSum.summable.le_tsum 0 (fun j _ =>
      mul_nonneg (wfUnboundedTransition_nonneg b a hb.le ha.le t.property n j) (h0 j))
    have he : Q t n 0 = wfUnboundedTransition b a hb.le ha.le t n 0 * H 0 := by
      simp [H, Q]
    exact he.trans_le h
  exact (sub_le_sub_left hLe 1).trans
    (wfUnboundedTransition_degree_extinction_bound b a hb ha n t.property)

theorem wfSelected_oneWay_upper_tail_le
    {b a x ε : ℝ} (hb : 0 < b) (ha : 0 < a) (hε : 0 < ε)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a 0 x P)
    (t : ℝ≥0) :
    P.real {w | w t ≤ 1 - ε} ≤ 2 * Real.exp (-wfDegreeExtinctionRate b a * t) / ε := by
  let _ := hP.isProbabilityMeasure
  let E : Set C(ℝ≥0, ℝ) := {w | w t ≤ 1 - ε}
  let f (w : C(ℝ≥0, ℝ)) := 1 - w t
  have hE : MeasurableSet E :=
    measurableSet_le (continuous_eval_const t).measurable measurable_const
  have hf : Integrable f P := by
    refine Integrable.of_bound (measurable_const.sub
      (continuous_eval_const t).measurable).aestronglyMeasurable 1 ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hw t).2)]
    exact sub_le_self _ (hw t).1
  have hL : (∫ w, E.indicator (fun _ => ε) w ∂P) ≤ ∫ w, f w ∂P := by
    apply integral_mono_ae ((integrable_const ε).indicator hE) hf
    filter_upwards [hP.mem] with w hw
    by_cases he : w ∈ E
    · rw [Set.indicator_of_mem he]
      exact le_sub_comm.mp he
    · rw [Set.indicator_of_notMem he]
      exact sub_nonneg.mpr (hw t).2
  rw [integral_indicator_const ε hE, smul_eq_mul] at hL
  apply (le_div_iff₀ hε).mpr
  refine hL.trans ?_
  have hEval : Integrable (fun w : C(ℝ≥0, ℝ) => w t) P := by
    refine Integrable.of_bound (continuous_eval_const t).measurable.aestronglyMeasurable 1 ?_
    filter_upwards [hP.mem] with w hw
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hw t).1] using (hw t).2
  rw [show (∫ w, f w ∂P) = 1 - ∫ w, w t ∂P by
    dsimp only [f]
    rw [integral_sub (integrable_const 1) hEval, integral_const, probReal_univ, one_smul]]
  simpa only [pow_one] using wfSelected_oneWay_upper_moment_defect_le hb ha hP 1 t

theorem wfSelected_oneWay_lower_tail_le
    {b a x ε : ℝ} (hb : 0 < b) (ha : 0 < a) (hε : 0 < ε)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw b 0 a x P)
    (t : ℝ≥0) :
    P.real {w | ε ≤ w t} ≤ 2 * Real.exp (-wfDegreeExtinctionRate b a * t) / ε := by
  have h := wfSelected_oneWay_upper_tail_le hb ha hε hP.reflect t
  have hm : MeasurableSet {w : C(ℝ≥0, ℝ) | w t ≤ 1 - ε} :=
    measurableSet_le (continuous_eval_const t).measurable measurable_const
  unfold wfSMReflectLaw at h
  rw [map_measureReal_apply continuous_wfSMReflectPath.measurable hm] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext w
  change ε ≤ w t ↔ 1 - w t ≤ 1 - ε
  exact ⟨by intro h; linarith, by intro h; linarith⟩

end Rhone.Diffusion
