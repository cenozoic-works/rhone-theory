/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.NeutralDegreeExtinction
public import Rhone.Diffusion.WrightFisher.DegreeExtinctionMoment
public import Rhone.Diffusion.WrightFisher.OneWayBoundaryAbsorption
public import Rhone.Diffusion.WrightFisher.Mutation.Relaxation

/-! # Quantitative hitting-time bounds for the actual absorbing diffusion boundary -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

theorem wfUpperBoundary_real_compl_le_of_moment_defect
    (P : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P]
    (t : ℝ≥0) (hmem : ∀ᵐ w ∂P, w t ∈ Set.Icc (0 : ℝ) 1)
    (u : ℝ) (hu : ∀ n : ℕ, 1 - (∫ w, w t ^ n ∂P) ≤ u) :
    P.real {w | w t ≠ 1} ≤ u := by
  let A : Set C(ℝ≥0, ℝ) := {w | w t = 1}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (continuous_eval_const t).measurable measurable_const
  let g := A.indicator (fun _ => (1 : ℝ))
  have hg : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => w t ^ n) atTop (𝓝 (g w)) := by
    filter_upwards [hmem] with w hw
    by_cases hz : w t = 1
    · have hwA : w ∈ A := hz
      simp [g, Set.indicator_of_mem hwA, hz]
    · have hwA : w ∉ A := hz
      rw [show g w = 0 by exact Set.indicator_of_notMem hwA _]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hw.1 (lt_of_le_of_ne hw.2 hz)
  have hI := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun (n : ℕ) (w : C(ℝ≥0, ℝ)) => w t ^ n) (f := g) (fun _ => 1)
    (fun n => ((continuous_eval_const t).pow n).measurable.aestronglyMeasurable)
    (integrable_const 1)
    (fun n => hmem.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw.1 _)]
      exact pow_le_one₀ hw.1 hw.2) hg
  have hG : (∫ w, g w ∂P) = P.real A := integral_indicator_one hA
  rw [hG] at hI
  have hLimit := le_of_tendsto (hI.const_sub 1) (Eventually.of_forall hu)
  change P.real Aᶜ ≤ u
  rw [measureReal_compl hA, probReal_univ]
  exact hLimit

theorem wfUpperBoundary_real_notHit_eq
    {sigma a x : ℝ} (ha : 0 ≤ a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma a 0 x P)
    (t : ℝ≥0) :
    P.real {w | ∀ s : ℝ≥0, s ≤ t → w s ≠ 1} = P.real {w | w t ≠ 1} := by
  have he : {w | ∀ s : ℝ≥0, s ≤ t → w s ≠ 1} =ᵐ[P] {w | w t ≠ 1} := by
    filter_upwards [hP.upper_boundary_absorbing_ae ha] with w hw
    apply propext
    exact ⟨fun h => h t le_rfl, fun h s hs h0 => h (hw s t hs h0)⟩
  exact congrArg ENNReal.toReal (measure_congr he)

theorem wfSelected_oneWay_upper_notHit_le
    {b a x : ℝ} (hb : 0 < b) (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a 0 x P)
    (t : ℝ≥0) :
    P.real {w | ∀ s : ℝ≥0, s ≤ t → w s ≠ 1} ≤
      2 * Real.exp (-wfDegreeExtinctionRate b a * t) := by
  let _ := hP.isProbabilityMeasure
  rw [wfUpperBoundary_real_notHit_eq ha.le hP]
  exact wfUpperBoundary_real_compl_le_of_moment_defect P t (hP.mem.mono fun w hw => hw t)
    _ (fun n => wfSelected_oneWay_upper_moment_defect_le hb ha hP n t)

theorem wfNeutral_oneWay_upper_notHit_bounds
    {a x : ℝ} (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 a 0 x P)
    (t : ℝ≥0) :
    (1 - x) * Real.exp ((-a / 2) * t) ≤ P.real {w | ∀ s : ℝ≥0, s ≤ t → w s ≠ 1} ∧
      P.real {w | ∀ s : ℝ≥0, s ≤ t → w s ≠ 1} ≤ (1 + a) * Real.exp ((-a / 2) * t) := by
  let _ := hP.isProbabilityMeasure
  rw [wfUpperBoundary_real_notHit_eq ha.le hP]
  constructor
  · let A : Set C(ℝ≥0, ℝ) := {w | w t ≠ 1}
    have hA : MeasurableSet A :=
      (measurableSet_eq_fun (continuous_eval_const t).measurable measurable_const).compl
    have hI : Integrable (fun w : C(ℝ≥0, ℝ) => w t) P := by
      refine Integrable.of_bound (continuous_eval_const t).measurable.aestronglyMeasurable 1 ?_
      filter_upwards [hP.mem] with w hw
      rw [Real.norm_of_nonneg (hw t).1]
      exact (hw t).2
    have hM : (∫ w, 1 - w t ∂P) ≤ ∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P := by
      apply integral_mono_ae ((integrable_const 1).sub hI) ((integrable_const 1).indicator hA)
      filter_upwards [hP.mem] with w hw
      by_cases hz : w ∈ A
      · rw [Set.indicator_of_mem hz]
        exact sub_le_self _ (hw t).1
      · have he : w t = 1 := of_not_not hz
        change 1 - w t ≤ A.indicator (fun _ => (1 : ℝ)) w
        rw [Set.indicator_of_notMem hz, he, sub_self]
    have hAInt : (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = P.real A :=
      integral_indicator_one hA
    have hfInt : (∫ w, 1 - w t ∂P) = 1 - ∫ w, w t ∂P := by
      rw [integral_sub (integrable_const 1) hI, integral_const, probReal_univ, one_smul]
    rw [hAInt, hfInt, hP.mutation_mean ha.le le_rfl hP.start_mem t] at hM
    exact (show (1 - x) * Real.exp ((-a / 2) * t) = _ by
      rw [add_zero, div_self ha.ne', one_mul, show -a * (t : ℝ) / 2 = (-a / 2) * t by ring]
      ring).trans_le hM
  · apply wfUpperBoundary_real_compl_le_of_moment_defect P t
      (hP.mem.mono fun w hw => hw t)
    intro n
    let Q := wfUnboundedTransition 0 a le_rfl ha.le
    let H (m : ℕ) := x ^ m
    have h0 (m : ℕ) : 0 ≤ H m := pow_nonneg hP.start_mem.1 _
    have h1 (m : ℕ) : |H m| ≤ 1 := by
      rw [abs_of_nonneg (h0 m)]
      exact pow_le_one₀ hP.start_mem.1 hP.start_mem.2
    have hSum := hasSum_wfUnboundedTransition_mul 0 a le_rfl ha.le H zero_le_one h1 n t.property
    have hLe : Q t n 0 ≤ (∫ w, w t ^ n ∂P) := by
      have hP' : IsWrightFisherSelectionMutationDiffusionLaw (-0) a 0 x P := by simpa
      rw [integral_pow_eq_wfSelected_unboundedDual le_rfl ha.le hP']
      have h := hSum.summable.le_tsum 0 (fun j _ =>
        mul_nonneg (wfUnboundedTransition_nonneg 0 a le_rfl ha.le t.property n j) (h0 j))
      have he : Q t n 0 = wfUnboundedTransition 0 a le_rfl ha.le t n 0 * H 0 := by simp [Q, H]
      exact he.trans_le h
    have h := (wfUnboundedTransition_neutral_extinction_bounds a ha n t.property).2
    have hV := (wfNeutralDegreeExtinctionPayoff_le_live a ha n).trans
      (show wfDegreeLive n ≤ 1 by unfold wfDegreeLive; split <;> norm_num)
    refine ((sub_le_sub_left hLe 1).trans h).trans ?_
    have hE := (mul_le_mul_of_nonneg_left hV (Real.exp_pos ((-a / 2) * t)).le).trans_eq
      (mul_one _)
    exact mul_le_mul_of_nonneg_left hE (by positivity)

theorem ae_wfOneWay_upper_eventually_of_exp_tail
    {sigma a x C c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma a 0 x P)
    (hTail : ∀ t : ℝ≥0, P.real {w | w t ≠ 1} ≤ C * Real.exp (-c * t)) :
    ∀ᵐ w ∂P, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → w t = 1 := by
  let _ := hP.isProbabilityMeasure
  let E (n : ℕ) : Set C(ℝ≥0, ℝ) := {w | w n ≠ 1}
  have hS : Summable (fun n : ℕ => C * Real.exp (-c * n)) :=
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc) (fun _ => le_rfl)).mul_left C
  have hTop : (∑' n, P (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal (measure_ne_top P (E n))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [E, NNReal.coe_natCast] using hTail n
  filter_upwards [ae_eventually_notMem hTop, hP.upper_boundary_absorbing_ae ha] with w hw hAbs
  obtain ⟨N, hN⟩ := hw.exists
  exact ⟨N, fun t ht => hAbs N t ht (of_not_not hN)⟩

theorem ae_wfSelected_oneWay_upper_eventually
    {b a x : ℝ} (hb : 0 < b) (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a 0 x P) :
    ∀ᵐ w ∂P, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → w t = 1 := by
  apply ae_wfOneWay_upper_eventually_of_exp_tail (C := 2) ha.le
    (wfDegreeExtinctionRate_pos b a hb ha) hP
  intro t
  rw [← wfUpperBoundary_real_notHit_eq ha.le hP t]
  exact wfSelected_oneWay_upper_notHit_le hb ha hP t

theorem ae_wfNeutral_oneWay_upper_eventually
    {a x : ℝ} (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 a 0 x P) :
    ∀ᵐ w ∂P, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → w t = 1 := by
  apply ae_wfOneWay_upper_eventually_of_exp_tail (C := 1 + a) ha.le (half_pos ha) hP
  intro t
  rw [← wfUpperBoundary_real_notHit_eq ha.le hP t]
  simpa only [neg_div] using (wfNeutral_oneWay_upper_notHit_bounds ha hP t).2

theorem wfSelected_oneWay_lower_notHit_le
    {b a x : ℝ} (hb : 0 < b) (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw b 0 a x P)
    (t : ℝ≥0) :
    P.real {w | ∀ s : ℝ≥0, s ≤ t → w s ≠ 0} ≤
      2 * Real.exp (-wfDegreeExtinctionRate b a * t) := by
  have hTail := wfSelected_oneWay_upper_notHit_le hb ha hP.reflect t
  rw [wfUpperBoundary_real_notHit_eq ha.le hP.reflect] at hTail
  have hm : MeasurableSet {w : C(ℝ≥0, ℝ) | w t ≠ 1} :=
    (measurableSet_eq_fun (continuous_eval_const t).measurable measurable_const).compl
  unfold wfSMReflectLaw at hTail
  rw [map_measureReal_apply continuous_wfSMReflectPath.measurable hm] at hTail
  have he : {w : C(ℝ≥0, ℝ) | ∀ s : ℝ≥0, s ≤ t → w s ≠ 0} =ᵐ[P]
      wfSMReflectPath ⁻¹' {w : C(ℝ≥0, ℝ) | w t ≠ 1} := by
    filter_upwards [hP.lower_boundary_absorbing_ae ha.le] with w hw
    apply propext
    change (∀ s : ℝ≥0, s ≤ t → w s ≠ 0) ↔ 1 - w t ≠ 1
    constructor
    · intro h he
      exact h t le_rfl (by linarith)
    · intro h s hst hs
      exact h (by rw [hw s t hst hs, sub_zero])
  rw [Measure.real, measure_congr he]
  exact hTail

theorem ae_wfSelected_oneWay_lower_eventually
    {b a x : ℝ} (hb : 0 < b) (ha : 0 < a)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw b 0 a x P) :
    ∀ᵐ w ∂P, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → w t = 0 := by
  have ha' := ae_wfSelected_oneWay_upper_eventually hb ha hP.reflect
  have hp := ae_of_ae_map continuous_wfSMReflectPath.measurable.aemeasurable ha'
  filter_upwards [hp] with w hw
  obtain ⟨N, hN⟩ := hw
  refine ⟨N, fun t ht => ?_⟩
  have h := hN t ht
  change 1 - w t = 1 at h
  linarith

end Rhone.Diffusion
