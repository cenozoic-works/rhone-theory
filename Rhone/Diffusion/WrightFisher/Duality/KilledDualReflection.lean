/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualProcessLaw
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection

/-! # The killed moment dual for selection of either sign -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain Rhone.Probability
open scoped NNReal

noncomputable def wfReflectedHistMoment (P : Measure C(ℝ≥0, ℝ)) (S : Finset ℝ≥0)
    (e : ℝ≥0 → ℕ) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ w, clampUnit (1 - w u.toNNReal) ^ n * ∏ t ∈ S, clampUnit (1 - w t) ^ e t ∂P

theorem wfHistMoment_reflectLaw (P : Measure C(ℝ≥0, ℝ)) (S : Finset ℝ≥0)
    (e : ℝ≥0 → ℕ) (n : ℕ) (u : ℝ) :
    wfHistMoment (wfSMReflectLaw P) S e n u = wfReflectedHistMoment P S e n u := by
  unfold wfHistMoment wfSMReflectLaw wfReflectedHistMoment
  have h : Continuous (fun w : C(ℝ≥0, ℝ) =>
      clampUnit (w u.toNNReal) ^ n * ∏ t ∈ S, clampUnit (w t) ^ e t) :=
    ((continuous_clampUnit.comp (continuous_eval_const u.toNNReal)).pow n).mul
      (continuous_histProd S e)
  rw [integral_map continuous_wfSMReflectPath.measurable.aemeasurable
    h.measurable.aestronglyMeasurable]
  rfl

theorem wfSelected_reflectedHistMoment_killedTrajectory
    {s a d x : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw s a d x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (u : ℝ≥0) (hS : ∀ v ∈ S, v ≤ u) (n : ℕ) (t : ℝ≥0) :
    wfReflectedHistMoment P S e n ((u : ℝ) + t) =
      ∫ w, (wfKilledTrajectory s d a hs hd ha n w t).elim 0
        (fun m => wfReflectedHistMoment P S e m u) ∂jumpClockMeasure := by
  simpa only [wfHistMoment_reflectLaw] using
    wfSelected_histMoment_killedTrajectory hs hd ha hP.reflect S e u hS n t

theorem integral_one_sub_pow_eq_wfSelected_killedTrajectory
    {s a d x : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw s a d x P)
    (n : ℕ) (t : ℝ≥0) :
    (∫ w, (1 - w t) ^ n ∂P) =
      ∫ w, (wfKilledTrajectory s d a hs hd ha n w t).elim 0 (fun m => (1 - x) ^ m)
        ∂jumpClockMeasure := by
  have h := integral_pow_eq_wfSelected_killedTrajectory hs hd ha hP.reflect n t
  unfold wfSMReflectLaw at h
  have hM : Measurable (fun w : C(ℝ≥0, ℝ) => w t ^ n) :=
    (continuous_eval_const t).measurable.pow_const n
  rw [integral_map continuous_wfSMReflectPath.measurable.aemeasurable
    hM.aestronglyMeasurable] at h
  exact h

noncomputable def wfDualAlleleFrequency (s x : ℝ) : ℝ :=
  if s ≤ 0 then x else 1 - x

noncomputable def wfDualTowardMutation (s a d : ℝ) : ℝ := if s ≤ 0 then a else d

noncomputable def wfDualAwayMutation (s a d : ℝ) : ℝ := if s ≤ 0 then d else a

theorem wfDualTowardMutation_nonneg (s : ℝ) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ wfDualTowardMutation s a d := by unfold wfDualTowardMutation; split <;> assumption

theorem wfDualAwayMutation_nonneg (s : ℝ) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ wfDualAwayMutation s a d := by unfold wfDualAwayMutation; split <;> assumption

noncomputable def wfDualCoordinateLaw (s : ℝ) (P : Measure C(ℝ≥0, ℝ)) :
    Measure C(ℝ≥0, ℝ) := if s ≤ 0 then P else wfSMReflectLaw P

theorem IsWrightFisherSelectionMutationDiffusionLaw.dualCoordinate
    {s a d x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s a d x P) :
    IsWrightFisherSelectionMutationDiffusionLaw (-|s|) (wfDualTowardMutation s a d)
      (wfDualAwayMutation s a d) (wfDualAlleleFrequency s x) (wfDualCoordinateLaw s P) := by
  by_cases hs : s ≤ 0
  · simpa [wfDualAlleleFrequency, wfDualTowardMutation, wfDualAwayMutation,
      wfDualCoordinateLaw, hs, abs_of_nonpos hs] using hP
  · simpa [wfDualAlleleFrequency, wfDualTowardMutation, wfDualAwayMutation,
      wfDualCoordinateLaw, hs, abs_of_nonneg (le_of_not_ge hs)] using hP.reflect

theorem wfSelectionMutationGenerator_dualAllele
    (s a d : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    wfSelectionMutationGenerator s a d (fun y => p.eval (wfDualAlleleFrequency s y)) x =
      wfSelectionMutationGenerator (-|s|) (wfDualTowardMutation s a d) (wfDualAwayMutation s a d)
        p.eval (wfDualAlleleFrequency s x) := by
  by_cases hs : s ≤ 0
  · simp [wfDualAlleleFrequency, wfDualTowardMutation, wfDualAwayMutation, hs, abs_of_nonpos hs]
  · simp only [wfDualAlleleFrequency, wfDualTowardMutation, wfDualAwayMutation, hs, ite_false,
      abs_of_nonneg (le_of_not_ge hs)]
    exact wfSelectionMutationGenerator_reflect s a d p x

theorem integral_dualAllele_pow_eq_wfSelected_killedTrajectory
    {s a d x : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw s a d x P)
    (n : ℕ) (t : ℝ≥0) :
    (∫ w, wfDualAlleleFrequency s (w t) ^ n ∂P) =
      ∫ w, (wfKilledTrajectory |s| (wfDualTowardMutation s a d) (wfDualAwayMutation s a d)
        (abs_nonneg s) (wfDualTowardMutation_nonneg s ha hd) (wfDualAwayMutation_nonneg s ha hd)
        n w t).elim 0 (fun m => wfDualAlleleFrequency s x ^ m) ∂jumpClockMeasure := by
  by_cases hs : s ≤ 0
  · have hP' : IsWrightFisherSelectionMutationDiffusionLaw (-(-s)) a d x P := by simpa
    simpa only [wfDualAlleleFrequency, wfDualTowardMutation, wfDualAwayMutation, hs, ite_true,
      abs_of_nonpos hs] using integral_pow_eq_wfSelected_killedTrajectory (neg_nonneg.mpr hs)
        ha hd hP' n t
  · have hs' := le_of_not_ge hs
    simpa only [wfDualAlleleFrequency, wfDualTowardMutation, wfDualAwayMutation, hs, ite_false,
      abs_of_nonneg hs'] using integral_one_sub_pow_eq_wfSelected_killedTrajectory hs' ha hd hP n t

theorem integral_pow_eq_wfSelected_killedTrajectory_binomial
    {s a d x : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw s a d x P)
    (n : ℕ) (t : ℝ≥0) :
    (∫ w, w t ^ n ∂P) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k * (n.choose k : ℝ)) *
        ∫ w, (wfKilledTrajectory s d a hs hd ha k w t).elim 0 (fun m => (1 - x) ^ m)
          ∂jumpClockMeasure := by
  let _ := hP.isProbabilityMeasure
  let C (k : ℕ) : ℝ := (-1 : ℝ) ^ k * (n.choose k : ℝ)
  have hbin (w : C(ℝ≥0, ℝ)) : w t ^ n =
      ∑ k ∈ Finset.range (n + 1), C k * (1 - w t) ^ k := by
    have h := add_pow (-(1 - w t)) (1 : ℝ) n
    rw [show -(1 - w t) + 1 = w t by ring] at h
    rw [show -(1 - w t) = (-1 : ℝ) * (1 - w t) by ring] at h
    simp only [one_pow, mul_one, mul_pow] at h
    rw [h]
    exact Finset.sum_congr rfl (fun k _ => by dsimp only [C]; ring)
  have hI (k : ℕ) : Integrable (fun w => C k * (1 - w t) ^ k) P := by
    have hM : Continuous (fun w : C(ℝ≥0, ℝ) => C k * (1 - w t) ^ k) :=
      continuous_const.mul ((continuous_const.sub (continuous_eval_const t)).pow _)
    refine Integrable.of_bound hM.measurable.aestronglyMeasurable |C k| ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hw t).2) _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀
      (sub_nonneg.mpr (hw t).2) (sub_le_self _ (hw t).1))
  simp_rw [hbin]
  rw [integral_finsetSum _ (fun k _ => hI k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, integral_one_sub_pow_eq_wfSelected_killedTrajectory hs ha hd hP]

end Rhone.Diffusion
