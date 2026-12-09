/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DegreeExtinction
public import Rhone.Diffusion.WrightFisher.BirthDeathJointLaw

/-! # Quantitative absorption of the actual ancestral degree trajectory -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Rhone.MarkovChain External.RandomTrees.Skorokhod
open scoped NNReal ENNReal

variable (b a : ℝ) (hb : 0 < b) (ha : 0 < a) (x : ℕ)

local notation "X" => wfDualTrajectory b a hb ha.le x
local notation "c" => wfDegreeExtinctionRate b a

theorem aemeasurable_wfDualTrajectory_apply (t : ℝ≥0) :
    AEMeasurable (fun w => X w t) jumpClockMeasure := by
  let T := (t : ℝ) + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  let u : Set.Icc (0 : ℝ) T := ⟨t, t.property, by dsimp only [T]; linarith⟩
  let : MeasurableSpace (D T ℕ) := borel _
  let : BorelSpace (D T ℕ) := ⟨rfl⟩
  have hM := (measurable_skorokhod_eval_discrete u).comp_aemeasurable
    (aemeasurable_wfDualCompactPath b a hb ha.le x hT)
  exact hM.congr ((ae_wfDualTrajectory_compact_restriction b a hb ha.le x hT).mono
    fun _ h => (h u).symm)

theorem wfDualTrajectory_real_degreeLive_le (t : ℝ≥0) :
    jumpClockMeasure.real {w | X w t ≠ 0} ≤ 2 * Real.exp (-c * t) := by
  let E : Set DualClockStream := {w | X w t = 0}
  have hNm : NullMeasurableSet E jumpClockMeasure :=
    (aemeasurable_wfDualTrajectory_apply b a hb ha x t).nullMeasurableSet_preimage
      (measurableSet_singleton 0)
  have hP := wfDualTrajectory_real_cylinder b a hb ha.le x (r := 0)
    (fun _ => t) monotone_const (fun _ => 0)
  have he : {w | ∀ _ : Fin 1, X w t = 0} = E := by
    ext w
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [he] at hP
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
  change jumpClockMeasure.real Eᶜ ≤ _
  rw [measureReal_compl₀ hNm, probReal_univ, hP]
  exact wfUnboundedTransition_degree_extinction_bound b a hb ha x t.property

theorem ae_wfDualTrajectory_zero_absorbing :
    ∀ᵐ w ∂jumpClockMeasure, ∀ s t : ℝ≥0, s ≤ t → X w s = 0 → X w t = 0 := by
  filter_upwards [ae_wfDualClock_inputs, ae_wfDualTrajectory_rawObservation b a hb ha.le x]
    with w hw h s t hst hs
  obtain ⟨j, hj, _, hej⟩ := hs ▸ h s
  have hTop : wfDualArrival b a x w (j + 1) = ⊤ := by
    change wfDualArrival b a x w j +
      exponentialHold (wfDualJumpRate b a (wfDualSkeleton b a x w.1 j)) (w.2 j) = ⊤
    rw [hej]
    simp [wfDualJumpRate, wfDualDeathRate, wfMomentRate, exponentialHold]
  have hObs : wfDualRawObservation b a x w t 0 :=
    ⟨j, hj.trans (WithTop.coe_le_coe.mpr hst), hTop.symm ▸ WithTop.coe_lt_top _, hej⟩
  exact wfDualRawObservation_unique b a hb ha.le x w hw.2 (h t) hObs

theorem wfDualTrajectory_real_notHitZero_le (t : ℝ≥0) :
    jumpClockMeasure.real {w | ∀ s : ℝ≥0, s ≤ t → X w s ≠ 0} ≤
      2 * Real.exp (-c * t) := by
  have he : {w | ∀ s : ℝ≥0, s ≤ t → X w s ≠ 0} =ᵐ[jumpClockMeasure] {w | X w t ≠ 0} := by
    filter_upwards [ae_wfDualTrajectory_zero_absorbing b a hb ha x] with w hw
    apply propext
    exact ⟨fun h => h t le_rfl, fun h s hs hZero => h (hw s t hs hZero)⟩
  rw [Measure.real, measure_congr he]
  exact wfDualTrajectory_real_degreeLive_le b a hb ha x t

theorem ae_wfDualTrajectory_eventually_zero :
    ∀ᵐ w ∂jumpClockMeasure, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → X w t = 0 := by
  let E (n : ℕ) : Set DualClockStream := {w | X w n ≠ 0}
  have hC : -c < 0 := neg_neg_of_pos (wfDegreeExtinctionRate_pos b a hb ha)
  have hS : Summable (fun n : ℕ => 2 * Real.exp (-c * n)) :=
    (Real.summable_exp_nat_mul_of_ge hC (fun _ => le_rfl)).mul_left 2
  have hTop : (∑' n, jumpClockMeasure (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal (measure_ne_top jumpClockMeasure (E n))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [E, NNReal.coe_natCast] using wfDualTrajectory_real_degreeLive_le b a hb ha x n
  filter_upwards [ae_eventually_notMem hTop, ae_wfDualTrajectory_zero_absorbing b a hb ha x]
    with w hw hAbs
  obtain ⟨N, hN⟩ := hw.exists
  have hZero : X w N = 0 := of_not_not hN
  exact ⟨N, fun t ht => hAbs N t ht hZero⟩

end Rhone.Diffusion
