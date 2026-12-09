/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.NeutralDegreeExtinction
public import Rhone.Diffusion.WrightFisher.Duality.KilledDualProcessLaw

/-! # Sharp absorption bounds for the actual neutral degree trajectory -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Rhone.MarkovChain
open scoped NNReal ENNReal

theorem wfKilledNext_neutral_noAway (a : ℝ) (n : ℕ) {u : ℝ} (hu : u < 1) :
    wfKilledNext 0 a 0 (some n) u =
      some (if wfDualDeathRate a n = 0 then n else n - 1) := by
  have hr : wfKilledJumpRate 0 a 0 n = wfDualDeathRate a n := by
    simp [wfKilledJumpRate, wfDualJumpRate]
  unfold wfKilledNext
  dsimp only
  rw [hr]
  by_cases hz : wfDualDeathRate a n = 0
  · simp only [hz, ite_true]
  · simp only [hz, ite_false, div_self hz, hu, ite_true]

theorem wfKilledSkeleton_neutral_noAway (a : ℝ) (x : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j, u j < 1) (j : ℕ) :
    ∃ k ≤ x, wfKilledSkeleton 0 a 0 (some x) u j = some k := by
  induction j with
  | zero => exact ⟨x, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk, he⟩ := ih
    rw [wfKilledSkeleton, he, wfKilledNext_neutral_noAway a k (hu j)]
    split
    · exact ⟨k, hk, rfl⟩
    · exact ⟨k - 1, (Nat.sub_le _ _).trans hk, rfl⟩

theorem ae_wfKilledTrajectory_neutral_noAway (a : ℝ) (ha : 0 ≤ a) (x : ℕ) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : ℝ≥0,
      ∃ k ≤ x, wfKilledTrajectory 0 a 0 le_rfl ha le_rfl x w t = some k := by
  filter_upwards [ae_wfDualClock_inputs,
    ae_wfKilledTrajectory_rawObservation 0 a 0 le_rfl ha le_rfl x] with w hw h t
  obtain ⟨j, _, _, he⟩ := h t
  obtain ⟨k, hk, hK⟩ := wfKilledSkeleton_neutral_noAway a x w.1 (fun j => (hw.1 j).2) j
  exact ⟨k, hk, he.symm.trans hK⟩

theorem ae_wfKilledTrajectory_neutral_noMutation_nonzero (x : ℕ) (hx : 0 < x) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : ℝ≥0,
      ∃ k : ℕ, 0 < k ∧ wfKilledTrajectory 0 0 0 le_rfl le_rfl le_rfl x w t = some k := by
  filter_upwards [ae_wfDualClock_inputs,
    ae_wfKilledTrajectory_rawObservation 0 0 0 le_rfl le_rfl le_rfl x] with w hw h t
  obtain ⟨j, _, _, he⟩ := h t
  have hS (m : ℕ) : ∃ k : ℕ, 0 < k ∧ wfKilledSkeleton 0 0 0 (some x) w.1 m = some k := by
    induction m with
    | zero => exact ⟨x, hx, rfl⟩
    | succ m ih =>
      obtain ⟨k, hk, he⟩ := ih
      rw [wfKilledSkeleton, he, wfKilledNext_neutral_noAway 0 k (hw.1 m).2]
      by_cases hz : k = 1
      · subst k
        have h0 : wfDualDeathRate 0 1 = 0 := by norm_num [wfDualDeathRate, wfMomentRate]
        simp only [h0, ite_true]
        exact ⟨1, Nat.one_pos, rfl⟩
      · split
        · exact ⟨k, hk, rfl⟩
        · exact ⟨k - 1, by omega, rfl⟩
  obtain ⟨k, hk, hK⟩ := hS j
  exact ⟨k, hk, he.symm.trans hK⟩

variable (a : ℝ) (ha : 0 < a) (x : ℕ)

local notation "X" => wfKilledTrajectory 0 a 0 le_rfl ha.le le_rfl x
local notation "V" => wfNeutralDegreeExtinctionPayoff a

theorem wfNeutralDegreeTrajectory_real_live_bounds (t : ℝ≥0) :
    Real.exp ((-a / 2) * t) * V x ≤ jumpClockMeasure.real {w | X w t ≠ some 0} ∧
      jumpClockMeasure.real {w | X w t ≠ some 0} ≤ (1 + a) * (Real.exp ((-a / 2) * t) * V x) := by
  let E : Set DualClockStream := {w | X w t = some 0}
  have hNm : NullMeasurableSet E jumpClockMeasure :=
    AEMeasurable.nullMeasurableSet_preimage
      (aemeasurable_wfKilledTrajectory_apply 0 a 0 le_rfl ha.le le_rfl x t)
      (measurableSet_singleton (some 0))
  have hP := wfKilledTrajectory_real_cylinder 0 a 0 le_rfl ha.le le_rfl x (r := 0)
    (fun _ => t) monotone_const (fun _ => some 0)
  have he : {w | ∀ _ : Fin 1, X w t = some 0} = E := by
    ext w
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [he] at hP
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
  change jumpClockMeasure.real E =
    wfUnboundedTransition 0 a le_rfl ha.le t x 0 at hP
  change _ ≤ jumpClockMeasure.real Eᶜ ∧ jumpClockMeasure.real Eᶜ ≤ _
  rw [measureReal_compl₀ hNm, probReal_univ, hP]
  exact wfUnboundedTransition_neutral_extinction_bounds a ha x t.property

omit x in
theorem wfNeutralDegreeTrajectory_from_one_real_live (t : ℝ≥0) :
    jumpClockMeasure.real
        {w | wfKilledTrajectory 0 a 0 le_rfl ha.le le_rfl 1 w t ≠ some 0} =
      Real.exp ((-a / 2) * t) := by
  let X₁ := wfKilledTrajectory 0 a 0 le_rfl ha.le le_rfl 1
  let E : Set DualClockStream := {w | X₁ w t ≠ some 0}
  let v (j : Option ℕ) := j.elim 0 V
  have hV (j : ℕ) : 0 ≤ V j ∧ V j ≤ 1 := by
    refine ⟨wfNeutralDegreeExtinctionPayoff_nonneg a ha j,
      (wfNeutralDegreeExtinctionPayoff_le_live a ha j).trans ?_⟩
    unfold wfDegreeLive
    split <;> norm_num
  have hv (j : Option ℕ) : |v j| ≤ 1 := by
    cases j with
    | none => norm_num [v]
    | some j => exact (abs_of_nonneg (hV j).1).le.trans (hV j).2
  have hI := integral_wfKilledTrajectory_payoff 0 a 0 le_rfl ha.le le_rfl 1 v zero_le_one hv t
  simp only [v, Option.elim_none, mul_zero, zero_add, Option.elim_some] at hI
  have hEq : (fun w => v (X₁ w t)) =ᵐ[jumpClockMeasure] E.indicator (fun _ => V 1) := by
    filter_upwards [ae_wfKilledTrajectory_neutral_noAway a ha.le 1] with w hw
    obtain ⟨k, hk, he⟩ := hw t
    change X₁ w t = some k at he
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp [E, v, he]
    · simp [E, v, he]
  have hNm : NullMeasurableSet E jumpClockMeasure := by
    have hM := aemeasurable_wfKilledTrajectory_apply 0 a 0 le_rfl ha.le le_rfl 1 t
    exact (hM.nullMeasurableSet_preimage (measurableSet_singleton (some 0))).compl
  have hVpos : 0 < V 1 := by
    unfold wfNeutralDegreeExtinctionPayoff
    positivity
  change (∫ w, v (X₁ w t) ∂jumpClockMeasure) =
    wfUnboundedExpectation 0 a 0 le_rfl ha.le le_rfl V 1 t at hI
  have hI' := hI.trans (wfUnboundedExpectation_neutral_extinction_eigen a ha 1 t.property)
  rw [integral_congr_ae hEq, integral_indicator₀ hNm, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul] at hI'
  exact mul_right_cancel₀ hVpos.ne' hI'

theorem ae_wfNeutralDegreeTrajectory_zero_absorbing :
    ∀ᵐ w ∂jumpClockMeasure, ∀ s t : ℝ≥0, s ≤ t → X w s = some 0 → X w t = some 0 := by
  filter_upwards [ae_wfDualClock_inputs,
    ae_wfKilledTrajectory_rawObservation 0 a 0 le_rfl ha.le le_rfl x]
    with w hw h s t hst hs
  obtain ⟨j, hj, _, hej⟩ := hs ▸ h s
  have hTop : wfKilledArrival 0 a 0 x w (j + 1) = ⊤ := by
    change wfKilledArrival 0 a 0 x w j +
      exponentialHold (wfKilledStateRate 0 a 0 (wfKilledSkeleton 0 a 0 (some x) w.1 j))
        (w.2 j) = ⊤
    rw [hej]
    simp [wfKilledStateRate, wfKilledJumpRate, wfDualJumpRate, wfDualDeathRate, wfMomentRate,
      exponentialHold]
  have hObs : wfKilledRawObservation 0 a 0 x w t (some 0) :=
    ⟨j, hj.trans (WithTop.coe_le_coe.mpr hst), hTop.symm ▸ WithTop.coe_lt_top _, hej⟩
  exact wfKilledRawObservation_unique 0 a 0 le_rfl ha.le le_rfl x w hw.2 (h t) hObs

theorem wfNeutralDegreeTrajectory_real_notHitZero_bounds (t : ℝ≥0) :
    Real.exp ((-a / 2) * t) * V x ≤
        jumpClockMeasure.real {w | ∀ s : ℝ≥0, s ≤ t → X w s ≠ some 0} ∧
      jumpClockMeasure.real {w | ∀ s : ℝ≥0, s ≤ t → X w s ≠ some 0} ≤
        (1 + a) * (Real.exp ((-a / 2) * t) * V x) := by
  have he : {w | ∀ s : ℝ≥0, s ≤ t → X w s ≠ some 0} =ᵐ[jumpClockMeasure]
      {w | X w t ≠ some 0} := by
    filter_upwards [ae_wfNeutralDegreeTrajectory_zero_absorbing a ha x] with w hw
    apply propext
    exact ⟨fun h => h t le_rfl, fun h s hs hZero => h (hw s t hs hZero)⟩
  have hm : jumpClockMeasure.real {w | ∀ s : ℝ≥0, s ≤ t → X w s ≠ some 0} =
      jumpClockMeasure.real {w | X w t ≠ some 0} := congrArg ENNReal.toReal (measure_congr he)
  rw [hm]
  exact wfNeutralDegreeTrajectory_real_live_bounds a ha x t

theorem ae_wfNeutralDegreeTrajectory_eventually_zero :
    ∀ᵐ w ∂jumpClockMeasure, ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → X w t = some 0 := by
  let E (n : ℕ) : Set DualClockStream := {w | X w n ≠ some 0}
  let C := (1 + a) * V x
  have hc : -a / 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by norm_num)
  have hS : Summable (fun n : ℕ => C * Real.exp ((-a / 2) * n)) :=
    (Real.summable_exp_nat_mul_of_ge hc (fun _ => le_rfl)).mul_left C
  have hTop : (∑' n, jumpClockMeasure (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal (measure_ne_top jumpClockMeasure (E n))]
    apply ENNReal.ofReal_le_ofReal
    have h := (wfNeutralDegreeTrajectory_real_live_bounds a ha x n).2
    calc
      _ ≤ (1 + a) * (Real.exp ((-a / 2) * n) * V x) := by
        simpa only [E, NNReal.coe_natCast] using h
      _ = _ := by dsimp only [C]; ring
  filter_upwards [ae_eventually_notMem hTop, ae_wfNeutralDegreeTrajectory_zero_absorbing a ha x]
    with w hw hAbs
  obtain ⟨N, hN⟩ := hw.exists
  exact ⟨N, fun t ht => hAbs N t ht (of_not_not hN)⟩

end Rhone.Diffusion
