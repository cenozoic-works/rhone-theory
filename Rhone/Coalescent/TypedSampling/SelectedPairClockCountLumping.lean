/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.SelectedPairClockSystem
public import Rhone.Coalescent.TwoLocusIntervalGenerator

/-! # Folding two-pair carrier counts to the killed pair-clock generator -/

@[expose] public section

namespace Rhone.Coalescent.IntervalCounts

open SelectedPairClockState

def selectedPairClockStateOfCounts (c : Counts) : SelectedPairClockState :=
  if c.1 + c.2.2 = 2 then
    if c.2.1 + c.2.2 = 2 then
      if c.2.2 = 0 then disjoint else if c.2.2 = 1 then oneShared else twoShared
    else leftOnly
  else if c.2.1 + c.2.2 = 2 then rightOnly else done

theorem selectedPairClockStateOfCounts_countGen (ρ : ℝ) (f : SelectedPairClockState → ℝ)
    {i j k : ℕ} (hA : i + k ≤ 2) (hB : j + k ≤ 2) :
    countGen ρ (fun c => f (selectedPairClockStateOfCounts c)) (i,j,k) =
      selectedPairClockGenerator ρ f (selectedPairClockStateOfCounts (i,j,k)) := by
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  have hk : k ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    try omega
  all_goals norm_num [countGen, recCounts, selectedPairClockStateOfCounts,
    selectedPairClockGenerator] <;> ring

theorem selectedPairClockStateOfCounts_cost (a b : ℝ) {i j k : ℕ}
    (hA : i + k ≤ 2) (hB : j + k ≤ 2) :
    (if 2 ≤ i + k then a else 0) + (if 2 ≤ j + k then b else 0) =
      selectedPairClockCost a b (selectedPairClockStateOfCounts (i,j,k)) := by
  rcases eq_or_lt_of_le hA with ha | ha <;> rcases eq_or_lt_of_le hB with hb | hb
  · simp only [selectedPairClockStateOfCounts, ha, hb, le_refl, ite_true]
    split_ifs <;> rfl
  · simp [selectedPairClockStateOfCounts, ha, hb.ne, not_le.mpr hb, selectedPairClockCost]
  · simp [selectedPairClockStateOfCounts, ha.ne, hb, not_le.mpr ha, selectedPairClockCost]
  · simp [selectedPairClockStateOfCounts, ha.ne, hb.ne, not_le.mpr ha, not_le.mpr hb,
      selectedPairClockCost]

end Rhone.Coalescent.IntervalCounts
