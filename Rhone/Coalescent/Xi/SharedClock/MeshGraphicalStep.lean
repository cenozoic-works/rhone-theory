/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.ClockIncrements

/-! # Pathwise updates on cells with at most one shared event -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedCellIncrement (u : XiSharedClockInput) (s t : ℝ≥0)
    (i : XiSharedClockIndex) : ℕ :=
  poissonClockRightContinuous (u.1 i) t - poissonClockRightContinuous (u.1 i) s

private theorem xiSharedEventFinset_mem_clock (u : XiSharedClockInput) (n : ℕ)
    (t : ℝ≥0) (i : XiSharedClockIndex) (k : ℕ) :
    (i, k) ∈ xiSharedEventFinset u n t ↔
      i ∈ xiSharedClockPrefix n ∧ k < poissonClockRightContinuous (u.1 i) t := by
  simp [xiSharedEventFinset]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_eq_of_zero_increment (u : XiSharedClockInput) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hz : ∀ i ∈ xiSharedClockPrefix n, xiSharedCellIncrement u s t i = 0) :
    xiSharedGraphicalPrefix u n t = xiSharedGraphicalPrefix u n s := by
  have hcard : (xiSharedEventFinset u n t \ xiSharedEventFinset u n s).card = 0 := by
    rw [xiSharedEventFinset_card_sdiff u n hst]
    exact sum_eq_zero hz
  rw [xiSharedGraphicalPrefix_advance_time u n hst, card_eq_zero.mp hcard, sort_empty]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_eq_of_one_increment (u : XiSharedClockInput) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) {a : XiSharedClockIndex} (ha : a ∈ xiSharedClockPrefix n)
    (h : ∀ i ∈ xiSharedClockPrefix n, xiSharedCellIncrement u s t i = if i = a then 1 else 0) :
    xiSharedGraphicalPrefix u n t =
      xiLeastCoagulate (xiSharedGraphicalPrefix u n s)
        (xiSharedEventColour u.2 (a, poissonClockRightContinuous (u.1 a) s)) := by
  let b := poissonClockRightContinuous (u.1 a) s
  let L := xiSharedEventFinset u n t \ xiSharedEventFinset u n s
  have hcard : L.card = 1 := by
    rw [show L.card = _ from xiSharedEventFinset_card_sdiff u n hst]
    change ∑ i ∈ xiSharedClockPrefix n, xiSharedCellIncrement u s t i = 1
    rw [sum_congr rfl h, sum_ite_eq', ite_eq_left ha]
  have hb : (a, b) ∈ L := by
    have hn : poissonClockRightContinuous (u.1 a) t - b = 1 := by
      simpa only [xiSharedCellIncrement, b, ite_true] using h a ha
    exact mem_sdiff.mpr
      ⟨(xiSharedEventFinset_mem_clock _ _ _ _ _).mpr ⟨ha, by omega⟩,
        fun H => Nat.lt_irrefl b ((xiSharedEventFinset_mem_clock _ _ _ _ _).mp H).2⟩
  have hL : L = {(a, b)} := by
    obtain ⟨e, he⟩ := card_eq_one.mp hcard
    have heq : (a, b) = e := mem_singleton.mp (he ▸ hb)
    rw [heq]
    exact he
  rw [xiSharedGraphicalPrefix_advance_time u n hst]
  change xiSharedApplyEventList _ (L.sort _) _ = _
  rw [hL, sort_singleton]
  rfl

end Rhone.Coalescent.ExchangeablePartition
