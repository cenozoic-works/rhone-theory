/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.GraphicalClocks

/-! # Local right constancy for every finite sample of the shared graphical path -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Set
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_const_right (u : XiSharedClockInput) (n : ℕ) (t : ℝ≥0) :
    ∃ b > t, ∀ s ∈ Ico t b, xiSharedGraphicalPrefix u n s = xiSharedGraphicalPrefix u n t := by
  classical
  choose a ha hs using
    fun i : XiSharedClockIndex => poissonClockRightContinuous_const_right (u.1 i) t
  let F := xiSharedClockPrefix n
  have hne : F.Nonempty := ⟨none, mem_insert_self ..⟩
  let b := F.inf' hne a
  have hb : t < b := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne a
    rw [show b = a i from hi]
    exact ha i
  refine ⟨b, hb, fun s hst => ?_⟩
  have hcount (i : XiSharedClockIndex) (hi : i ∈ F) :
      poissonClockRightContinuous (u.1 i) s = poissonClockRightContinuous (u.1 i) t :=
    hs i s ⟨hst.1, hst.2.trans_le (Finset.inf'_le a hi)⟩
  have he : xiSharedEventFinset u n s = xiSharedEventFinset u n t := by
    unfold xiSharedEventFinset
    ext e
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, hcount i hi ▸ he⟩,
      fun ⟨i, hi, he⟩ => ⟨i, hi, (hcount i hi).symm ▸ he⟩⟩
  unfold xiSharedGraphicalPrefix xiSharedOrderedEvents
  rw [he]

end Rhone.Coalescent.ExchangeablePartition
