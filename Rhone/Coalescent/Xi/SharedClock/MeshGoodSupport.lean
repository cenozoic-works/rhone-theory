/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshGoodWord

/-! # The rejected word is precisely a multiple-event cell -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem exists_poissonGoodWordCounts_iff {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (c : Fin k → I → ℕ) :
    (∃ w, poissonGoodWordCounts w = c) ↔ ∀ j, ∑ i, c j i ≤ 1 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ j
    cases hw : w j with
    | none => simp [poissonGoodWordCounts, hw]
    | some a => simp [poissonGoodWordCounts, hw]
  · intro hc
    have h (j : Fin k) : ∃ o : Option I, (fun i => if o = some i then 1 else 0) = c j := by
      by_cases hz : ∃ i, c j i ≠ 0
      · obtain ⟨i, hi⟩ := hz
        have hs : c j i + ∑ a ∈ univ.erase i, c j a ≤ 1 := by
          rw [add_sum_erase univ _ (mem_univ i)]
          exact hc j
        have h₁ : c j i = 1 := by omega
        have hsum : ∑ a ∈ univ.erase i, c j a = 0 := by omega
        refine ⟨some i, funext fun a => ?_⟩
        by_cases ha : a = i
        · subst a
          simp [h₁]
        · have hs' : c j a ≤ ∑ a ∈ univ.erase i, c j a :=
            single_le_sum (fun a _ => Nat.zero_le (c j a)) (mem_erase.mpr ⟨ha, mem_univ a⟩)
          have he : c j a = 0 := by omega
          simp [Ne.symm ha, he]
      · refine ⟨none, funext fun a => ?_⟩
        have h₀ : c j a = 0 := by by_contra h'; exact hz ⟨a, h'⟩
        simp [h₀]
    choose w hw using h
    exact ⟨w, funext hw⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonIndependentGoodWord_eq_none_iff {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (c : Fin k → I → ℕ) :
    poissonIndependentGoodWord c = none ↔ ∃ j, 2 ≤ ∑ i, c j i := by
  classical
  have h : poissonIndependentGoodWord c = none ↔ ¬∃ w, poissonGoodWordCounts w = c := by
    unfold poissonIndependentGoodWord
    split_ifs <;> simp_all
  rw [h, exists_poissonGoodWordCounts_iff]
  push Not
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by omega⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem exists_poissonMergedGoodWord_iff {I : Type*} {k : ℕ}
    (d : Fin k → ℕ) (z : ℕ → I) :
    (∃ w, (d, z) ∈ ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w)) ↔
      ∀ j, d j ≤ 1 := by
  classical
  constructor
  · rintro ⟨w, h⟩ j
    have hc : d = poissonGoodWordTickCounts w := h.1
    rw [hc, poissonGoodWordTickCounts]
    split_ifs <;> omega
  · intro hd
    let e (j : Fin k) := ∑ a ∈ range j.val, if h : a < k then d ⟨a, h⟩ else 0
    let w (j : Fin k) := if d j = 0 then none else some (z (e j))
    have hc : poissonGoodWordTickCounts w = d := by
      funext j
      unfold poissonGoodWordTickCounts w
      by_cases hj : d j = 0
      · simp [hj]
      · have h₁ : d j = 1 := by have hj' := hd j; omega
        simp [h₁]
    refine ⟨w, hc.symm, ?_⟩
    funext j
    have hj : d j ≠ 0 := by
      intro h
      simpa [w, h] using j.property
    have he : poissonGoodWordTickIndex w j = e j := by
      simp [poissonGoodWordTickIndex, e, hc]
    change z (poissonGoodWordTickIndex w j) = (w j).get _
    rw [he]
    unfold w
    simp [hj]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonMergedGoodWord_eq_none_iff {I : Type*} {k : ℕ}
    (d : Fin k → ℕ) (z : ℕ → I) :
    poissonMergedGoodWord (d, z) = none ↔ ∃ j, 2 ≤ d j := by
  classical
  have h : poissonMergedGoodWord (d, z) = none ↔
      ¬∃ w, (d, z) ∈ ({poissonGoodWordTickCounts w} ×ˢ poissonGoodWordTagEvent w) := by
    unfold poissonMergedGoodWord
    split_ifs <;> simp_all
  rw [h, exists_poissonMergedGoodWord_iff]
  push Not
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by omega⟩

end Rhone.Coalescent.ExchangeablePartition
