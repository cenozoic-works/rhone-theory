/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshGraphicalStep
public import Rhone.Coalescent.Xi.SharedClock.MeshGoodSupport

/-! # From good typed words to full chronological mesh observations -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def meshPrevious {S : Type*} [Zero S] {k : ℕ} (t : Fin k → S) (j : Fin k) : S :=
  (Fin.cons 0 t : Fin (k + 1) → S) j.castSucc

@[simp] private theorem meshPrevious_zero {S : Type*} [Zero S] {k : ℕ}
    (t : Fin (k + 1) → S) : meshPrevious t 0 = 0 := rfl

@[simp] private theorem meshPrevious_succ {S : Type*} [Zero S] {k : ℕ}
    (t : Fin (k + 1) → S) (j : Fin k) : meshPrevious t j.succ = t j.castSucc := by
  rw [meshPrevious, ← Fin.succ_castSucc, Fin.cons_succ]

private theorem meshPrevious_le {S : Type*} [Zero S] [Preorder S] {k : ℕ}
    (t : Fin k → S) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) (j : Fin k) :
    meshPrevious t j ≤ t j := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact h0 0
    · rw [meshPrevious_succ]
      exact ht (Fin.castSucc_le_succ j)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem meshPrevious_time_count {k : ℕ} (t : Fin k → ℝ≥0) (f : ℝ≥0 → ℕ)
    (h₀ : f 0 = 0) (j : Fin k) :
    f (meshPrevious t j) = meshPrevious (fun i => f (t i)) j := by
  cases k with
  | zero => exact j.elim0
  | succ k => exact Fin.cases (by simp [h₀]) (fun j => by simp) j

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem sum_poissonCountDelta_before {k : ℕ} (c : Fin k → ℕ) (hc : Monotone c)
    (j : Fin k) :
    (∑ a ∈ range j.val, if h : a < k then poissonCountDelta c ⟨a, h⟩ else 0) =
      meshPrevious c j := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, sum_range_succ, ih, dite_eq_left (Nat.lt_succ_of_lt i.isLt)]
      change meshPrevious c i.castSucc + (c i.castSucc - meshPrevious c i.castSucc) =
        meshPrevious c i.succ
      rw [meshPrevious_succ]
      have hb : meshPrevious c i.castSucc ≤ c i.castSucc :=
        meshPrevious_le c hc (fun _ => Nat.zero_le _) i.castSucc
      omega

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiMeshColourExtend {k : ℕ} (z : Fin k → ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  if h : j < k then z ⟨j, h⟩ else fun _ => 0

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiMeshReadPrefix {k : ℕ} (n : ℕ) (z : Fin k → ℕ → ℕ) (j : Fin k) : XiPrefixState n :=
  xiGenerationPrefix n (xiMeshColourExtend z) (j.val + 1)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiMeshReadPrefix_recur {k : ℕ} (n : ℕ) (z : Fin k → ℕ → ℕ)
    (j : Fin k) :
    xiMeshReadPrefix n z j =
      xiLeastCoagulate
        ((Fin.cons ⊥ (xiMeshReadPrefix n z) : Fin (k + 1) → XiPrefixState n) j.castSucc)
        (z j) := by
  unfold xiMeshReadPrefix
  rw [xiGenerationPrefix, xiMeshColourExtend, dite_eq_left j.isLt]
  cases k with
  | zero => exact j.elim0
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rw [← Fin.succ_castSucc, Fin.cons_succ]
      rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiSharedClockMeshArray (u : XiSharedClockInput) (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0)
    (j : Fin k) (i : xiSharedClockPrefix n) : ℕ :=
  poissonCountDelta (fun a => poissonClockRightContinuous (u.1 i) (t a)) j

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiMeshWordSources {n k : ℕ} (w : Fin k → Option (xiSharedClockPrefix n)) :
    Fin k → XiCellMark :=
  fun j => (w j).map Subtype.val

private theorem xiMeshPaintRowsBefore_eq_clock
    (u : XiSharedClockInput) (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t)
    (w : Fin k → Option (xiSharedClockPrefix n))
    (hw : xiSharedClockMeshArray u n t = poissonGoodWordCounts w)
    (h0 : poissonClockRightContinuous (u.1 none) 0 = 0) (j : Fin k) :
    xiPaintRowsBefore (xiMeshWordSources w) j =
      poissonClockRightContinuous (u.1 none) (meshPrevious t j) := by
  let i : xiSharedClockPrefix n := ⟨none, mem_insert_self _ _⟩
  let c (a : Fin k) := poissonClockRightContinuous (u.1 none) (t a)
  rw [meshPrevious_time_count t _ h0, ← sum_poissonCountDelta_before c
    ((poissonClockRightContinuous_mono _).comp ht)]
  unfold xiPaintRowsBefore
  apply sum_congr rfl
  intro a ha
  by_cases h : a < k
  · simp only [dite_eq_left h]
    have he := congrFun (congrFun hw ⟨a, h⟩) i
    change poissonCountDelta c ⟨a, h⟩ = _ at he
    have heq : xiMeshWordSources w ⟨a, h⟩ = some none ↔ w ⟨a, h⟩ = some i := by
      cases htag : w ⟨a, h⟩ with
      | none => simp [xiMeshWordSources, htag]
      | some v => simp [xiMeshWordSources, htag, i, Subtype.ext_iff]
    rw [he, poissonGoodWordCounts]
    split_ifs <;> tauto
  · simp [h]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPrefix_mesh_word
    (u : XiSharedClockInput) (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t)
    (w : Fin k → Option (xiSharedClockPrefix n))
    (hw : xiSharedClockMeshArray u n t = poissonGoodWordCounts w)
    (h0 : ∀ i ∈ xiSharedClockPrefix n, poissonClockRightContinuous (u.1 i) 0 = 0)
    (j : Fin k) :
    xiSharedGraphicalPrefix u n (t j) =
      xiMeshReadPrefix n (xiMeshColourWord (xiMeshWordSources w)
        (fun a => u.2 (xiPaintRowsBefore (xiMeshWordSources w) a))) j := by
  let z := xiMeshColourWord (xiMeshWordSources w)
    (fun a => u.2 (xiPaintRowsBefore (xiMeshWordSources w) a))
  change xiSharedGraphicalPrefix u n (t j) = xiMeshReadPrefix n z j
  have hdelta (j : Fin k) (i : xiSharedClockPrefix n) :
      xiSharedCellIncrement u (meshPrevious t j) (t j) i =
        if w j = some i then 1 else 0 := by
    have he := congrFun (congrFun hw j) i
    change poissonClockRightContinuous (u.1 i) (t j) -
      meshPrevious (fun a => poissonClockRightContinuous (u.1 i) (t a)) j = _ at he
    rw [← meshPrevious_time_count t _ (h0 i i.property)] at he
    simpa only [poissonGoodWordCounts, xiSharedCellIncrement] using he
  have hstep (j : Fin k) :
      xiSharedGraphicalPrefix u n (t j) =
        xiLeastCoagulate (xiSharedGraphicalPrefix u n (meshPrevious t j)) (z j) := by
    have hle := meshPrevious_le t ht (fun i => (t i).property) j
    cases hj : w j with
    | none =>
      have hz : ∀ i ∈ xiSharedClockPrefix n,
          xiSharedCellIncrement u (meshPrevious t j) (t j) i = 0 := by
        intro i hi
        simpa [hj] using hdelta j ⟨i, hi⟩
      rw [xiSharedGraphicalPrefix_eq_of_zero_increment u n hle hz]
      simpa [z, xiMeshColourWord, xiMeshWordSources, hj] using
        (xiLeastCoagulate_zero (xiSharedGraphicalPrefix u n (meshPrevious t j))).symm
    | some i =>
      have hs : ∀ a ∈ xiSharedClockPrefix n,
          xiSharedCellIncrement u (meshPrevious t j) (t j) a = if a = i.val then 1 else 0 := by
        intro a ha
        simpa [hj, Subtype.ext_iff, eq_comm] using hdelta j ⟨a, ha⟩
      rw [xiSharedGraphicalPrefix_eq_of_one_increment u n hle i.property hs]
      congr 1
      cases htag : i.val with
      | none =>
        have hp := xiMeshPaintRowsBefore_eq_clock u n t ht w hw
          (h0 none (mem_insert_self _ _)) j
        simp [xiSharedEventColour, htag, z, xiMeshColourWord, xiMeshWordSources, hj, hp]
      | some p =>
        obtain ⟨a, b⟩ := p
        simp [xiSharedEventColour, htag, z, xiMeshColourWord, xiMeshWordSources, hj]
  have hzero : xiSharedGraphicalPrefix u n 0 = ⊥ := by
    have hz : (xiSharedEventFinset u n 0).card = 0 := by
      rw [xiSharedEventFinset_card]
      exact sum_eq_zero h0
    rw [xiSharedGraphicalPrefix, xiSharedOrderedEvents, card_eq_zero.mp hz, sort_empty]
    rfl
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.induction with
    | zero =>
      rw [hstep 0, meshPrevious_zero, hzero, xiMeshReadPrefix_recur n z 0]
      rfl
    | succ j hj =>
      rw [hstep j.succ, meshPrevious_succ, hj, xiMeshReadPrefix_recur n z j.succ,
        ← Fin.succ_castSucc, Fin.cons_succ]

end Rhone.Coalescent.ExchangeablePartition
