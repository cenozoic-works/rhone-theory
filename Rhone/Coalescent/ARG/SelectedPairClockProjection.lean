/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedPairOverlap
public import Rhone.Coalescent.TypedSampling.SelectedPairClockCountLumping

/-! # The selected pair-clock state read from actual carrier labels -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset IntervalCounts SelectedPairClockState

def selectedPairOverlap (a b : Fin 2 → ℕ) : ℕ :=
  (selectedCarrierIds a ∩ selectedCarrierIds b).card

theorem selectedCarrierIds_card_le (a : Fin 2 → ℕ) : (selectedCarrierIds a).card ≤ 2 :=
  Finset.card_image_le.trans_eq (by simp)

theorem selectedCarrierIds_card_eq_two_iff (a : Fin 2 → ℕ) :
    (selectedCarrierIds a).card = 2 ↔ Function.Injective a := by
  simpa [selectedCarrierIds] using
    (Finset.card_image_iff (f := a) (s := (univ : Finset (Fin 2))))

def selectedPairClockState (a b : Fin 2 → ℕ) : SelectedPairClockState :=
  if (selectedCarrierIds a).card = 2 then
    if (selectedCarrierIds b).card = 2 then
      if selectedPairOverlap a b = 0 then disjoint
      else if selectedPairOverlap a b = 1 then oneShared else twoShared
    else leftOnly
  else if (selectedCarrierIds b).card = 2 then rightOnly else done

theorem selectedPairClockState_eq_count_projection (a b : Fin 2 → ℕ) :
    selectedPairClockState a b = selectedPairClockStateOfCounts
      ((selectedCarrierIds a).card - selectedPairOverlap a b,
        (selectedCarrierIds b).card - selectedPairOverlap a b, selectedPairOverlap a b) := by
  have hA : selectedPairOverlap a b ≤ (selectedCarrierIds a).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hB : selectedPairOverlap a b ≤ (selectedCarrierIds b).card :=
    Finset.card_le_card Finset.inter_subset_right
  simp [selectedPairClockState, selectedPairClockStateOfCounts,
    Nat.sub_add_cancel hA, Nat.sub_add_cancel hB]

theorem selectedPairOverlap_eq_two_iff {a b : Fin 2 → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    selectedPairOverlap a b = 2 ↔ selectedCarrierIds a = selectedCarrierIds b := by
  rw [← selectedCarrierIds_card_eq_two_iff] at ha hb
  constructor
  · intro h
    have hA : selectedCarrierIds a ∩ selectedCarrierIds b = selectedCarrierIds a :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [ha]; exact h.ge)
    have hB : selectedCarrierIds a ∩ selectedCarrierIds b = selectedCarrierIds b :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hb]; exact h.ge)
    exact hA.symm.trans hB
  · intro h
    simp [selectedPairOverlap, h, hb]

theorem selectedPairClockState_split (s : State) (x y : GenomicProbe) (hxy : x < y)
    (hv : Valid s) (u : Fin s.2.2.1) (c : ℝ)
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried s (y.val : ℝ) (b i)) :
    let a' := fun i => ancestorStep s (.inr (.inr (u.val, c))) x (a i)
    let b' := fun i => ancestorStep s (.inr (.inr (u.val, c))) y (b i)
    let hit := (s.2.2.2 u).1 ∈ selectedCarrierIds a ∩ selectedCarrierIds b ∧
      (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
    selectedPairClockState a' b' =
      if hit ∧ Function.Injective a ∧ Function.Injective b then
        if selectedPairOverlap a b = 2 then oneShared else disjoint
      else selectedPairClockState a b := by
  classical
  dsimp only
  let a' := fun i => ancestorStep s (.inr (.inr (u.val, c))) x (a i)
  let b' := fun i => ancestorStep s (.inr (.inr (u.val, c))) y (b i)
  let hit := (s.2.2.2 u).1 ∈ selectedCarrierIds a ∩ selectedCarrierIds b ∧
    (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
  have hA : Function.Injective a' ↔ Function.Injective a := by
    constructor
    · intro h i j he
      apply h
      exact congrArg (ancestorStep s (.inr (.inr (u.val, c))) x) he
    · intro hi i j he
      by_contra hne
      exact ancestorStep_split_ne s x hv u c (ha i) (ha j) (hi.ne hne) he
  have hB : Function.Injective b' ↔ Function.Injective b := by
    constructor
    · intro h i j he
      apply h
      exact congrArg (ancestorStep s (.inr (.inr (u.val, c))) y) he
    · intro hi i j he
      by_contra hne
      exact ancestorStep_split_ne s y hv u c (hb i) (hb j) (hi.ne hne) he
  change selectedPairClockState a' b' = if hit ∧ _ then _ else _
  simp only [selectedPairClockState, selectedCarrierIds_card_eq_two_iff, hA, hB]
  by_cases hai : Function.Injective a <;> by_cases hbi : Function.Injective b
  · have hupdate : selectedPairOverlap a' b' = selectedPairOverlap a b - (if hit then 1 else 0) :=
      selectedCarrierIds_overlap_split s x y hxy hv u c a b ha hb hai hbi
    have hle : selectedPairOverlap a b ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (selectedCarrierIds_card_le a)
    by_cases hhit : hit
    · have hpos : 0 < selectedPairOverlap a b := Finset.card_pos.mpr ⟨_, hhit.1⟩
      simp only [hhit, hai, hbi, and_true, ite_true, hupdate]
      interval_cases selectedPairOverlap a b <;> rfl
    · simp [hhit, hai, hbi, hupdate]
  · simp [hai, hbi]
  · simp [hai, hbi]
  · simp [hai, hbi]

theorem selectedPairClockState_coal (s : State) (x y : GenomicProbe)
    (hv : Valid s) (u v : Fin s.2.2.1) (huv : u.val < v.val)
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried s (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried s (y.val : ℝ) (b i)) :
    let a' := fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i)
    let b' := fun i => ancestorStep s (.inr (.inl (u.val, v.val))) y (b i)
    let A := selectedCarrierIds a
    let B := selectedCarrierIds b
    let d := (s.2.2.2 u).1
    let e := (s.2.2.2 v).1
    let leftDies := d ∈ A ∧ e ∈ A
    let rightDies := d ∈ B ∧ e ∈ B
    let crossJoin := (d ∈ A \ B ∧ e ∈ B \ A) ∨ (e ∈ A \ B ∧ d ∈ B \ A)
    selectedPairClockState a' b' =
      if Function.Injective a ∧ ¬ leftDies then
        if Function.Injective b ∧ ¬ rightDies then
          if crossJoin then
            if selectedPairOverlap a b = 0 then oneShared else twoShared
          else selectedPairClockState a b
        else leftOnly
      else if Function.Injective b ∧ ¬ rightDies then rightOnly else done := by
  classical
  dsimp only
  let a' := fun i => ancestorStep s (.inr (.inl (u.val, v.val))) x (a i)
  let b' := fun i => ancestorStep s (.inr (.inl (u.val, v.val))) y (b i)
  let A := selectedCarrierIds a
  let B := selectedCarrierIds b
  let d := (s.2.2.2 u).1
  let e := (s.2.2.2 v).1
  let leftDies := d ∈ A ∧ e ∈ A
  let rightDies := d ∈ B ∧ e ∈ B
  let crossJoin := (d ∈ A \ B ∧ e ∈ B \ A) ∨ (e ∈ A \ B ∧ d ∈ B \ A)
  have hA : Function.Injective a' ↔ Function.Injective a ∧ ¬ leftDies := by
    constructor
    · intro h
      have hi : Function.Injective a := fun i j he =>
        h (congrArg (ancestorStep s (.inr (.inl (u.val, v.val))) x) he)
      exact ⟨hi, (selectedCarrierIds_coal_injective_iff s x hv u v huv a ha hi).mp h⟩
    · rintro ⟨hi, hn⟩
      exact (selectedCarrierIds_coal_injective_iff s x hv u v huv a ha hi).mpr hn
  have hB : Function.Injective b' ↔ Function.Injective b ∧ ¬ rightDies := by
    constructor
    · intro h
      have hi : Function.Injective b := fun i j he =>
        h (congrArg (ancestorStep s (.inr (.inl (u.val, v.val))) y) he)
      exact ⟨hi, (selectedCarrierIds_coal_injective_iff s y hv u v huv b hb hi).mp h⟩
    · rintro ⟨hi, hn⟩
      exact (selectedCarrierIds_coal_injective_iff s y hv u v huv b hb hi).mpr hn
  change selectedPairClockState a' b' =
    if Function.Injective a ∧ ¬ leftDies then
      if Function.Injective b ∧ ¬ rightDies then
        if crossJoin then
          if selectedPairOverlap a b = 0 then oneShared else twoShared
        else selectedPairClockState a b
      else leftOnly
    else if Function.Injective b ∧ ¬ rightDies then rightOnly else done
  unfold selectedPairClockState
  simp only [selectedCarrierIds_card_eq_two_iff, hA, hB]
  by_cases hl : Function.Injective a ∧ ¬ leftDies <;>
    by_cases hr : Function.Injective b ∧ ¬ rightDies
  · simp only [ite_eq_left hl, ite_eq_left hr, ite_eq_left hl.1, ite_eq_left hr.1]
    have hupdate :
        selectedPairOverlap a' b' = selectedPairOverlap a b + (if crossJoin then 1 else 0) :=
      selectedCarrierIds_overlap_coal_cross_only s x y hv u v huv a b ha hb
        hl.1 hr.1 (hA.mpr hl) (hB.mpr hr)
    by_cases hc : crossJoin
    · have hne : selectedPairOverlap a b ≠ 2 := by
        intro heq
        have hab : A = B := (selectedPairOverlap_eq_two_iff hl.1 hr.1).mp heq
        have hh : (d ∈ A \ B ∧ e ∈ B \ A) ∨ (e ∈ A \ B ∧ d ∈ B \ A) := hc
        rw [hab] at hh
        simp at hh
      have hle : selectedPairOverlap a b ≤ 1 := by
        have hle' : selectedPairOverlap a b ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (selectedCarrierIds_card_le a)
        omega
      simp only [ite_eq_left hc] at hupdate ⊢
      rw [hupdate]
      interval_cases selectedPairOverlap a b <;> rfl
    · simp only [ite_eq_right hc, Nat.add_zero] at hupdate ⊢
      rw [hupdate]
  · simp only [ite_eq_left hl, ite_eq_right hr]
  · simp only [ite_eq_right hl, ite_eq_left hr]
  · simp only [ite_eq_right hl, ite_eq_right hr]

end Rhone.Coalescent.IntervalProcess
