/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedPairClockProjection
public import Rhone.Coalescent.ARG.SelectedPairMarkerSteps

/-! # Pointwise jump adjustments for the physical selected pair clock -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset IntervalCounts SelectedPairClockState
open scoped ENNReal

noncomputable def selectedPairClockAdjustment (f : SelectedPairClockState → ℝ)
    (s : SelectedPairClockState) (join split left right : ℝ) : ℝ :=
  match s with
  | disjoint => join * (f oneShared - f disjoint) +
      left * (f rightOnly - f disjoint) + right * (f leftOnly - f disjoint)
  | oneShared => join * (f twoShared - f oneShared) +
      split * (f disjoint - f oneShared) +
      left * (f rightOnly - f oneShared) + right * (f leftOnly - f oneShared)
  | twoShared => split * (f oneShared - f twoShared) + left * (f done - f twoShared)
  | leftOnly => left * (f done - f leftOnly)
  | rightOnly => right * (f done - f rightOnly)
  | done => 0

private def currentMode (A B : Prop) [Decidable A] [Decidable B] (k : ℕ) :
    SelectedPairClockState :=
  if A then
    if B then if k = 0 then disjoint else if k = 1 then oneShared else twoShared
    else leftOnly
  else if B then rightOnly else done

private noncomputable def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem adjustment_coal (f : SelectedPairClockState → ℝ) (k : ℕ) (hk : k ≤ 2)
    (A B L R J : Prop) [Decidable A] [Decidable B] [Decidable L] [Decidable R] [Decidable J]
    (hd : A → B → k = 2 → (L ↔ R))
    (hs : A → B → L → R → k = 2)
    (hj : A → B → J → ¬ L ∧ ¬ R ∧ k ≠ 2) :
    f (if A ∧ ¬ L then
        if B ∧ ¬ R then
          if J then if k = 0 then oneShared else twoShared else currentMode A B k
        else leftOnly
      else if B ∧ ¬ R then rightOnly else done) - f (currentMode A B k) =
      selectedPairClockAdjustment f (currentMode A B k) (bit J) 0 (bit L) (bit R) := by
  interval_cases k <;> by_cases hA : A <;> by_cases hB : B <;>
    by_cases hL : L <;> by_cases hR : R <;> by_cases hJ : J <;>
    simp_all [currentMode, bit, selectedPairClockAdjustment]

private theorem adjustment_split (f : SelectedPairClockState → ℝ) (k : ℕ)
    (hk : k ≤ 2) (A B H : Prop) [Decidable A] [Decidable B] [Decidable H]
    (hp : A → B → H → 0 < k) :
    f (if H ∧ A ∧ B then if k = 2 then oneShared else disjoint else currentMode A B k) -
      f (currentMode A B k) =
      selectedPairClockAdjustment f (currentMode A B k) 0 (bit H) 0 0 := by
  interval_cases k <;> by_cases hA : A <;> by_cases hB : B <;> by_cases hH : H <;>
    simp_all [currentMode, bit, selectedPairClockAdjustment]

private theorem selectedPairClockState_eq_mode (a b : Fin 2 → ℕ) :
    selectedPairClockState a b = currentMode (Function.Injective a) (Function.Injective b)
      (selectedPairOverlap a b) := by
  simp [selectedPairClockState, currentMode, selectedCarrierIds_card_eq_two_iff]

theorem selectedCarrierIds_pair (a : Fin 2 → ℕ) :
    selectedCarrierIds a = {a 0, a 1} := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    fin_cases j <;> simp
  · intro hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

private theorem selectedPairOverlap_le_two (a b : Fin 2 → ℕ) : selectedPairOverlap a b ≤ 2 :=
  (Finset.card_le_card Finset.inter_subset_left).trans (selectedCarrierIds_card_le a)

noncomputable def selectedClockJoin (x y : GenomicProbe) (z w : AugmentedState)
    (a b : Fin 2 → ℕ) : ℝ :=
  (∑ p ∈ (selectedCarrierIds a \ selectedCarrierIds b) ×ˢ
    (selectedCarrierIds b \ selectedCarrierIds a), crossJoinMarker x y z w p.1 p.2).toReal

noncomputable def selectedClockSplit (x y : GenomicProbe) (z w : AugmentedState)
    (a b : Fin 2 → ℕ) : ℝ :=
  (∑ p ∈ selectedCarrierIds a ∩ selectedCarrierIds b, crossSeparateMarker x y z w p).toReal

noncomputable def selectedClockLocusMerge (x : GenomicProbe) (z w : AugmentedState)
    (a : Fin 2 → ℕ) : ℝ := if Function.Injective a then
  (crossJoinMarker x x z w (a 0) (a 1)).toReal else 0

private theorem selectedClockLocusMerge_coal (x : GenomicProbe) (z w : AugmentedState)
    (hv : Valid z.1) (u v : Fin z.1.2.2.1) (huv : u.val < v.val)
    (hw : w.2.2 = .inr (.inl (u.val, v.val))) (a : Fin 2 → ℕ)
    (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i)) :
    selectedClockLocusMerge x z w a =
      bit ((z.1.2.2.2 u).1 ∈ selectedCarrierIds a ∧ (z.1.2.2.2 v).1 ∈ selectedCarrierIds a) := by
  classical
  let d := (z.1.2.2.2 u).1
  let e := (z.1.2.2.2 v).1
  have hde : d ≠ e := fun h => (ne_of_lt huv) (congrArg Fin.val (hv.2.2.2 h))
  unfold selectedClockLocusMerge bit
  by_cases h : Function.Injective a
  · have hne := h.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp only [ite_eq_left h, crossJoinMarker, hw]
    have hstep := ancestorStep_coal_cross_eq_iff z.1 x x hv u v huv (ha 0) (ha 1)
    have hmem : ((a 0 = d ∧ a 1 = e) ∨ (a 0 = e ∧ a 1 = d)) ↔
        d ∈ selectedCarrierIds a ∧ e ∈ selectedCarrierIds a := by
      simp only [selectedCarrierIds_pair, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩)
        · exact ⟨Or.inl hl.symm, Or.inr hr.symm⟩
        · exact ⟨Or.inr hr.symm, Or.inl hl.symm⟩
      · rintro ⟨hl | hl, hr | hr⟩
        · exact (hde (hl.trans hr.symm)).elim
        · exact Or.inl ⟨hl.symm, hr.symm⟩
        · exact Or.inr ⟨hr.symm, hl.symm⟩
        · exact (hde (hl.trans hr.symm)).elim
    have ht : ancestorStep z.1 (.inr (.inl (u.val, v.val))) x (a 0) =
        ancestorStep z.1 (.inr (.inl (u.val, v.val))) x (a 1) ↔
          d ∈ selectedCarrierIds a ∧ e ∈ selectedCarrierIds a := by
      rw [hstep]
      exact Iff.trans (or_iff_right hne) hmem
    by_cases hh : d ∈ selectedCarrierIds a ∧ e ∈ selectedCarrierIds a
    · rw [ite_eq_left (ht.mpr hh), ite_eq_left hh, ENNReal.toReal_one]
    · rw [ite_eq_right (fun he => hh (ht.mp he)), ite_eq_right hh, ENNReal.toReal_zero]
  · rw [ite_eq_right h, ite_eq_right]
    intro ⟨hd,he⟩
    have hc : 2 ≤ (selectedCarrierIds a).card := by
      have hh : ({d,e} : Finset ℕ) ⊆ selectedCarrierIds a := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hd
        · exact he
      have hh' := Finset.card_le_card hh
      simpa [Finset.card_insert_of_notMem, hde] using hh'
    exact h ((selectedCarrierIds_card_eq_two_iff a).mp
      (le_antisymm (selectedCarrierIds_card_le a) hc))

theorem selectedPairClock_adjustment_coal (f : SelectedPairClockState → ℝ)
    (x y : GenomicProbe) (z w : AugmentedState) (hv : Valid z.1)
    (u v : Fin z.1.2.2.1) (huv : u.val < v.val)
    (hw : w.2.2 = .inr (.inl (u.val, v.val)))
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried z.1 (y.val : ℝ) (b i)) :
    let a' := fun i => ancestorStep z.1 w.2.2 x (a i)
    let b' := fun i => ancestorStep z.1 w.2.2 y (b i)
    f (selectedPairClockState a' b') - f (selectedPairClockState a b) =
      selectedPairClockAdjustment f (selectedPairClockState a b)
        (selectedClockJoin x y z w a b) (selectedClockSplit x y z w a b)
        (selectedClockLocusMerge x z w a) (selectedClockLocusMerge y z w b) := by
  classical
  dsimp only
  let A := selectedCarrierIds a
  let B := selectedCarrierIds b
  let d := (z.1.2.2.2 u).1
  let e := (z.1.2.2.2 v).1
  let L := d ∈ A ∧ e ∈ A
  let T := d ∈ B ∧ e ∈ B
  let J := (d ∈ A \ B ∧ e ∈ B \ A) ∨ (e ∈ A \ B ∧ d ∈ B \ A)
  have hA (i : ℕ) (hi : i ∈ A) : ancestorCarried z.1 (x.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ha j
  have hB (i : ℕ) (hi : i ∈ B) : ancestorCarried z.1 (y.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hb j
  have hjoin : selectedClockJoin x y z w a b = bit J := by
    unfold selectedClockJoin
    rw [sum_crossJoinMarker_coal x y z w hv u v huv hw A B hA hB]
    by_cases hh : J
    · rw [ite_eq_left hh, bit, ite_eq_left hh, ENNReal.toReal_one]
    · rw [ite_eq_right hh, bit, ite_eq_right hh, ENNReal.toReal_zero]
  have hsplit : selectedClockSplit x y z w a b = 0 := by
    unfold selectedClockSplit
    have hz : (∑ i ∈ A ∩ B, crossSeparateMarker x y z w i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨hiA,hiB⟩ := Finset.mem_inter.mp hi
      unfold crossSeparateMarker
      rw [hw, ite_eq_left ((ancestorStep_coal_cross_eq_iff z.1 x y hv u v huv
        (hA i hiA) (hB i hiB)).mpr (Or.inl rfl))]
    change (∑ i ∈ A ∩ B, crossSeparateMarker x y z w i).toReal = 0
    rw [hz, ENNReal.toReal_zero]
  rw [hjoin, hsplit, selectedClockLocusMerge_coal x z w hv u v huv hw a ha,
    selectedClockLocusMerge_coal y z w hv u v huv hw b hb]
  conv_lhs => rw [hw, selectedPairClockState_coal z.1 x y hv u v huv a b ha hb]
  simp only [selectedPairClockState_eq_mode]
  refine adjustment_coal f (selectedPairOverlap a b) (selectedPairOverlap_le_two a b)
    (Function.Injective a) (Function.Injective b) L T J ?_ ?_ ?_
  · intro ha hb hk
    have he := (selectedPairOverlap_eq_two_iff ha hb).mp hk
    change (d ∈ A ∧ e ∈ A) ↔ d ∈ B ∧ e ∈ B
    rw [show A = B from he]
  · intro ha hb hL hT
    have hde : d ≠ e := fun h => (ne_of_lt huv) (congrArg Fin.val (hv.2.2.2 h))
    have hsub : ({d,e} : Finset ℕ) ⊆ A ∩ B := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hL.1,hT.1⟩
      · exact Finset.mem_inter.mpr ⟨hL.2,hT.2⟩
    have hle : 2 ≤ selectedPairOverlap a b := by
      change 2 ≤ (A ∩ B).card
      simpa [Finset.card_insert_of_notMem, hde] using Finset.card_le_card hsub
    exact le_antisymm (selectedPairOverlap_le_two a b) hle
  · intro ha hb hJ
    have hn : ¬ L ∧ ¬ T := by
      dsimp only [L,T,J] at *
      simp only [Finset.mem_sdiff] at hJ
      tauto
    refine ⟨hn.1, hn.2, fun hk => ?_⟩
    have he : A = B := (selectedPairOverlap_eq_two_iff ha hb).mp hk
    change (d ∈ A \ B ∧ e ∈ B \ A) ∨ (e ∈ A \ B ∧ d ∈ B \ A) at hJ
    simp [he] at hJ

theorem selectedPairClock_adjustment_split (f : SelectedPairClockState → ℝ)
    (x y : GenomicProbe) (hxy : x < y) (z w : AugmentedState) (hv : Valid z.1)
    (u : Fin z.1.2.2.1) (c : ℝ) (hw : w.2.2 = .inr (.inr (u.val, c)))
    (a b : Fin 2 → ℕ) (ha : ∀ i, ancestorCarried z.1 (x.val : ℝ) (a i))
    (hb : ∀ i, ancestorCarried z.1 (y.val : ℝ) (b i)) :
    let a' := fun i => ancestorStep z.1 w.2.2 x (a i)
    let b' := fun i => ancestorStep z.1 w.2.2 y (b i)
    f (selectedPairClockState a' b') - f (selectedPairClockState a b) =
      selectedPairClockAdjustment f (selectedPairClockState a b)
        (selectedClockJoin x y z w a b) (selectedClockSplit x y z w a b)
        (selectedClockLocusMerge x z w a) (selectedClockLocusMerge y z w b) := by
  classical
  dsimp only
  let A := selectedCarrierIds a
  let B := selectedCarrierIds b
  let H := (z.1.2.2.2 u).1 ∈ A ∩ B ∧ (x.val : ℝ) < c ∧ c ≤ (y.val : ℝ)
  have hA (i : ℕ) (hi : i ∈ A) : ancestorCarried z.1 (x.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ha j
  have hB (i : ℕ) (hi : i ∈ B) : ancestorCarried z.1 (y.val : ℝ) i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hb j
  have hsplit : selectedClockSplit x y z w a b = bit H := by
    unfold selectedClockSplit
    rw [sum_crossSeparateMarker_split x y hxy z w hv u c hw A B hA hB]
    by_cases hh : H
    · rw [ite_eq_left hh, bit, ite_eq_left hh, ENNReal.toReal_one]
    · rw [ite_eq_right hh, bit, ite_eq_right hh, ENNReal.toReal_zero]
  have hjoin : selectedClockJoin x y z w a b = 0 := by
    unfold selectedClockJoin
    have hz : (∑ p ∈ (A \ B) ×ˢ (B \ A), crossJoinMarker x y z w p.1 p.2) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
      obtain ⟨hiA,hiB⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hjB,_⟩ := Finset.mem_sdiff.mp hj
      unfold crossJoinMarker
      rw [hw]
      apply ite_eq_right
      intro h
      have heq := (ancestorStep_split_cross_eq_iff z.1 x y hxy hv u c
        (hA _ hiA) (hB _ hjB)).mp h
      exact hiB (heq.1 ▸ hjB)
    change (∑ p ∈ (A \ B) ×ˢ (B \ A), crossJoinMarker x y z w p.1 p.2).toReal = 0
    rw [hz, ENNReal.toReal_zero]
  have hmove (q : GenomicProbe) (v : Fin 2 → ℕ)
      (hv' : ∀ i, ancestorCarried z.1 (q.val : ℝ) (v i)) :
      selectedClockLocusMerge q z w v = 0 := by
    unfold selectedClockLocusMerge
    by_cases hinj : Function.Injective v
    · have hn := hinj.ne (show (0 : Fin 2) ≠ 1 by decide)
      rw [ite_eq_left hinj, crossJoinMarker, hw, ite_eq_right
        (ancestorStep_split_ne z.1 q hv u c (hv' 0) (hv' 1) hn), ENNReal.toReal_zero]
    · rw [ite_eq_right hinj]
  rw [hjoin, hsplit, hmove x a ha, hmove y b hb]
  conv_lhs => rw [hw, selectedPairClockState_split z.1 x y hxy hv u c a b ha hb]
  simp only [selectedPairClockState_eq_mode]
  refine adjustment_split f (selectedPairOverlap a b) (selectedPairOverlap_le_two a b)
    (Function.Injective a) (Function.Injective b) H ?_
  intro _ _ hh
  exact Finset.card_pos.mpr ⟨_, hh.1⟩

end Rhone.Coalescent.IntervalProcess
