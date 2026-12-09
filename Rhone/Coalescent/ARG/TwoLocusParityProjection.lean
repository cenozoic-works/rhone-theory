/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.FiniteLaminarParity
public import Rhone.Coalescent.ARG.TwoLocusParitySystem
public import Mathlib.Data.Finset.Card

/-! # Parity under physical coalescence and recombination -/

@[expose] public section

namespace Rhone.Coalescent.ParityCount

open Finset FiniteLaminarParity

def fromOddIds {α : Type*} [DecidableEq α]
    (A B : Finset α) : State := ((A \ B).card,(B \ A).card,(A ∩ B).card)

theorem fromOddIds_leftCount {α : Type*} [DecidableEq α]
    (A B : Finset α) : leftCount (fromOddIds A B) = A.card := by
  unfold fromOddIds leftCount
  have h₁ : A \ B = A \ (A ∩ B) := by ext a; simp
  rw [h₁, card_sdiff_of_subset inter_subset_left,
    Nat.sub_add_cancel (card_le_card inter_subset_left)]

theorem fromOddIds_rightCount {α : Type*} [DecidableEq α]
    (A B : Finset α) : rightCount (fromOddIds A B) = B.card := by
  unfold fromOddIds rightCount
  have h₁ : B \ A = B \ (A ∩ B) := by ext a; simp [and_comm]
  rw [h₁, card_sdiff_of_subset inter_subset_right,
    Nat.sub_add_cancel (card_le_card inter_subset_right)]

def mergeIds {α : Type*} [DecidableEq α] (i j c a : α) := if a = i ∨ a = j then c else a

def mergeOddIds {α : Type*} [DecidableEq α] (S : Finset α) (i j c : α) : Finset α :=
  if (i ∈ S ↔ j ∈ S) then (S.erase i).erase j else insert c ((S.erase i).erase j)

theorem oddFiberValues_mergeIds {α : Type*} [DecidableEq α] (S : Finset α) {i j c : α}
    (hij : i ≠ j) (hc : c ∉ S) :
    oddFiberValues S (mergeIds i j c) = mergeOddIds S i j c := by
  ext a
  rw [mem_oddFiberValues]
  by_cases ha : a = c
  · subst a
    have hf : S.filter (fun b => mergeIds i j c b = c) = S ∩ {i, j} := by
      ext b
      rw [mem_filter]
      simp only [mem_inter, mem_insert, mem_singleton, mergeIds]
      refine and_congr_right fun hb => ?_
      by_cases h : b = i ∨ b = j
      · simp [h]
      · have hbc : b ≠ c := fun he => hc (he ▸ hb)
        simp [h, hbc]
    rw [hf]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have he : S ∩ {i, j} = {i, j} := by
        ext b
        simp only [mem_inter, mem_insert, mem_singleton]
        aesop
      rw [he, card_pair hij]
      simp [mergeOddIds, hi, hj, hc]
    · have he : S ∩ {i, j} = {i} := by
        ext b
        simp only [mem_inter, mem_insert, mem_singleton]
        aesop
      simp [he, mergeOddIds, hi, hj]
    · have he : S ∩ {i, j} = {j} := by
        ext b
        simp only [mem_inter, mem_insert, mem_singleton]
        aesop
      simp [he, mergeOddIds, hi, hj]
    · have he : S ∩ {i, j} = ∅ := by
        ext b
        simp only [mem_inter, mem_insert, mem_singleton]
        aesop
      simp [he, mergeOddIds, hi, hj, hc]
  · let U := (S.erase i).erase j
    have hf : S.filter (fun b => mergeIds i j c b = a) = U.filter (fun b => b = a) := by
      ext b
      rw [mem_filter, mem_filter]
      simp only [mergeIds, U, mem_erase]
      by_cases h : b = i ∨ b = j
      · simp [h, Ne.symm ha]
        tauto
      · push Not at h
        simp [h, and_comm]
    rw [hf]
    have hR : a ∈ mergeOddIds S i j c ↔ a ∈ U := by
      unfold mergeOddIds
      split_ifs <;> simp [ha, U]
    rw [hR]
    by_cases hU : a ∈ U
    · have he : U.filter (fun b => b = a) = {a} := by
        ext b
        simp only [mem_filter, mem_singleton]
        exact ⟨And.right, fun h => h.symm ▸ ⟨hU, rfl⟩⟩
      simp [he, hU]
    · have he : U.filter (fun b => b = a) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro b hb he
        exact hU (he ▸ hb)
      simp [he, hU]

def splitIds {α : Type*} [DecidableEq α] (i c a : α) := if a = i then c else a

theorem oddFiberValues_splitIds {α : Type*} [DecidableEq α] (S : Finset α) {i c : α} (hc : c ∉ S) :
    oddFiberValues S (splitIds i c) =
      if i ∈ S then insert c (S.erase i) else S := by
  have hinj : Set.InjOn (splitIds i c) (S : Set α) := by
    intro a ha b hb he
    change a ∈ S at ha
    change b ∈ S at hb
    unfold splitIds at he
    split_ifs at he with hA hB hB
    · exact hA.trans hB.symm
    · exact False.elim (hc (he ▸ hb))
    · exact False.elim (hc (he ▸ ha))
    · exact he
  rw [oddFiberValues_of_injective S _ hinj]
  ext a
  rw [mem_image]
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, mem_insert, mem_erase]
    constructor
    · rintro ⟨b, hb, rfl⟩
      by_cases he : b = i
      · simp [splitIds, he]
      · simp [splitIds, he, hb]
    · rintro (rfl | ⟨hai, ha⟩)
      · exact ⟨i, hi, by simp [splitIds]⟩
      · exact ⟨a, ha, by simp [splitIds, hai]⟩
  · simp only [hi, ite_false]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hbi : b ≠ i := fun he => hi (he ▸ hb)
      simpa [splitIds, hbi] using hb
    · intro ha
      have hai : a ≠ i := fun he => hi (he ▸ ha)
      exact ⟨a, ha, by simp [splitIds, hai]⟩

abbrev CarrierTag := Bool × Bool

def carrierTag {α : Type*} [DecidableEq α] (A B : Finset α) (i : α) : CarrierTag :=
  (decide (i ∈ A), decide (i ∈ B))

def tagXor (u v : CarrierTag) : CarrierTag := (Bool.xor u.1 v.1, Bool.xor u.2 v.2)

def carriersOfTag {α : Type*} [DecidableEq α] (A B : Finset α) (t : CarrierTag) : Finset α :=
  (A ∪ B).filter (fun i => carrierTag A B i = t)

theorem mem_carriersOfTag_iff {α : Type*} [DecidableEq α] {A B : Finset α} {t : CarrierTag}
    (ht : t ≠ (false, false)) {i : α} : i ∈ carriersOfTag A B t ↔ carrierTag A B i = t := by
  simp only [carriersOfTag, mem_filter, mem_union]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra hn
  push Not at hn
  have he : carrierTag A B i = (false, false) := by simp [carrierTag, hn.1, hn.2]
  exact ht (h.symm.trans he)

theorem carriersOfTag_left {α : Type*} [DecidableEq α]
    (A B : Finset α) : carriersOfTag A B (true, false) = A \ B := by
  ext i
  rw [mem_carriersOfTag_iff (by decide)]
  simp [carrierTag]

theorem carriersOfTag_right {α : Type*} [DecidableEq α]
    (A B : Finset α) : carriersOfTag A B (false, true) = B \ A := by
  ext i
  rw [mem_carriersOfTag_iff (by decide)]
  simp [carrierTag, and_comm]

theorem carriersOfTag_shared {α : Type*} [DecidableEq α]
    (A B : Finset α) : carriersOfTag A B (true, true) = A ∩ B := by
  ext i
  rw [mem_carriersOfTag_iff (by decide)]
  simp [carrierTag]

private theorem decide_mem_mergeOddIds {α : Type*} [DecidableEq α] (S : Finset α) {i j c a : α}
    (hc : c ∉ S) :
    decide (a ∈ mergeOddIds S i j c) =
      if a = c then (Bool.xor (decide (i ∈ S)) (decide (j ∈ S)))
      else if a = i ∨ a = j then false else decide (a ∈ S) := by
  by_cases ha : a = c
  · subst a
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [mergeOddIds, hi, hj, hc]
  · by_cases h : a = i ∨ a = j
    · rcases h with rfl | rfl <;> simp [mergeOddIds, ha] <;> split_ifs <;> simp_all
    · push Not at h
      unfold mergeOddIds
      split_ifs <;> simp_all

theorem carrierTag_mergeOddIds {α : Type*} [DecidableEq α]
    (A B : Finset α) {i j c a : α} (hcA : c ∉ A) (hcB : c ∉ B) :
    carrierTag (mergeOddIds A i j c) (mergeOddIds B i j c) a =
      if a = c then tagXor (carrierTag A B i) (carrierTag A B j)
      else if a = i ∨ a = j then (false, false) else carrierTag A B a := by
  unfold carrierTag tagXor
  rw [decide_mem_mergeOddIds _ hcA, decide_mem_mergeOddIds _ hcB]
  split_ifs <;> rfl

theorem carriersOfTag_mergeOddIds {α : Type*} [DecidableEq α]
    (A B : Finset α) {i j c : α} (hcA : c ∉ A) (hcB : c ∉ B)
    (t : CarrierTag) (ht : t ≠ (false, false)) :
    carriersOfTag (mergeOddIds A i j c) (mergeOddIds B i j c) t =
      let U := ((carriersOfTag A B t).erase i).erase j
      if tagXor (carrierTag A B i) (carrierTag A B j) = t then insert c U else U := by
  ext a
  rw [mem_carriersOfTag_iff ht, carrierTag_mergeOddIds _ _ hcA hcB]
  have hf : c ∉ carriersOfTag A B t := by simp [carriersOfTag, hcA, hcB]
  by_cases ha : a = c
  · subst a
    by_cases h : tagXor (carrierTag A B i) (carrierTag A B j) = t
    · simp [h]
    · simp [h, hf]
  · simp only [ha, ite_false]
    rw [show a ∈ (if tagXor (carrierTag A B i) (carrierTag A B j) = t then
        insert c (((carriersOfTag A B t).erase i).erase j)
      else ((carriersOfTag A B t).erase i).erase j) ↔
      a ∈ ((carriersOfTag A B t).erase i).erase j by split_ifs <;> simp [ha]]
    rw [mem_erase, mem_erase, mem_carriersOfTag_iff ht]
    by_cases h : a = i ∨ a = j
    · simp only [h, ite_true, Ne.symm ht]
      tauto
    · push Not at h
      simp [h]

private theorem card_erase_two {α : Type*} [DecidableEq α] {S : Finset α} {i j : α} (hij : i ≠ j) :
    ((S.erase i).erase j).card =
      S.card - (if i ∈ S then 1 else 0) - (if j ∈ S then 1 else 0) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi]
    simp [hi, hj]
  · rw [erase_eq_of_notMem (fun h => hj (mem_of_mem_erase h)), card_erase_of_mem hi]
    simp [hi, hj]
  · rw [erase_eq_of_notMem hi, card_erase_of_mem hj]
    simp [hi, hj]
  · rw [erase_eq_of_notMem hi, erase_eq_of_notMem hj]
    simp [hi, hj]

theorem card_carriersOfTag_mergeOddIds {α : Type*} [DecidableEq α]
    (A B : Finset α) {i j c : α} (hij : i ≠ j)
    (hcA : c ∉ A) (hcB : c ∉ B) (t : CarrierTag) (ht : t ≠ (false, false)) :
    (carriersOfTag (mergeOddIds A i j c) (mergeOddIds B i j c) t).card =
      (carriersOfTag A B t).card - (if carrierTag A B i = t then 1 else 0) -
        (if carrierTag A B j = t then 1 else 0) +
        (if tagXor (carrierTag A B i) (carrierTag A B j) = t then 1 else 0) := by
  rw [carriersOfTag_mergeOddIds _ _ hcA hcB _ ht]
  have hf : c ∉ carriersOfTag A B t := by simp [carriersOfTag, hcA, hcB]
  have hf' : c ∉ ((carriersOfTag A B t).erase i).erase j :=
    fun h => hf (mem_of_mem_erase (mem_of_mem_erase h))
  have he := card_erase_two (S := carriersOfTag A B t) hij
  simp only [mem_carriersOfTag_iff ht] at he
  dsimp only
  by_cases h : tagXor (carrierTag A B i) (carrierTag A B j) = t
  · simp only [h, ite_true, card_insert_of_notMem hf', he]
  · simp only [h, ite_false, he, add_zero]

def coalitionClass : CarrierTag → CarrierTag → Option (Fin 7)
  | (true, false), (true, false) => some 0
  | (false, true), (false, true) => some 1
  | (true, true), (true, true) => some 2
  | (true, false), (false, true) | (false, true), (true, false) => some 3
  | (true, false), (true, true) | (true, true), (true, false) => some 4
  | (false, true), (true, true) | (true, true), (false, true) => some 5
  | _, _ => none

def tagCount (s : State) : CarrierTag → ℕ
  | (true, false) => s.1
  | (false, true) => s.2.1
  | (true, true) => s.2.2
  | (false, false) => 0

def mergeTagCount (s : State) (u v t : CarrierTag) : ℕ :=
  tagCount s t - (if u = t then 1 else 0) - (if v = t then 1 else 0) +
    (if tagXor u v = t then 1 else 0)

private theorem mergeTagCount_eq (s : State) (u v t : CarrierTag)
    (ht : t ≠ (false, false))
    (hA : u = t → 0 < tagCount s t) (hB : v = t → 0 < tagCount s t) :
    mergeTagCount s u v t =
      tagCount ((coalitionClass u v).elim s (transitions s)) t := by
  rcases s with ⟨x, y, z⟩
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  rcases t with ⟨e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [mergeTagCount, tagCount, coalitionClass, tagXor, transitions, Nat.sub_sub] at * <;> omega

theorem carriersOfTag_card_eq_tagCount {α : Type*} [DecidableEq α] (A B : Finset α)
    (t : CarrierTag) (ht : t ≠ (false, false)) :
    (carriersOfTag A B t).card = tagCount (fromOddIds A B) t := by
  obtain ⟨u, v⟩ := t
  cases u <;> cases v <;>
    simp [carriersOfTag_left, carriersOfTag_right, carriersOfTag_shared, tagCount, fromOddIds] at *

theorem fromOddIds_merge {α : Type*} [DecidableEq α] (A B : Finset α) {i j c : α}
    (hij : i ≠ j) (hcA : c ∉ A) (hcB : c ∉ B) :
    fromOddIds (mergeOddIds A i j c) (mergeOddIds B i j c) =
      (coalitionClass (carrierTag A B i) (carrierTag A B j)).elim (fromOddIds A B)
        (transitions (fromOddIds A B)) := by
  let S := fromOddIds A B
  let T := fromOddIds (mergeOddIds A i j c) (mergeOddIds B i j c)
  let L := (coalitionClass (carrierTag A B i) (carrierTag A B j)).elim S (transitions S)
  have he (t : CarrierTag) (ht : t ≠ (false, false)) : tagCount T t = tagCount L t := by
    have hi (hi : carrierTag A B i = t) : 0 < tagCount S t := by
      rw [← carriersOfTag_card_eq_tagCount A B t ht]
      exact card_pos.mpr ⟨i, (mem_carriersOfTag_iff ht).mpr hi⟩
    have hj (hj : carrierTag A B j = t) : 0 < tagCount S t := by
      rw [← carriersOfTag_card_eq_tagCount A B t ht]
      exact card_pos.mpr ⟨j, (mem_carriersOfTag_iff ht).mpr hj⟩
    rw [← mergeTagCount_eq S _ _ t ht hi hj]
    change tagCount (fromOddIds (mergeOddIds A i j c) (mergeOddIds B i j c)) t =
      mergeTagCount (fromOddIds A B) _ _ _
    rw [← carriersOfTag_card_eq_tagCount _ _ t ht,
      card_carriersOfTag_mergeOddIds A B hij hcA hcB t ht,
      carriersOfTag_card_eq_tagCount A B t ht]
    rfl
  exact Prod.ext (he (true, false) (by decide))
    (Prod.ext (he (false, true) (by decide)) (he (true, true) (by decide)))

theorem fromOddIds_image_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset α) (f : α → β) (hf : Set.InjOn f (↑(A ∪ B) : Set α)) :
    fromOddIds (A.image f) (B.image f) = fromOddIds A B := by
  have he : A.image f ∩ B.image f = (A ∩ B).image f := by
    ext c
    constructor
    · intro h
      obtain ⟨hA, hB⟩ := mem_inter.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      obtain ⟨j, hj, hf'⟩ := mem_image.mp hB
      have hij := hf (mem_union_left B hi) (mem_union_right A hj) hf'.symm
      subst j
      exact mem_image.mpr ⟨i, mem_inter.mpr ⟨hi, hj⟩, rfl⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem f (mem_inter.mp hi).1,
        mem_image_of_mem f (mem_inter.mp hi).2⟩
  have hl := fromOddIds_leftCount (A.image f) (B.image f)
  have hr := fromOddIds_rightCount (A.image f) (B.image f)
  rw [card_image_of_injOn (hf.mono (show (A : Set α) ⊆ ↑(A ∪ B) from
    fun _ ha => mem_union_left B ha))] at hl
  rw [card_image_of_injOn (hf.mono (show (B : Set α) ⊆ ↑(A ∪ B) from
    fun _ hb => mem_union_right A hb))] at hr
  have hc : (A.image f ∩ B.image f).card = (A ∩ B).card := by
    rw [he, card_image_of_injOn (hf.mono (show ((A ∩ B : Finset α) : Set α) ⊆ ↑(A ∪ B) from
      fun _ h => mem_union_left B (mem_inter.mp h).1))]
  apply Prod.ext
  · have hL := fromOddIds_leftCount A B
    unfold leftCount at hl hL
    change _ + (A.image f ∩ B.image f).card = _ at hl
    change _ + (A ∩ B).card = _ at hL
    omega
  · apply Prod.ext
    · have hR := fromOddIds_rightCount A B
      unfold rightCount at hr hR
      change _ + (A.image f ∩ B.image f).card = _ at hr
      change _ + (A ∩ B).card = _ at hR
      omega
    · exact hc

theorem fromOddIds_splitDistinct {α : Type*} [DecidableEq α]
    (A B : Finset α) {i c d : α} (hAc : c ∉ A) (hAd : d ∉ A)
    (hBc : c ∉ B) (hBd : d ∉ B) (hcd : c ≠ d) (hiA : i ∈ A) (hiB : i ∈ B) :
    fromOddIds (insert c (A.erase i)) (insert d (B.erase i)) =
      transitions (fromOddIds A B) 6 := by
  have he : insert c (A.erase i) ∩ insert d (B.erase i) = (A ∩ B).erase i := by
    ext a
    simp only [mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ha, hd | hb⟩
      · exact False.elim (hcd hd)
      · exact False.elim (hBc hb.2)
      · subst a
        exact False.elim (hAd ha.2)
      · exact ⟨ha.1, ha.2, hb.2⟩
    · rintro ⟨hn, ha, hb⟩
      exact ⟨Or.inr ⟨hn, ha⟩, Or.inr ⟨hn, hb⟩⟩
  have hI : i ∈ A ∩ B := mem_inter.mpr ⟨hiA, hiB⟩
  have hc : (insert c (A.erase i) ∩ insert d (B.erase i)).card = (A ∩ B).card - 1 := by
    rw [he, card_erase_of_mem hI]
  have hA : (insert c (A.erase i)).card = A.card := by
    rw [card_insert_of_notMem (fun h => hAc (mem_of_mem_erase h)), card_erase_of_mem hiA]
    have hp := card_pos.mpr ⟨i, hiA⟩
    omega
  have hB : (insert d (B.erase i)).card = B.card := by
    rw [card_insert_of_notMem (fun h => hBd (mem_of_mem_erase h)), card_erase_of_mem hiB]
    have hp := card_pos.mpr ⟨i, hiB⟩
    omega
  have hp := card_pos.mpr ⟨i, hI⟩
  have hL := fromOddIds_leftCount A B
  have hR := fromOddIds_rightCount A B
  have hL' := fromOddIds_leftCount (insert c (A.erase i)) (insert d (B.erase i))
  have hR' := fromOddIds_rightCount (insert c (A.erase i)) (insert d (B.erase i))
  rw [hA] at hL'
  rw [hB] at hR'
  simp only [leftCount, rightCount, fromOddIds] at hL hR hL' hR'
  apply Prod.ext
  · change ((insert c (A.erase i)) \ insert d (B.erase i)).card = (A \ B).card + 1
    change ((insert c (A.erase i)) \ insert d (B.erase i)).card + _ = _ at hL'
    omega
  · apply Prod.ext
    · change ((insert d (B.erase i)) \ insert c (A.erase i)).card = (B \ A).card + 1
      change ((insert d (B.erase i)) \ insert c (A.erase i)).card + _ = _ at hR'
      omega
    · exact hc

theorem fromOddIds_splitMove {α : Type*} [DecidableEq α]
    (A B : Finset α) {i c d : α} (hAc : c ∉ A) (hAd : d ∉ A)
    (hBc : c ∉ B) (hBd : d ∉ B) :
    fromOddIds (oddFiberValues A (splitIds i c)) (oddFiberValues B (splitIds i d)) =
      if i ∈ A ∩ B ∧ c ≠ d then transitions (fromOddIds A B) 6 else fromOddIds A B := by
  have hinj (e : α) (hf : e ∉ A ∪ B) : Set.InjOn (splitIds i e) (↑(A ∪ B) : Set α) := by
    intro a ha b hb he
    change a ∈ A ∪ B at ha
    change b ∈ A ∪ B at hb
    unfold splitIds at he
    split_ifs at he with hA hB hB
    · exact hA.trans hB.symm
    · exact False.elim (hf (he ▸ hb))
    · exact False.elim (hf (he ▸ ha))
    · exact he
  have hc := hinj c (fun h => (mem_union.mp h).elim hAc hBc)
  have hd := hinj d (fun h => (mem_union.mp h).elim hAd hBd)
  by_cases h : i ∈ A ∩ B ∧ c ≠ d
  · obtain ⟨hiA, hiB⟩ := mem_inter.mp h.1
    have hcd := h.2
    rw [ite_eq_left ⟨mem_inter.mpr ⟨hiA, hiB⟩, hcd⟩, oddFiberValues_splitIds A hAc,
      oddFiberValues_splitIds B hBd, ite_eq_left hiA, ite_eq_left hiB]
    exact fromOddIds_splitDistinct A B hAc hAd hBc hBd hcd hiA hiB
  · rw [ite_eq_right h]
    by_cases hi : i ∈ A
    · have he : oddFiberValues B (splitIds i d) = oddFiberValues B (splitIds i c) := by
        rw [oddFiberValues_splitIds B hBd, oddFiberValues_splitIds B hBc]
        split_ifs with hj
        · have hcd : c = d := by
            by_contra hcd
            exact h ⟨mem_inter.mpr ⟨hi, hj⟩, hcd⟩
          rw [hcd]
        · rfl
      rw [he, oddFiberValues_of_injective A _ (hc.mono (fun _ ha => mem_union_left B ha)),
        oddFiberValues_of_injective B _ (hc.mono (fun _ hb => mem_union_right A hb))]
      exact fromOddIds_image_injOn A B _ hc
    · have he : oddFiberValues A (splitIds i c) = oddFiberValues A (splitIds i d) := by
        rw [oddFiberValues_splitIds A hAc, oddFiberValues_splitIds A hAd, ite_eq_right hi,
          ite_eq_right hi]
      rw [he, oddFiberValues_of_injective A _ (hd.mono (fun _ ha => mem_union_left B ha)),
        oddFiberValues_of_injective B _ (hd.mono (fun _ hb => mem_union_right A hb))]
      exact fromOddIds_image_injOn A B _ hd

def sortedPair {α : Type*} [LinearOrder α] (p : α × α) : α × α :=
  if p.1 < p.2 then p else p.swap

def mixedPairs {α : Type*} [LinearOrder α] (A B : Finset α) : Finset (α × α) :=
  ((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => p.1 < p.2 ∧
    ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))

theorem mixedPairs_eq_image {α : Type*} [LinearOrder α] (A B : Finset α)
    (h : Disjoint A B) : mixedPairs A B = (A ×ˢ B).image sortedPair := by
  ext p
  rcases p with ⟨i, j⟩
  simp only [mixedPairs, mem_filter, mem_product, mem_union, mem_image]
  constructor
  · rintro ⟨-, hlt, hab | hab⟩
    · exact ⟨(i, j), hab, by simp [sortedPair, hlt]⟩
    · exact ⟨(j, i), hab.symm, by simp [sortedPair, not_lt_of_ge hlt.le]⟩
  · rintro ⟨⟨u, v⟩, hUV, he⟩
    have hn : u ≠ v := fun he => (disjoint_left.mp h) hUV.1 (he.symm ▸ hUV.2)
    rcases lt_or_gt_of_ne hn with hl | hl
    · have he' : (u, v) = (i, j) := by simpa [sortedPair, hl] using he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact ⟨⟨Or.inl hUV.1, Or.inr hUV.2⟩, hl, Or.inl hUV⟩
    · have he' : (v, u) = (i, j) := by simpa [sortedPair, not_lt_of_ge hl.le] using he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact ⟨⟨Or.inr hUV.2, Or.inl hUV.1⟩, hl, Or.inr hUV.symm⟩

theorem mixedPairs_card {α : Type*} [LinearOrder α] (A B : Finset α) (h : Disjoint A B) :
    (mixedPairs A B).card = A.card * B.card := by
  rw [mixedPairs_eq_image A B h, card_image_of_injOn, card_product]
  intro p hp q hq he
  have hp' := mem_product.mp hp
  have hq' := mem_product.mp hq
  unfold sortedPair at he
  split_ifs at he
  · exact he
  · have he' := congrArg Prod.fst he
    exact False.elim ((disjoint_left.mp h) hp'.1 (he'.symm ▸ hq'.2))
  · have he' := congrArg Prod.fst he
    exact False.elim ((disjoint_left.mp h) hq'.1 (he' ▸ hp'.2))
  · exact Prod.swap_injective he

end Rhone.Coalescent.ParityCount
