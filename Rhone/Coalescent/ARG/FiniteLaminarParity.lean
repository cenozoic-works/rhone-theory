/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Finset.Max

/-! # Even fibres of finite laminar clade membership -/

@[expose] public section

namespace Rhone.Coalescent.FiniteLaminarParity

open Finset

def cladeSignature {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (i : α) :=
  D.filter fun A => i ∈ A

theorem cladeSignature_eq_iff {α : Type*} [DecidableEq α]
    (D : Finset (Finset α)) (i j : α) :
    cladeSignature D i = cladeSignature D j ↔ ∀ A ∈ D, i ∈ A ↔ j ∈ A := by
  constructor
  · intro h A hA
    have he : A ∈ cladeSignature D i ↔ A ∈ cladeSignature D j := by rw [h]
    simpa [cladeSignature, hA] using he
  · intro h
    ext A
    simp only [cladeSignature, mem_filter]
    exact and_congr_right (h A)

theorem laminar_signature_even {α : Type*} [DecidableEq α]
    (S : Finset α) (𝒞 : Finset (Finset α)) (hS : Even S.card)
    (h𝒞 : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (hE : ∀ A ∈ 𝒞, Even (S ∩ A).card) (i : α) (hi : i ∈ S) :
    Even (S.filter (fun j => cladeSignature 𝒞 j = cladeSignature 𝒞 i)).card := by
  revert h𝒞 hE i hi
  refine 𝒞.strongInductionOn ?_
  intro 𝒞 ih h𝒞 hE i hi
  by_cases hne : 𝒞.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp hne
    simpa [he, cladeSignature] using hS
  obtain ⟨A, hA, hmin⟩ := 𝒞.exists_min_image card hne
  let 𝒟 := 𝒞.erase A
  have hsub : 𝒟 ⊆ 𝒞 := erase_subset _ _
  have hD : 𝒟 ⊂ 𝒞 := erase_ssubset hA
  let B := S.filter fun j => cladeSignature 𝒟 j = cladeSignature 𝒟 i
  have hB : Even B.card := ih 𝒟 hD (fun X hX Y hY => h𝒞 X (hsub hX) Y (hsub hY))
    (fun X hX => hE X (hsub hX)) i hi
  have hsplit (j : α) : cladeSignature 𝒞 j = cladeSignature 𝒞 i ↔
      cladeSignature 𝒟 j = cladeSignature 𝒟 i ∧ (j ∈ A ↔ i ∈ A) := by
    rw [cladeSignature_eq_iff, cladeSignature_eq_iff]
    constructor
    · intro h
      exact ⟨fun X hX => h X (hsub hX), h A hA⟩
    · rintro ⟨h, he⟩ X hX
      by_cases hXA : X = A
      · subst X
        exact he
      · exact h X (mem_erase.mpr ⟨hXA, hX⟩)
  have hconstant (j k : α) (hj : j ∈ A) (hk : k ∈ A) :
      cladeSignature 𝒟 j = cladeSignature 𝒟 k := by
    apply (cladeSignature_eq_iff _ _ _).mpr
    intro X hX
    by_cases h : (A ∩ X).Nonempty
    · have hAX : A ⊆ X := (h𝒞 A hA X (hsub hX) h).resolve_right fun hs =>
        (mem_erase.mp hX).1 (eq_of_subset_of_card_le hs (hmin X (hsub hX)))
      exact iff_of_true (hAX hj) (hAX hk)
    · exact iff_of_false (fun hjX => h ⟨j, mem_inter.mpr ⟨hj,hjX⟩⟩)
        (fun hkX => h ⟨k, mem_inter.mpr ⟨hk,hkX⟩⟩)
  by_cases hiA : i ∈ A
  · have hEq : S.filter (fun j => cladeSignature 𝒞 j = cladeSignature 𝒞 i) = S ∩ A := by
      ext j
      simp only [mem_filter, hsplit, hiA, iff_true, mem_inter]
      exact and_congr_right fun _ => ⟨And.right, fun hj => ⟨hconstant j i hj hiA, hj⟩⟩
    rw [hEq]
    exact hE A hA
  · have hEq : S.filter (fun j => cladeSignature 𝒞 j = cladeSignature 𝒞 i) = B \ (B ∩ A) := by
      ext j
      simp [B, hsplit, hiA, and_assoc]
    have hev : Even (B ∩ A).card := by
      by_cases h : (B ∩ A).Nonempty
      · obtain ⟨j,hj⟩ := h
        obtain ⟨hjB, hjA⟩ := mem_inter.mp hj
        have hEq : B ∩ A = S ∩ A := by
          ext k
          simp only [mem_inter, B, mem_filter]
          constructor
          · exact fun h => ⟨h.1.1,h.2⟩
          · intro hk
            exact ⟨⟨hk.1, (hconstant k j hk.2 hjA).trans (mem_filter.mp hjB).2⟩, hk.2⟩
        rw [hEq]
        exact hE A hA
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp
    rw [hEq, card_sdiff_of_subset inter_subset_left]
    exact (Nat.even_sub (card_le_card inter_subset_left)).mpr ⟨fun _ => hev, fun _ => hB⟩

theorem even_card_of_even_fibers {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β)
    (h : ∀ i ∈ S, Even (S.filter (fun j => f j = f i)).card) :
    Even S.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := S.image f) (fun i hi => mem_image_of_mem f hi)]
  apply Finset.even_sum
  intro b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  exact h i hi

theorem even_inter_of_even_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S A : Finset α) (f : α → β)
    (h : ∀ i ∈ S, Even (S.filter (fun j => f j = f i)).card)
    (hs : ∀ {i j}, f j = f i → i ∈ A → j ∈ A) :
    Even (S ∩ A).card := by
  apply even_card_of_even_fibers (S ∩ A) f
  intro i hi
  have he : (S ∩ A).filter (fun j => f j = f i) = S.filter (fun j => f j = f i) := by
    ext j
    simp only [mem_filter, mem_inter]
    exact ⟨fun hj => ⟨hj.1.1, hj.2⟩, fun hj => ⟨⟨hj.1, hs hj.2 (mem_inter.mp hi).2⟩, hj.2⟩⟩
  rw [he]
  exact h i (mem_inter.mp hi).1

def oddFiberValues {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) : Finset β :=
  (S.image f).filter (fun b => Odd (S.filter (fun i => f i = b)).card)

theorem mem_oddFiberValues {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (b : β) :
    b ∈ oddFiberValues S f ↔ Odd (S.filter (fun i => f i = b)).card := by
  rw [oddFiberValues, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hn : (S.filter (fun i => f i = b)).Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at h
  obtain ⟨i, hi⟩ := hn
  exact mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

theorem oddFiberValues_comp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) :
    oddFiberValues S (g ∘ f) = oddFiberValues (oddFiberValues S f) g := by
  ext c
  rw [mem_oddFiberValues, mem_oddFiberValues]
  let T := (S.image f).filter (fun b => g b = c)
  have hmap : ∀ i ∈ S.filter (fun i => (g ∘ f) i = c), f i ∈ T := by
    intro i hi
    exact mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  rw [card_eq_sum_card_fiberwise hmap]
  have hcounts (b : β) (hb : b ∈ T) :
      ((S.filter (fun i => (g ∘ f) i = c)).filter (fun i => f i = b)).card =
      (S.filter (fun i => f i = b)).card := by
    congr 1
    ext i
    simp only [mem_filter, Function.comp_apply]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
      ⟨⟨h.1, (congrArg g h.2).trans (mem_filter.mp hb).2⟩, h.2⟩⟩
  rw [sum_congr rfl hcounts, odd_sum_iff_odd_card_odd]
  have he : T.filter (fun b => Odd (S.filter (fun i => f i = b)).card) =
      (oddFiberValues S f).filter (fun b => g b = c) := by
    ext b
    simp only [T, mem_filter, oddFiberValues]
    tauto
  rw [he]

theorem oddFiberValues_card_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) : (oddFiberValues S f).card ≤ S.card :=
  (card_filter_le _ _).trans card_image_le

theorem oddFiberValues_card_odd_iff {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) : Odd (oddFiberValues S f).card ↔ Odd S.card := by
  have he : S.card = ∑ b ∈ S.image f, (S.filter (fun i => f i = b)).card :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem f hi)
  rw [he, odd_sum_iff_odd_card_odd]
  rfl

theorem oddFiberValues_of_injective {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : Set.InjOn f S) : oddFiberValues S f = S.image f := by
  classical
  ext b
  rw [mem_oddFiberValues]
  constructor
  · intro hb
    exact (mem_filter.mp ((mem_oddFiberValues S f b).mpr hb)).1
  · intro hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    have he : S.filter (fun j => f j = f i) = {i} := by
      ext j
      simp only [mem_filter, mem_singleton]
      exact ⟨fun hj => hf hj.1 hi hj.2, fun hj => hj.symm ▸ ⟨hi,rfl⟩⟩
    simp [he]

theorem oddFiberValues_of_single_merge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (he : f i = f j)
    (hu : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a = f b → (a = i ∧ b = j) ∨ (a = j ∧ b = i)) :
    oddFiberValues S f = ((S.erase i).erase j).image f := by
  classical
  ext y
  rw [mem_oddFiberValues]
  by_cases hy : y = f i
  · subst y
    have hE : S.filter (fun k => f k = f i) = {i,j} := by
      ext k
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · intro hk
        by_cases hki : k = i
        · exact Or.inl hki
        · rcases hu k hk.1 i hi hki hk.2 with h|h
          · exact False.elim (hki h.1)
          · exact Or.inr h.1
      · rintro (rfl | rfl)
        · exact ⟨hi,rfl⟩
        · exact ⟨hj,he.symm⟩
    rw [hE, card_pair hij]
    have hn : ¬ Odd (2 : ℕ) := by decide
    simp only [hn, false_iff]
    intro hy
    obtain ⟨k,hk,hfk⟩ := mem_image.mp hy
    have hk' := mem_erase.mp (mem_erase.mp hk).2
    have hmem : k ∈ ({i,j} : Finset α) := hE ▸ mem_filter.mpr ⟨hk'.2,hfk⟩
    simp [hk'.1, (mem_erase.mp hk).1] at hmem
  · by_cases hm : y ∈ S.image f
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      have hki : k ≠ i := fun h => hy (congrArg f h)
      have hkj : k ≠ j := fun h => hy ((congrArg f h).trans he.symm)
      have hE : S.filter (fun l => f l = f k) = {k} := by
        ext l
        simp only [mem_filter, mem_singleton]
        constructor
        · intro hl
          by_contra hne
          rcases hu l hl.1 k hk hne hl.2 with h|h
          · exact hkj h.2
          · exact hki h.2
        · rintro rfl
          exact ⟨hk,rfl⟩
      rw [hE]
      simp only [card_singleton, odd_one, true_iff]
      exact mem_image.mpr ⟨k,mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,hk⟩⟩,rfl⟩
    · constructor
      · intro ho
        exact False.elim (hm (mem_filter.mp ((mem_oddFiberValues S f y).mpr ho)).1)
      · intro hm'
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hm'
        exact False.elim (hm (mem_image_of_mem f (mem_erase.mp (mem_erase.mp hk).2).2))

theorem oddFiberValues_card_of_single_merge {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (he : f i = f j)
    (hu : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a = f b → (a = i ∧ b = j) ∨ (a = j ∧ b = i)) :
    (oddFiberValues S f).card = S.card - 2 := by
  classical
  rw [oddFiberValues_of_single_merge S f hi hj hij he hu, card_image_of_injOn]
  · rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩), card_erase_of_mem hi]
    omega
  · intro a ha b hb hab
    by_contra hne
    have ha' := mem_erase.mp (mem_erase.mp ha).2
    have hb' := mem_erase.mp (mem_erase.mp hb).2
    rcases hu a ha'.2 b hb'.2 hne hab with h|h
    · exact ha'.1 h.1
    · exact hb'.1 h.2

end Rhone.Coalescent.FiniteLaminarParity
