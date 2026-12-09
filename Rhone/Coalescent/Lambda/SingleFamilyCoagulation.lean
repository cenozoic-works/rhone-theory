/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxCoagulation
public import Rhone.Coalescent.Xi.MultiBlockMergerRecognition

/-! # Coagulation when at most one colour is a family -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (π : Finpartition (univ : Finset α))

noncomputable def xiSingleFamilyBlockIndex (B : π.parts) : ℕ :=
  ((Fintype.equivFin π.parts) B).val

theorem xiSingleFamilyBlockIndex_injective :
    Function.Injective (xiSingleFamilyBlockIndex π) :=
  Fin.val_injective.comp (Fintype.equivFin π.parts).injective

noncomputable def xiSingleFamilyMarked (z : ℕ → ℕ) : Finset (Finset α) :=
  (π.parts.attach.filter fun B => z (xiSingleFamilyBlockIndex π B) = 1).image Subtype.val

theorem xiSingleFamilyMarked_subset (z : ℕ → ℕ) : xiSingleFamilyMarked π z ⊆ π.parts := by
  intro B hB
  obtain ⟨C, _, rfl⟩ := mem_image.mp hB
  exact C.property

theorem mem_xiSingleFamilyMarked (z : ℕ → ℕ) (B : π.parts) :
    B.val ∈ xiSingleFamilyMarked π z ↔ z (xiSingleFamilyBlockIndex π B) = 1 := by
  unfold xiSingleFamilyMarked
  constructor
  · intro h
    obtain ⟨C, hC, hEq⟩ := mem_image.mp h
    have hBC : C = B := Subtype.ext hEq
    have hWord := (mem_filter.mp hC).2
    exact hBC ▸ hWord
  · intro h
    exact mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, h⟩, rfl⟩

private noncomputable def blockTag (z : ℕ → ℕ) (B : π.parts) :
    Sum (Fin (Fintype.card π.parts)) ℕ :=
  xiColourTag (fun i => z i.val) ((Fintype.equivFin π.parts) B)

private theorem xiCoagulate_eq_blockTag (z : ℕ → ℕ) :
    xiCoagulate π z = kerPartition (fun a => blockTag π z (blockOf π a)) := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [xiCoagulate_mem_part_iff, mem_part_kerPartition]
  rfl

private theorem blockTag_eq_iff_of_binary (z : ℕ → ℕ) (hz : ∀ n, z n ≤ 1)
    (B C : π.parts) :
    blockTag π z B = blockTag π z C ↔
      B = C ∨ (B.val ∈ xiSingleFamilyMarked π z ∧ C.val ∈ xiSingleFamilyMarked π z) := by
  rw [blockTag, blockTag, xiColourTag_eq_iff, (Fintype.equivFin π.parts).injective.eq_iff,
    mem_xiSingleFamilyMarked, mem_xiSingleFamilyMarked]
  constructor
  · rintro (h | ⟨he, hp⟩)
    · exact Or.inl h
    · change z (xiSingleFamilyBlockIndex π B) = z (xiSingleFamilyBlockIndex π C) at he
      have hB : z (xiSingleFamilyBlockIndex π B) = 1 := le_antisymm (hz _) hp
      exact Or.inr ⟨hB, he.symm.trans hB⟩
  · rintro (h | ⟨hB, hC⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hB.trans hC.symm, hB.symm ▸ le_rfl⟩

theorem xiCoagulate_eq_merge_singleFamily_of_marked_card (z : ℕ → ℕ) (hz : ∀ n, z n ≤ 1)
    (hCard : 2 ≤ (xiSingleFamilyMarked π z).card) :
    xiCoagulate π z = mergeBlocks π (xiSingleFamilyMarked π z) := by
  rw [xiCoagulate_eq_blockTag]
  exact (kerPartition_blockOf_eq_mergeBlocks_iff (blockTag π z)
    (xiSingleFamilyMarked_subset π z) (card_pos.1 (by omega))).2
    (blockTag_eq_iff_of_binary π z hz)

theorem xiCoagulate_eq_self_of_singleFamily_marked_card_le_one (z : ℕ → ℕ)
    (hz : ∀ n, z n ≤ 1) (hCard : (xiSingleFamilyMarked π z).card ≤ 1) :
    xiCoagulate π z = π := by
  rw [xiCoagulate_eq_blockTag]
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [mem_part_kerPartition, blockTag_eq_iff_of_binary π z hz,
    π.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
  constructor
  · rintro (he | ⟨ha, hb⟩)
    · exact (congrArg Subtype.val he).symm
    · exact card_le_one.1 hCard _ hb _ ha
  · intro h
    exact Or.inl (Subtype.ext h.symm)

theorem xiCoagulate_eq_merge_singleFamily_iff (z : ℕ → ℕ) (hz : ∀ n, z n ≤ 1)
    {s : Finset (Finset α)} (hs : s ∈ mergeSets π) :
    xiCoagulate π z = mergeBlocks π s ↔
      ∀ B : π.parts, z (xiSingleFamilyBlockIndex π B) = if B.val ∈ s then 1 else 0 := by
  have hMarked :
      xiCoagulate π z = mergeBlocks π s ↔ xiSingleFamilyMarked π z = s := by
    by_cases hCard : 2 ≤ (xiSingleFamilyMarked π z).card
    · rw [xiCoagulate_eq_merge_singleFamily_of_marked_card π z hz hCard]
      exact ⟨mergeBlocks_injOn_mergeSets π
        (mem_mergeSets.2 ⟨xiSingleFamilyMarked_subset π z, hCard⟩) hs,
        congrArg (mergeBlocks π)⟩
    · rw [xiCoagulate_eq_self_of_singleFamily_marked_card_le_one π z hz (by omega)]
      constructor
      · intro h
        have hc := card_parts_mergeBlocks_add (mem_mergeSets.1 hs).1 (mem_mergeSets.1 hs).2
        rw [← h] at hc
        exact (show False by have := (mem_mergeSets.1 hs).2; omega).elim
      · intro h
        exact (hCard (h.symm ▸ (mem_mergeSets.1 hs).2)).elim
  rw [hMarked]
  constructor
  · intro h B
    by_cases hB : B.val ∈ s
    · rw [ite_eq_left hB]
      exact (mem_xiSingleFamilyMarked π z B).mp (h.symm ▸ hB)
    · rw [ite_eq_right hB]
      have hNe : z (xiSingleFamilyBlockIndex π B) ≠ 1 := fun he =>
        hB (h ▸ (mem_xiSingleFamilyMarked π z B).mpr he)
      have hLe := hz (xiSingleFamilyBlockIndex π B)
      omega
  · intro h
    ext B
    by_cases hB : B ∈ π.parts
    · let B' : π.parts := ⟨B, hB⟩
      change B'.val ∈ xiSingleFamilyMarked π z ↔ B'.val ∈ s
      rw [mem_xiSingleFamilyMarked, h B']
      split <;> simp_all
    · exact iff_of_false (fun hIn => hB (xiSingleFamilyMarked_subset π z hIn))
        (fun hIn => hB ((mem_mergeSets.1 hs).1 hIn))

theorem xiCoagulate_eq_self_or_singleFamily_merge (z : ℕ → ℕ) (hz : ∀ n, z n ≤ 1) :
    xiCoagulate π z = π ∨ ∃ s ∈ mergeSets π, xiCoagulate π z = mergeBlocks π s := by
  by_cases hCard : 2 ≤ (xiSingleFamilyMarked π z).card
  · exact Or.inr ⟨_, mem_mergeSets.2 ⟨xiSingleFamilyMarked_subset π z, hCard⟩,
      xiCoagulate_eq_merge_singleFamily_of_marked_card π z hz hCard⟩
  · exact Or.inl (xiCoagulate_eq_self_of_singleFamily_marked_card_le_one π z hz (by omega))

end Rhone.Coalescent.ExchangeablePartition
