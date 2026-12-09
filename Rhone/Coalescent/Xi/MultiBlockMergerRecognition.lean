/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.CanningsAncestral
public import Rhone.Coalescent.LambdaPartitionChain

/-! # Recognizing a single merger from an equality partition of assigned parents -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Function

variable {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [DecidableEq β]
  {π : Finpartition (univ : Finset α)}

theorem kerPartition_blockOf_eq_mergeBlocks_iff (g : {B // B ∈ π.parts} → β)
    {s : Finset (Finset α)} (hs : s ⊆ π.parts) (hne : s.Nonempty) :
    kerPartition (fun a => g (blockOf π a)) = mergeBlocks π s ↔
      ∀ x y, g x = g y ↔ x = y ∨ (x.val ∈ s ∧ y.val ∈ s) := by
  constructor
  · intro hg x y
    obtain ⟨a, _, hax⟩ := exists_blockOf_eq x
    obtain ⟨b, _, hby⟩ := exists_blockOf_eq y
    subst x
    subst y
    rw [← mem_part_kerPartition (fun c => g (blockOf π c)) (a := a) (b := b),
      hg, mem_part_mergeBlocks hs hne]
    change ((π.part a ∈ s ∧ π.part b ∈ s) ∨ π.part b = π.part a) ↔
      blockOf π a = blockOf π b ∨ (π.part a ∈ s ∧ π.part b ∈ s)
    exact ⟨fun h => h.elim Or.inr (fun he => Or.inl (Subtype.ext he.symm)),
      fun h => h.elim (fun he => Or.inr ((congrArg Subtype.val he).symm)) Or.inl⟩
  · intro h
    refine finpartition_eq_of_mem_part_iff fun a b => ?_
    rw [mem_part_kerPartition, h, mem_part_mergeBlocks hs hne]
    change blockOf π a = blockOf π b ∨ (π.part a ∈ s ∧ π.part b ∈ s) ↔
      (π.part a ∈ s ∧ π.part b ∈ s) ∨ π.part b = π.part a
    exact ⟨fun h => h.elim (fun he => Or.inr ((congrArg Subtype.val he).symm)) Or.inl,
      fun h => h.elim Or.inr (fun he => Or.inl (Subtype.ext he.symm))⟩

theorem parts_sdiff_mergeBlocks_of_two_le {s : Finset (Finset α)}
    (hs : s ⊆ π.parts) (hc : 2 ≤ s.card) :
    π.parts \ (mergeBlocks π s).parts = s := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  rw [parts_mergeBlocks hs hne]
  ext B
  by_cases hB : B ∈ π.parts
  · have hneq : B ≠ s.sup id := fun h => sup_notMem_parts_of_two_le hs hc (h ▸ hB)
    simp [hB, hneq]
  · have hnot : B ∉ s := fun h => hB (hs h)
    simp [hB, hnot]

theorem mergeBlocks_injOn_mergeSets (π : Finpartition (univ : Finset α)) :
    Set.InjOn (mergeBlocks π) (mergeSets π) := by
  intro s hs t ht hst
  obtain ⟨hs₀, hs₁⟩ := mem_mergeSets.1 hs
  obtain ⟨ht₀, ht₁⟩ := mem_mergeSets.1 ht
  rw [← parts_sdiff_mergeBlocks_of_two_le hs₀ hs₁,
    ← parts_sdiff_mergeBlocks_of_two_le ht₀ ht₁, hst]

end Rhone.Coalescent
