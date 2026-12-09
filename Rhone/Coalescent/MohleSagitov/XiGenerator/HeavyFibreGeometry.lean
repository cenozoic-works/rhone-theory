/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.HeavyFibreIncidence

/-! # Recovering a coarsening and recognizing a single merger from occupied fibres -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Rhone.Coalescent MohleSagitov.XiExpansion

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem eq_or_common_heavyFibre {A G : Type*} [Fintype A] [DecidableEq A]
    [Fintype G] [DecidableEq G] (g : A → G) (a b : A) :
    g a = g b ↔ a = b ∨ ∃ s ∈ heavyFibreSets g, a ∈ s ∧ b ∈ s := by
  constructor
  · intro h
    by_cases he : a = b
    · exact Or.inl he
    · right
      have ha : a ∈ familyFibre g (g a) := mem_familyFibre.2 rfl
      have hb : b ∈ familyFibre g (g a) := mem_familyFibre.2 h.symm
      have hc : 2 ≤ (familyFibre g (g a)).card := one_lt_card.2 ⟨a, ha, b, hb, he⟩
      exact ⟨_, mem_heavyFibreSets.2 ⟨_, hc, rfl⟩, ha, hb⟩
  · rintro (rfl | ⟨s, hs, ha, hb⟩)
    · rfl
    · obtain ⟨c, _, rfl⟩ := mem_heavyFibreSets.1 hs
      exact (mem_familyFibre.1 ha).trans (mem_familyFibre.1 hb).symm

theorem eq_of_xiHeavyFibreSets_eq {π σ τ : Parts} (hσ : π ≤ σ) (hτ : π ≤ τ)
    (he : heavyFibreSets (xiOccupancyMap π σ) = heavyFibreSets (xiOccupancyMap π τ)) :
    σ = τ := by
  apply partition_eq_of_rel
  intro a b
  rw [part_eq_iff_blockRep hσ, part_eq_iff_blockRep hτ]
  change xiOccupancyMap π σ (blockOf π a) = xiOccupancyMap π σ (blockOf π b) ↔
    xiOccupancyMap π τ (blockOf π a) = xiOccupancyMap π τ (blockOf π b)
  exact (eq_or_common_heavyFibre _ _ _).trans
    (by rw [he]; exact (eq_or_common_heavyFibre _ _ _).symm)

theorem xiHeavyFibreSets_self (π : Parts) :
    heavyFibreSets (xiOccupancyMap π π) = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro s hs
  obtain ⟨c, hc, rfl⟩ := mem_heavyFibreSets.1 hs
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hc
  have he := (mem_familyFibre.1 ha).trans (mem_familyFibre.1 hb).symm
  change π.part (blockRep π a) = π.part (blockRep π b) at he
  have h₁ : π.part (blockRep π a) = a.val :=
    congrArg Subtype.val (blockOf_blockRep π a)
  have h₂ : π.part (blockRep π b) = b.val :=
    congrArg Subtype.val (blockOf_blockRep π b)
  rw [h₁, h₂] at he
  exact hab (Subtype.ext he)

private theorem heavyFibreSets_eq_singleton_of_rel {A G : Type*} [Fintype A] [DecidableEq A]
    [Fintype G] [DecidableEq G] (g : A → G) (s : Finset A) (hs : 2 ≤ s.card)
    (h : ∀ a b, g a = g b ↔ a = b ∨ (a ∈ s ∧ b ∈ s)) :
    heavyFibreSets g = {s} := by
  have hF (a : A) (ha : a ∈ s) : familyFibre g (g a) = s := by
    ext b
    rw [mem_familyFibre, h]
    exact ⟨fun he => he.elim (fun e => e.symm ▸ ha) And.left, fun hb => Or.inr ⟨hb, ha⟩⟩
  ext t
  constructor
  · intro ht
    obtain ⟨c, hc, rfl⟩ := mem_heavyFibreSets.1 ht
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hc
    have he := (mem_familyFibre.1 ha).trans (mem_familyFibre.1 hb).symm
    have ha' := ((h a b).1 he).resolve_left hab
    rw [mem_singleton, ← mem_familyFibre.1 ha]
    exact hF a ha'.1
  · intro ht
    have ht' : t = s := mem_singleton.1 ht
    subst t
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < s.card)
    exact mem_heavyFibreSets.2 ⟨g a, (hF a ha).symm ▸ hs, hF a ha⟩

theorem xiHeavyFibreSets_card_mergeBlocks (π : Parts) {s : Finset (Finset α)}
    (hs : s ∈ mergeSets π) :
    (heavyFibreSets (xiOccupancyMap π (mergeBlocks π s))).card = 1 := by
  classical
  let g := xiOccupancyMap π (mergeBlocks π s)
  let t : Finset π.parts := univ.filter (fun B : π.parts => B.val ∈ s)
  obtain ⟨hSub, hcard⟩ := mem_mergeSets.1 hs
  have hNonempty : s.Nonempty := card_pos.1 (by omega)
  have ht : 2 ≤ t.card := by
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 hcard
    let A' : π.parts := ⟨A, hSub hA⟩
    let B' : π.parts := ⟨B, hSub hB⟩
    exact one_lt_card.2 ⟨A', mem_filter.2 ⟨mem_univ _, hA⟩,
      B', mem_filter.2 ⟨mem_univ _, hB⟩, fun e => hAB (congrArg Subtype.val e)⟩
  have h (B C : π.parts) : g B = g C ↔ B = C ∨ (B ∈ t ∧ C ∈ t) := by
    let σ := mergeBlocks π s
    change σ.part (blockRep π B) = σ.part (blockRep π C) ↔ _
    rw [← σ.mem_part_iff_part_eq_part (mem_univ (blockRep π B)) (mem_univ (blockRep π C)),
      show σ = mergeBlocks π s from rfl, mem_part_mergeBlocks hSub hNonempty]
    have hB : π.part (blockRep π B) = B.val :=
      congrArg Subtype.val (blockOf_blockRep π B)
    have hC : π.part (blockRep π C) = C.val :=
      congrArg Subtype.val (blockOf_blockRep π C)
    rw [hB, hC]
    simp only [t, mem_filter, mem_univ, true_and, Subtype.ext_iff]
    constructor
    · exact fun e => e.elim (fun hp => Or.inr ⟨hp.2, hp.1⟩) Or.inl
    · exact fun e => e.elim Or.inr (fun hp => Or.inl ⟨hp.2, hp.1⟩)
  rw [show (heavyFibreSets g).card = 1 from by
    rw [heavyFibreSets_eq_singleton_of_rel g t ht h, card_singleton]]

end Rhone.Coalescent.ExchangeablePartition
