/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.LeafProbe
public import Rhone.Coalescent.MohleSagitov.CentralCriterion

/-! # Paintbox probabilities of a merger as parent-profile laws on representatives -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

section Reduction

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def blockRep (π : Finpartition (univ : Finset α)) (B : {B // B ∈ π.parts}) : α :=
  Classical.choose (π.nonempty_of_mem_parts B.2)

theorem blockRep_mem (π : Finpartition (univ : Finset α)) (B : {B // B ∈ π.parts}) :
    blockRep π B ∈ B.1 := Classical.choose_spec (π.nonempty_of_mem_parts B.2)

theorem blockOf_blockRep (π : Finpartition (univ : Finset α)) (B : {B // B ∈ π.parts}) :
    blockOf π (blockRep π B) = B := by
  apply Subtype.ext
  exact π.part_eq_of_mem B.2 (blockRep_mem π B)

theorem restrictAlong_blockRep_bot (π : Finpartition (univ : Finset α)) :
    restrictAlong (blockRep π) π = (⊥ : Finpartition (univ : Finset {B // B ∈ π.parts})) := by
  apply partition_eq_of_rel
  intro B1 B2
  rw [restrictAlong_part_eq_iff, part_bot, part_bot, Finset.singleton_inj]
  have h1 := congrArg Subtype.val (blockOf_blockRep π B1)
  have h2 := congrArg Subtype.val (blockOf_blockRep π B2)
  simp only [blockOf] at h1 h2
  rw [h1, h2]
  exact Subtype.ext_iff.symm

theorem part_eq_iff_blockRep {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (a b : α) :
    σ.part a = σ.part b ↔
      σ.part (blockRep π (blockOf π a)) = σ.part (blockRep π (blockOf π b)) := by
  have key : ∀ c : α, σ.part (blockRep π (blockOf π c)) = σ.part c := by
    intro c
    have h := refinementBlockMap_blockOf hπσ (blockRep π (blockOf π c))
    rw [blockOf_blockRep] at h
    have h2 := refinementBlockMap_blockOf hπσ c
    have := h.symm.trans h2
    have := congrArg Subtype.val this
    simp only [blockOf] at this
    exact this
  rw [key, key]

theorem eq_of_restrict_blockRep {π σ σ' : Finpartition (univ : Finset α)} (h : π ≤ σ)
    (h' : π ≤ σ')
    (hr : restrictAlong (blockRep π) σ = restrictAlong (blockRep π) σ') : σ = σ' := by
  apply partition_eq_of_rel
  intro a b
  rw [part_eq_iff_blockRep h, part_eq_iff_blockRep h',
    ← restrictAlong_part_eq_iff (blockRep π) σ (blockOf π a) (blockOf π b),
    ← restrictAlong_part_eq_iff (blockRep π) σ' (blockOf π a) (blockOf π b), hr]

theorem restrictAlong_blockRep_ker {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) :
    restrictAlong (blockRep π) σ = kerPartition (ancestralBlockParentMap hπσ) := by
  apply partition_eq_of_rel
  intro B1 B2
  rw [restrictAlong_part_eq_iff, ker_part_eq_iff]
  have e1 : refinementBlockMap hπσ B1 = blockOf σ (blockRep π B1) := by
    have := refinementBlockMap_blockOf hπσ (blockRep π B1)
    rwa [blockOf_blockRep] at this
  have e2 : refinementBlockMap hπσ B2 = blockOf σ (blockRep π B2) := by
    have := refinementBlockMap_blockOf hπσ (blockRep π B2)
    rwa [blockOf_blockRep] at this
  unfold ancestralBlockParentMap
  rw [Fin.val_inj, (σ.parts.equivFin).apply_eq_iff_eq, e1, e2]
  simp only [blockOf]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiPaintboxLaw_toReal_eq_xiLaw (p : RankedMass) {π σ : Finpartition (univ : Finset α)}
    (hπσ : π ≤ σ) :
    (xiPaintboxLaw p π {σ}).toReal = xiLaw p (ancestralBlockParentMap hπσ) := by
  classical
  have hfib := xiPaintboxLaw_fiber_toReal p (blockRep π) π
    (kerPartition (ancestralBlockParentMap hπσ))
  rw [restrictAlong_blockRep_bot] at hfib
  rw [← restrictAlong_blockRep_ker hπσ] at hfib
  rw [restrictAlong_blockRep_ker hπσ] at hfib
  unfold xiLaw
  rw [← hfib]
  rw [Finset.sum_eq_single_of_mem σ (mem_filter.mpr ⟨mem_univ _, restrictAlong_blockRep_ker hπσ⟩)]
  intro σ' hσ' hne
  simp only [mem_filter, mem_univ, true_and] at hσ'
  by_cases hle : π ≤ σ'
  · exfalso
    apply hne
    apply eq_of_restrict_blockRep hle hπσ
    rw [hσ', restrictAlong_blockRep_ker hπσ]
  · rw [xiPaintboxLaw_singleton_zero_of_not_le p π σ' hle]
    simp

end Reduction

end Rhone.Coalescent.MohleSagitov.XiExpansion
