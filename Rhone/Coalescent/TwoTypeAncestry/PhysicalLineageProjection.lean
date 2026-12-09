/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.PhysicalRosterModel

/-! # Project physical lineages to their partition and type flags -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory
open Rhone.Coalescent

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

theorem roster_false_of_zero (r : Fin N → Bool) (h : twoTypeRosterCountIndex r = 0)
    (i : Fin N) : r i = false := by
  have hz : twoTypeRosterCount r = 0 := congrArg Fin.val h
  cases hi : r i
  · rfl
  · have hpos : 0 < twoTypeRosterCount r := by
      unfold twoTypeRosterCount
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    omega

def projectPhysicalLineages (r : Fin N → Bool) (f : α → Fin N) : TwoTypeLineageState N α := by
  classical
  let π := kerPartition f
  let j := twoTypeRosterCountIndex r
  let H := π.parts.filter fun B => ∃ i ∈ B, r (f i) = true
  refine ⟨j, π, ⟨H, filter_subset _ _, ?_⟩⟩
  intro h
  ext B
  simp only [H, mem_filter, notMem_empty, iff_false]
  rintro ⟨_, i, _, hi⟩
  rw [roster_false_of_zero r h (f i)] at hi
  contradiction

@[simp] theorem projectPhysicalLineages_count (r : Fin N → Bool) (f : α → Fin N) :
    (projectPhysicalLineages r f).count = twoTypeRosterCountIndex r := rfl

@[simp] theorem projectPhysicalLineages_partition (r : Fin N → Bool) (f : α → Fin N) :
    (projectPhysicalLineages r f).partition = kerPartition f := rfl

theorem projectPhysicalLineages_highBlock_iff (r : Fin N → Bool) (f : α → Fin N) (i : α) :
    (projectPhysicalLineages r f).partition.part i ∈ (projectPhysicalLineages r f).highBlocks ↔
      r (f i) = true := by
  classical
  change (kerPartition f).part i ∈
    (kerPartition f).parts.filter (fun B => ∃ k ∈ B, r (f k) = true) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨_, k, hk, hr⟩
    have he := (mem_part_kerPartition f).1 hk
    rwa [he]
  · intro hi
    exact ⟨(kerPartition f).part_mem.2 (mem_univ i), i,
      (kerPartition f).mem_part (mem_univ i), hi⟩

private theorem lineageState_eq_of_parts {x y : TwoTypeLineageState N α}
    (hc : x.count = y.count) (hp : x.partition = y.partition) (ht : x.highBlocks = y.highBlocks) :
    x = y := by
  obtain ⟨j, π, H, hH⟩ := x
  obtain ⟨j', π', H', hH'⟩ := y
  change j = j' at hc
  change π = π' at hp
  change H = H' at ht
  subst j' π' H'
  rfl

theorem projectPhysicalLineages_update (r c : Fin N → Bool) (f : α → Fin N) (a : Fin N → Fin N)
    (e : {B // B ∈ (projectPhysicalLineages c f).partition.parts} ↪ Fin N)
    (he : ∀ i, e (blockOf (projectPhysicalLineages c f).partition i) = f i) :
    projectPhysicalLineages r (a ∘ f) =
      assignmentOutput (twoTypeRosterCountIndex r) (projectPhysicalLineages c f)
        (fun B => (rosterEnumeration r rfl).symm (a (e B))) := by
  let x := projectPhysicalLineages c f
  let y := assignmentOutput (twoTypeRosterCountIndex r) x
    (fun B => (rosterEnumeration r rfl).symm (a (e B)))
  have hy : y.partition = kerPartition (fun i => a (e (blockOf x.partition i))) :=
    physical_assignmentOutput_partition _ _ r rfl (fun B => a (e B))
  have hp : (projectPhysicalLineages r (a ∘ f)).partition = y.partition := by
    rw [projectPhysicalLineages_partition, hy]
    congr 1
    funext i
    rw [he]
    rfl
  change projectPhysicalLineages r (a ∘ f) = y
  refine lineageState_eq_of_parts (x := projectPhysicalLineages r (a ∘ f)) (y := y) rfl hp ?_
  ext B
  have hX : (projectPhysicalLineages r (a ∘ f)).highBlocks ⊆
      (projectPhysicalLineages r (a ∘ f)).partition.parts :=
    (projectPhysicalLineages r (a ∘ f)).2.2.property.1
  have hY : y.highBlocks ⊆ y.partition.parts := y.2.2.property.1
  by_cases hB : B ∈ y.partition.parts
  · obtain ⟨i, hi⟩ := y.partition.nonempty_of_mem_parts hB
    rw [← y.partition.part_eq_of_mem hB hi]
    conv_lhs => rw [← hp]
    rw [projectPhysicalLineages_highBlock_iff]
    have hYiff := physical_assignmentOutput_highBlock_iff
      (twoTypeRosterCountIndex r) x r rfl (fun B => a (e B)) i
    change y.partition.part i ∈ y.highBlocks ↔ r (a (e (blockOf x.partition i))) = true at hYiff
    have hel := he i
    change e (blockOf x.partition i) = f i at hel
    rw [hel] at hYiff
    exact hYiff.symm
  · exact iff_of_false (fun h => hB (hp ▸ hX h)) (fun h => hB (hY h))

end Rhone.MarkovChain.TwoTypeAugmented
