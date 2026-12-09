/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Uniqueness
public import Rhone.Coalescent.MohleSagitov.XiGenerator.SingleFamilyConverse

/-! # The three two-pair destinations on four labels -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.Coalescent Function

local notation "Parts₄" => Finpartition (univ : Finset (Fin 4))

def xiTwoPairPartnerGroup (j : Fin 3) (a : Fin 4) : Bool :=
  decide (a = 0 ∨ a = j.succ)

def xiTwoPairTarget (j : Fin 3) : Parts₄ :=
  kerPartition (xiTwoPairPartnerGroup j)

private theorem xiTwoPairPartnerGroup_eq_swap (j : Fin 3) (a : Fin 4) :
    xiTwoPairPartnerGroup j a = xiTwoPairGroup (Equiv.swap (1 : Fin 4) j.succ a) := by
  fin_cases j <;> fin_cases a <;> decide

theorem xiTwoPairTarget_eq_restrictAlong (j : Fin 3) :
    xiTwoPairTarget j = restrictAlong (Equiv.swap (1 : Fin 4) j.succ) xiTwoPairPartition := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [xiTwoPairTarget, mem_part_kerPartition, restrictAlong,
    Finpartition.mem_part_ofSetoid_iff_rel]
  change xiTwoPairPartnerGroup j a = xiTwoPairPartnerGroup j b ↔
    xiTwoPairPartition.part (Equiv.swap (1 : Fin 4) j.succ a) =
      xiTwoPairPartition.part (Equiv.swap (1 : Fin 4) j.succ b)
  simp only [xiTwoPairPartnerGroup_eq_swap]
  rw [← xiTwoPairPartition.mem_part_iff_part_eq_part
    (mem_univ (Equiv.swap (1 : Fin 4) j.succ a)) (mem_univ (Equiv.swap (1 : Fin 4) j.succ b)),
    xiTwoPairPartition, mem_part_kerPartition]
  exact eq_comm

theorem xiTwoPairTarget_part_zero (j : Fin 3) :
    (xiTwoPairTarget j).part 0 = {0, j.succ} := by
  ext a
  rw [xiTwoPairTarget, mem_part_kerPartition]
  simp only [xiTwoPairPartnerGroup, true_or, decide_true, true_eq_decide_iff,
    mem_insert, mem_singleton]

theorem xiTwoPairTarget_injective : Injective xiTwoPairTarget := by
  intro j k he
  have h := congrArg (fun p : Parts₄ => p.part 0) he
  rw [xiTwoPairTarget_part_zero, xiTwoPairTarget_part_zero] at h
  have hj : j.succ ∈ ({0, k.succ} : Finset (Fin 4)) :=
    h ▸ mem_insert_of_mem (mem_singleton_self _)
  exact Fin.succ_injective _ (mem_singleton.1 ((mem_insert.1 hj).resolve_left (Fin.succ_ne_zero _)))

theorem xiTwoPairTarget_ne_bot (j : Fin 3) : xiTwoPairTarget j ≠ ⊥ := by
  rw [xiTwoPairTarget_eq_restrictAlong]
  intro he
  have hBot : restrictAlong (Equiv.swap (1 : Fin 4) j.succ) (⊥ : Parts₄) = ⊥ :=
    restrictAlong_bot (Equiv.swap (1 : Fin 4) j.succ).injective
  exact xiTwoPairPartition_ne_bot
    (restrictAlong_equiv_injective _ (he.trans hBot.symm))

theorem xiTwoPairTarget_Q (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (j : Fin 3) :
    (xiPartitionChain Ξ).Q (⊥ : Parts₄) (xiTwoPairTarget j) = xiTwoPairRate Ξ := by
  rw [xiTwoPairTarget_eq_restrictAlong, xiTwoPairRate]
  let e := Equiv.swap (1 : Fin 4) j.succ
  change (xiPartitionChain Ξ).Q (⊥ : Parts₄) (restrictAlong e xiTwoPairPartition) = _
  have h := xiPartitionChain_Q_restrictAlong_equiv Ξ e ⊥ xiTwoPairPartition
  rw [restrictAlong_bot e.injective] at h
  exact h.symm

private theorem xiTwoPairTarget_other_part (j : Fin 3) (a : Fin 4)
    (ha : a ∉ ({0, j.succ} : Finset (Fin 4))) :
    (xiTwoPairTarget j).part a = univ \ {0, j.succ} := by
  have h : ¬ (a = 0 ∨ a = j.succ) := by simpa using ha
  ext b
  rw [xiTwoPairTarget, mem_part_kerPartition]
  simp only [xiTwoPairPartnerGroup, h, decide_false, false_eq_decide_iff,
    mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]

private theorem pair_notMem_bot_of_card_two (s : Finset (Fin 4)) (hs : s.card = 2) :
    s ∉ (⊥ : Parts₄).parts := by
  intro h
  obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.1 h
  simp at hs

theorem mergeBlocks_bot_ne_xiTwoPairTarget {s : Finset (Finset (Fin 4))}
    (hs : s ∈ mergeSets (⊥ : Parts₄)) (j : Fin 3) : mergeBlocks ⊥ s ≠ xiTwoPairTarget j := by
  let a : Finset (Fin 4) := {0, j.succ}
  let b : Finset (Fin 4) := univ \ a
  have ha : a.card = 2 := card_pair (Ne.symm (Fin.succ_ne_zero _))
  have hb : b.card = 2 := by
    rw [card_sdiff_of_subset (subset_univ a), card_univ, Fintype.card_fin, ha]
  have ha' : a ∈ (xiTwoPairTarget j).parts := by
    rw [show a = (xiTwoPairTarget j).part 0 from (xiTwoPairTarget_part_zero j).symm]
    exact (xiTwoPairTarget j).part_mem.2 (mem_univ _)
  obtain ⟨c, hc⟩ := card_pos.1 (show 0 < b.card by omega)
  have hb' : b ∈ (xiTwoPairTarget j).parts := by
    have hc' : c ∉ a := (mem_sdiff.1 hc).2
    rw [show b = (xiTwoPairTarget j).part c from
      (xiTwoPairTarget_other_part j c hc').symm]
    exact (xiTwoPairTarget j).part_mem.2 (mem_univ _)
  have hne : a ≠ b := by
    intro he
    have hz : (0 : Fin 4) ∈ a := mem_insert_self _ _
    exact (mem_sdiff.1 (he ▸ hz)).2 hz
  intro he
  have hparts := parts_mergeBlocks (mem_mergeSets.1 hs).1
    (card_pos.1 (by have := (mem_mergeSets.1 hs).2; omega))
  rw [he] at hparts
  simp only [hparts, mem_insert] at ha' hb'
  obtain hl | hl := ha'
  · obtain hr | hr := hb'
    · exact hne (hl.trans hr.symm)
    · exact pair_notMem_bot_of_card_two b hb (sdiff_subset hr)
  · exact pair_notMem_bot_of_card_two a ha (sdiff_subset hl)

theorem lambdaPartitionQ_bot_xiTwoPairTarget (Λ : Measure ℝ) (j : Fin 3) :
    lambdaPartitionQ Λ (⊥ : Parts₄) (xiTwoPairTarget j) = 0 := by
  rw [lambdaPartitionQ, ite_eq_right (xiTwoPairTarget_ne_bot j), sub_zero]
  exact sum_eq_zero fun s hs => ite_eq_right (mergeBlocks_bot_ne_xiTwoPairTarget hs j)

end Rhone.Coalescent.ExchangeablePartition
