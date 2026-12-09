/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CollisionBiasedStability
public import Rhone.Coalescent.MohleSagitov.XiGenerator.BridgeBounded

/-! # Exact collision-weighted Lambda agreement through three labels -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.Coalescent Rhone.MarkovChain
open Rhone.Coalescent.MohleSagitov Rhone.Coalescent.MohleSagitov.XiExpansion

private theorem support_card_eq_one_of_profileSize_le_three
    (k : ℕ →₀ ℕ) (hk : ∀ i, k i ≠ 1) (hh : ∃ i, 2 ≤ k i) (hs : profileSize k ≤ 3) :
    k.support.card = 1 := by
  classical
  obtain ⟨a, ha⟩ := hh
  have hp : 0 < k.support.card :=
    card_pos.2 ⟨a, Finsupp.mem_support_iff.2 (by omega)⟩
  by_contra h
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < k.support.card)
  have hni : k i ≠ 0 := Finsupp.mem_support_iff.1 hi
  have hnj : k j ≠ 0 := Finsupp.mem_support_iff.1 hj
  have hsum : k i + k j ≤ profileSize k := by
    unfold profileSize Finsupp.sum
    rw [← sum_pair hij]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    exact ha.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)
  have := hk i
  have := hk j
  omega

theorem xiPartitionChain_Q_eq_collisionBiasedLambda_of_card_le_three
    {α : Type} [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ 3)
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    (xiPartitionChain (α := α) Ξ).Q = (lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).Q := by
  classical
  let Λ := xiCollisionBiasedLambda Ξ
  have hΛ : (xiPartitionChain (α := α) (lambdaRankedMeasure Λ)).Q =
      (lambdaPartitionChain α Λ).Q := xiPartitionChain_lambdaRankedMeasure_Q Λ
  change (xiPartitionChain Ξ).Q = (lambdaPartitionChain α Λ).Q
  rw [← hΛ]
  have hoff (π σ : Finpartition (univ : Finset α)) (hne : π ≠ σ) :
      (xiPartitionChain Ξ).Q π σ = (xiPartitionChain (lambdaRankedMeasure Λ)).Q π σ := by
    by_cases hle : π ≤ σ
    · rw [xiPartitionChain_Q_eq_expansion Ξ hle hne,
        xiPartitionChain_Q_eq_expansion (lambdaRankedMeasure Λ) hle hne, xiExpansion, xiExpansion]
      apply expansionWith_congr_size 3 _ _ _ _ _ le_rfl
        (ancestralMergerProfile_nontrivial hle hne)
        ((profileSize_ancestralMergerProfile_le hle).trans hα)
      intro k hk hh hs
      have hn (i : ℕ) : k i ≠ 1 := by
        intro he
        have hp := card_pos.2 ⟨i, (mem_profileSingletons k i).2 he⟩
        omega
      obtain ⟨i, hi, he⟩ :=
        Finsupp.card_support_eq_one.1 (support_card_eq_one_of_profileSize_le_three k hn hh hs)
      obtain ⟨j, hj⟩ : ∃ j, k i = j + 2 := ⟨k i - 2, by have := hn i; omega⟩
      rw [he, hj, xiCentralLeaf_lambdaRankedMeasure_single_eq_lambdaRate]
      exact (lambdaRate_collisionBiased_eq_xiCentralLeaf Ξ i j).symm
    · rw [xiPartitionChain_Q_zero_of_not_le Ξ π σ hle,
        xiPartitionChain_Q_zero_of_not_le (lambdaRankedMeasure Λ) π σ hle]
  ext π σ
  by_cases h : π = σ
  · subst σ
    have hq : (xiPartitionChain Ξ).rate π = (xiPartitionChain (lambdaRankedMeasure Λ)).rate π := by
      rw [RateChain.rate_eq_sum, RateChain.rate_eq_sum]
      exact sum_congr rfl fun σ hσ => hoff π σ (ne_of_mem_erase hσ).symm
    exact neg_injective hq
  · exact hoff π σ h

end Rhone.Coalescent.ExchangeablePartition
