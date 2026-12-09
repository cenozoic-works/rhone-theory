/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.TwoPairOccupancyCount
public import Rhone.Coalescent.MohleSagitov.XiGenerator.SingleFamilyConverse
public import Rhone.Coalescent.MohleSagitov.XiGenerator.GeneratorExpansion

/-! # Weighted simultaneous-merger rates from four-block restrictions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Function Rhone.Coalescent MohleSagitov.XiExpansion

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

noncomputable def xiOccupancyMap (π σ : Parts) (B : π.parts) : Finset α :=
  σ.part (blockRep π B)

noncomputable def xiSimultaneousOccupancy (π σ : Parts) : ℕ :=
  if σ ≠ π ∧ 2 ≤ Fintype.card (HeavyFamily (xiOccupancyMap π σ)) then
    Fintype.card (HeavyFamily (xiOccupancyMap π σ)) else 0

private theorem restrictAlong_blockRep_probe_bot (π : Parts) (f : Fin 4 ↪ π.parts) :
    restrictAlong (blockRep π ∘ f) π = ⊥ := by
  rw [restrictAlong_comp, restrictAlong_blockRep_bot]
  exact restrictAlong_bot f.injective

private theorem twoPair_partition_rel (i j : Fin 4) :
    xiTwoPairPartition.part i = xiTwoPairPartition.part j ↔
      xiTwoPairGroup i = xiTwoPairGroup j := by
  rw [← xiTwoPairPartition.mem_part_iff_part_eq_part (mem_univ i) (mem_univ j),
    xiTwoPairPartition, mem_part_kerPartition]
  exact eq_comm

theorem restrictAlong_blockRep_probe_eq_twoPair_iff (π σ : Parts) (f : Fin 4 ↪ π.parts) :
    restrictAlong (blockRep π ∘ f) σ = xiTwoPairPartition ↔
      xiOccupancyMap π σ (f 0) = xiOccupancyMap π σ (f 1) ∧
        xiOccupancyMap π σ (f 2) = xiOccupancyMap π σ (f 3) ∧
        xiOccupancyMap π σ (f 0) ≠ xiOccupancyMap π σ (f 2) := by
  let g := xiOccupancyMap π σ
  have he (i j : Fin 4) :
      (restrictAlong (blockRep π ∘ f) σ).part i = (restrictAlong (blockRep π ∘ f) σ).part j ↔
        g (f i) = g (f j) := restrictAlong_part_eq_iff _ _ _ _
  constructor
  · intro h
    have hp (i j : Fin 4) : g (f i) = g (f j) ↔ xiTwoPairGroup i = xiTwoPairGroup j := by
      rw [← he, h, twoPair_partition_rel]
    exact ⟨(hp 0 1).2 (by decide), (hp 2 3).2 (by decide), fun h => (by decide :
      xiTwoPairGroup 0 ≠ xiTwoPairGroup 2) ((hp 0 2).1 h)⟩
  · rintro ⟨h₁, h₂, hn⟩
    apply partition_eq_of_rel
    intro i j
    rw [he, twoPair_partition_rel]
    change g (f 0) = g (f 1) at h₁
    change g (f 2) = g (f 3) at h₂
    change g (f 0) ≠ g (f 2) at hn
    have hn' := hn.symm
    fin_cases i <;> fin_cases j <;> simp_all [xiTwoPairGroup]

theorem four_mul_xiSimultaneousOccupancy_le_card_probes (π σ : Parts) :
    4 * xiSimultaneousOccupancy π σ ≤
      ((univ : Finset (Fin 4 ↪ π.parts)).filter fun (f : Fin 4 ↪ π.parts) =>
        restrictAlong (blockRep π ∘ f) σ = xiTwoPairPartition).card := by
  classical
  by_cases h : σ ≠ π ∧ 2 ≤ Fintype.card (HeavyFamily (xiOccupancyMap π σ))
  · rw [xiSimultaneousOccupancy, ite_eq_left h]
    refine (four_mul_heavyFamily_le_twoPairOccupancyWitness _ h.2).trans_eq ?_
    unfold TwoPairOccupancyWitness
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext f
    simp only [mem_filter, mem_univ, true_and, restrictAlong_blockRep_probe_eq_twoPair_iff]
  · simp [xiSimultaneousOccupancy, h]

theorem xiSimultaneousOccupancyRate_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (π : Parts) :
    (∑ σ, (xiSimultaneousOccupancy π σ : ℝ) * (xiPartitionChain Ξ).Q π σ) ≤
      6 * ((π.parts.card).choose 4 : ℝ) * xiTwoPairRate Ξ := by
  classical
  let q (σ : Parts) := (xiPartitionChain Ξ).Q π σ
  let p (σ : Parts) (f : Fin 4 ↪ π.parts) : Prop :=
    restrictAlong (blockRep π ∘ f) σ = xiTwoPairPartition
  have hpoint (σ : Parts) :
      4 * ((xiSimultaneousOccupancy π σ : ℝ) * q σ) ≤
        ∑ f : Fin 4 ↪ π.parts, if p σ f then q σ else 0 := by
    by_cases hσ : σ = π
    · subst σ
      have hf (f : Fin 4 ↪ π.parts) : ¬p π f := by
        unfold p
        rw [restrictAlong_blockRep_probe_bot]
        exact xiTwoPairPartition_ne_bot.symm
      simp [xiSimultaneousOccupancy, hf]
    · rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ((xiPartitionChain Ξ).off_diag_nonneg _ _ (Ne.symm hσ))
      exact_mod_cast four_mul_xiSimultaneousOccupancy_le_card_probes π σ
  have hsum (f : Fin 4 ↪ π.parts) : (∑ σ with p σ f, q σ) = xiTwoPairRate Ξ := by
    have h := xiPartitionChain_lumps_restrictAlong Ξ (blockRep π ∘ f) π xiTwoPairPartition
    rw [restrictAlong_blockRep_probe_bot] at h
    exact h
  have hright : (∑ σ, ∑ f : Fin 4 ↪ π.parts, if p σ f then q σ else 0) =
      (Fintype.card (Fin 4 ↪ π.parts) : ℝ) * xiTwoPairRate Ξ := by
    rw [sum_comm]
    have h (f : Fin 4 ↪ π.parts) : (∑ σ, if p σ f then q σ else 0) = xiTwoPairRate Ξ := by
      rw [← sum_filter]
      exact hsum f
    simp only [h, sum_const, card_univ, nsmul_eq_mul]
  have hb := sum_le_sum (s := (univ : Finset Parts)) (fun σ _ => hpoint σ)
  rw [← mul_sum, hright] at hb
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hb
  norm_num at hb
  change _ ≤ 6 * ((π.parts.card).choose 4 : ℝ) * xiTwoPairRate Ξ
  have hc : (24 : ℝ) * ((π.parts.card).choose 4 : ℝ) * xiTwoPairRate Ξ =
      4 * (6 * ((π.parts.card).choose 4 : ℝ) * xiTwoPairRate Ξ) := by ring
  rw [hc] at hb
  exact le_of_mul_le_mul_left hb (by norm_num)

end Rhone.Coalescent.ExchangeablePartition
