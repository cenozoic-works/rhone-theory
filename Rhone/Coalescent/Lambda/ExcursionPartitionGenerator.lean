/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.ExcursionLambdaRates
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.MohleSagitov.GeneratorLimits

/-! # The Kingman and excursion parts of the partition generator -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.MarkovChain
open scoped NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def excursionPartitionEntry (ν : Measure ℝ)
    (π σ : Finpartition (univ : Finset α)) : ℝ :=
  ∑ s ∈ mergeSets π, if mergeBlocks π s = σ then
    ∫ x, x ^ s.card * (1 - x) ^ (π.parts.card - s.card) ∂ν else 0

theorem lambdaPartitionQ_excursion_offDiag (η : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 1) {π σ : Finpartition (univ : Finset α)} (h : π ≠ σ) :
    lambdaPartitionQ (excursionLambda η ν) π σ =
      (η : ℝ) * partitionQ π σ + excursionPartitionEntry ν π σ := by
  rw [lambdaPartitionQ, ite_eq_right h.symm, sub_zero]
  have hsplit : ∀ s ∈ mergeSets π,
      (if mergeBlocks π s = σ then lambdaRate (excursionLambda η ν) π.parts.card s.card else 0) =
        (η : ℝ) * ((if mergeBlocks π s = σ then (1 : ℝ) else 0) *
          lambdaRate (Measure.dirac 0) π.parts.card s.card) +
        if mergeBlocks π s = σ then
          ∫ x, x ^ s.card * (1 - x) ^ (π.parts.card - s.card) ∂ν else 0 := by
    intro s hs
    by_cases hm : mergeBlocks π s = σ
    · simp only [ite_eq_left hm, one_mul]
      have hk := (mem_mergeSets.1 hs).2
      rw [lambdaRate_excursionLambda_of_ae_mem η ν hν hk]
      by_cases ht : s.card = 2
      · simp [ht, lambdaRate_dirac_zero_two]
      · simp [ht, lambdaRate_dirac_zero_of_three_le _ (by omega : 3 ≤ s.card)]
    · simp [hm]
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum,
    sum_mergeSets_dirac_zero π (fun s => if mergeBlocks π s = σ then (1 : ℝ) else 0)]
  congr 2
  simp [partitionQ_eq_sum, h.symm]

theorem lambdaPartitionQ_excursion_offDiagonalCompletion (η : ℝ≥0)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 1) :
    (lambdaPartitionQ (excursionLambda η ν) :
      Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ) =
    MohleSagitov.offDiagonalCompletion
      (fun π σ => (η : ℝ) * partitionQ π σ + excursionPartitionEntry ν π σ) := by
  ext π σ
  by_cases h : π = σ
  · subst σ
    simp only [MohleSagitov.offDiagonalCompletion, ite_true]
    have hs := (lambdaPartitionChain α (excursionLambda η ν)).row_sum π
    change ∑ τ, lambdaPartitionQ (excursionLambda η ν) π τ = 0 at hs
    rw [← Finset.add_sum_erase univ _ (mem_univ π)] at hs
    have he : (∑ τ ∈ univ.erase π, lambdaPartitionQ (excursionLambda η ν) π τ) =
        ∑ τ ∈ univ.erase π, ((η : ℝ) * partitionQ π τ + excursionPartitionEntry ν π τ) := by
      apply sum_congr rfl
      intro τ hτ
      exact lambdaPartitionQ_excursion_offDiag η ν hν (ne_of_mem_erase hτ).symm
    linarith
  · simp only [MohleSagitov.offDiagonalCompletion, ite_eq_right h]
    exact lambdaPartitionQ_excursion_offDiag η ν hν h

end Rhone.Coalescent
