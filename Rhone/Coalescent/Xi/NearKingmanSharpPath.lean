/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.KingmanPairedResidual
public import Rhone.Coalescent.Xi.CollisionBiasedSharpBound
public import Rhone.Coalescent.Xi.CollisionBiasedSmallSample
public import Rhone.Coalescent.Xi.NearKingmanPath
public import Rhone.MarkovChain.JumpProcesses.PairedResidualTriangle

/-! # Sharp finite-sample Xi comparison with pair-rate matched Kingman -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Rhone.MarkovChain Rhone.Probability MeasureTheory Finset
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem xiCollisionBiasedLambda_real_Icc (Ξ : Measure RankedMass) :
    (xiCollisionBiasedLambda Ξ).real (Set.Icc 0 1) = Ξ.real Set.univ := by
  have h := measure_add_measure_compl (μ := xiCollisionBiasedLambda Ξ)
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
  rw [xiCollisionBiasedLambda_Icc_compl, add_zero, xiCollisionBiasedLambda_univ] at h
  exact congrArg ENNReal.toReal h

theorem lambdaRate_collisionBiased_three_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    lambdaRate (xiCollisionBiasedLambda Ξ) 3 3 = xiTripleMergerRate Ξ := by
  let π : Finpartition (univ : Finset (Fin 3)) := ⊥
  have hc : π.parts.card = 3 := by
    simp [π]
  have hs : π.parts ∈ mergeSets π := mem_mergeSets.2 ⟨Subset.rfl, by omega⟩
  have hm : mergeBlocks π π.parts = ⊤ := by
    apply eq_of_part_eq
    intro a
    rw [part_mergeBlocks Subset.rfl (card_pos.1 (by omega)), ite_eq_left
      (π.part_mem.2 (mem_univ a)), π.sup_parts]
    exact (mem_singleton.1 (Finpartition.parts_top_subset _
      ((⊤ : Finpartition (univ : Finset (Fin 3))).part_mem.2 (mem_univ a)))).symm
  have h := lambdaPartitionQ_mergeBlocks_of_mem_mergeSets (xiCollisionBiasedLambda Ξ) hs
  rw [hm, hc, ← lambdaPartitionChain_Q,
    ← xiPartitionChain_Q_eq_collisionBiasedLambda_of_card_le_three (by decide) Ξ] at h
  exact h.symm

theorem xiNearKingman_pairedResidualRate_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : Parts) : RateChain.pairedResidualRate (xiPartitionChain Ξ) (xiMatchedKingmanChain Ξ) π ≤
      3 * (π.parts.card.choose 3 : ℝ) * xiTripleMergerRate Ξ +
        6 * (π.parts.card.choose 4 : ℝ) * xiTwoPairRate Ξ := by
  let Λ := xiCollisionBiasedLambda Ξ
  let A := xiPartitionChain (α := α) Ξ
  let B := lambdaPartitionChain α Λ
  let K := xiMatchedKingmanChain (α := α) Ξ
  have hΞ := xiCollisionBiasedLambda_pairedResidualRate_le Ξ π
  have hK (σ : Parts) (hσ : σ ≠ π) :
      K.Q π σ = if σ ∈ merges π then Λ.real (Set.Icc 0 1) else 0 := by
    simp only [K, xiMatchedKingmanChain, partitionChain_Q, partitionQ,
      ite_eq_right hσ, sub_zero, mul_ite, mul_one, mul_zero, Λ, xiCollisionBiasedLambda_real_Icc]
  have hΛ := lambdaPartition_pairedResidualRate_le_of_binaryRow Λ (measure_ne_top _ _) K π hK
  rw [lambdaRate_collisionBiased_three_eq Ξ] at hΛ
  refine (RateChain.pairedResidualRate_triangle A B K π).trans ?_
  simpa only [add_comm] using add_le_add hΞ hΛ

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiNearKingman_path_eventTV_le_choose [MetricSpace Parts]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)]
    [MeasurableSpace (D T (Parts × Parts))] [BorelSpace (D T (Parts × Parts))]
    (π : Parts) :
    eventTV ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T Parts))
      ((xiMatchedKingmanChain Ξ).pathProbabilityMeasure π hT : Measure (D T Parts)) ≤
        ENNReal.ofReal (1 - Real.exp (-(3 * ((Fintype.card α).choose 3 : ℝ) *
          xiTripleMergerRate Ξ + 6 * ((Fintype.card α).choose 4 : ℝ) * xiTwoPairRate Ξ) * T)) := by
  have h3 : 0 ≤ xiTripleMergerRate Ξ := (xiPartitionChain Ξ).off_diag_nonneg
    ⊥ ⊤ xiTripleTop_ne_bot.symm
  have h4 := xiTwoPairRate_nonneg Ξ
  apply RateChain.path_eventTV_le_of_pairedResidualRate _ _ π hT (by positivity)
  intro σ
  apply (xiNearKingman_pairedResidualRate_le Ξ σ).trans
  gcongr <;> exact σ.card_parts_le_card.trans_eq card_univ

theorem xiNearKingman_path_eventTV_le_choose_initial [MetricSpace Parts]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)]
    [MeasurableSpace (D T (Parts × Parts))] [BorelSpace (D T (Parts × Parts))]
    (w : PMF Parts) :
    eventTV
      (∑ π, w π • ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T Parts)))
      (∑ π, w π • ((xiMatchedKingmanChain Ξ).pathProbabilityMeasure π hT :
        Measure (D T Parts))) ≤
        ENNReal.ofReal (1 - Real.exp (-(3 * ((Fintype.card α).choose 3 : ℝ) *
          xiTripleMergerRate Ξ + 6 * ((Fintype.card α).choose 4 : ℝ) * xiTwoPairRate Ξ) * T)) := by
  have h3 : 0 ≤ xiTripleMergerRate Ξ := (xiPartitionChain Ξ).off_diag_nonneg
    ⊥ ⊤ xiTripleTop_ne_bot.symm
  have h4 := xiTwoPairRate_nonneg Ξ
  have hδ : 0 ≤ 3 * ((Fintype.card α).choose 3 : ℝ) * xiTripleMergerRate Ξ +
      6 * ((Fintype.card α).choose 4 : ℝ) * xiTwoPairRate Ξ := by positivity
  apply eventTV_finiteMixture_le w _ _
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hT.le))
  · exact xiNearKingman_path_eventTV_le_choose Ξ hT

end Rhone.Coalescent.ExchangeablePartition
