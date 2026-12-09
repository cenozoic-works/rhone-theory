/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Generator
public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.MarkovChain.JumpProcesses.CoupledPathTV
public import Rhone.MarkovChain.RateScale

/-! # Finite generators for a mixture of Kingman and star mergers -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.Coalescent Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal NNReal

noncomputable def kingmanStarLambda (c e : ℝ≥0) : Measure ℝ :=
  c • Measure.dirac 0 + e • Measure.dirac 1

instance (c e : ℝ≥0) : IsFiniteMeasure (kingmanStarLambda c e) := by
  unfold kingmanStarLambda
  infer_instance

noncomputable def kingmanStarXi (c e : ℝ≥0) : Measure RankedMass :=
  lambdaRankedMeasure (kingmanStarLambda c e)

instance (c e : ℝ≥0) : IsFiniteMeasure (kingmanStarXi c e) := by
  unfold kingmanStarXi
  infer_instance

private theorem lambdaRate_kingmanStarLambda (c e : ℝ≥0) (b k : ℕ) :
    lambdaRate (kingmanStarLambda c e) b k =
      (c : ℝ) * lambdaRate (Measure.dirac 0) b k +
        (e : ℝ) * lambdaRate (Measure.dirac 1) b k := by
  have h (a : ℝ≥0) (x : ℝ) : (a • Measure.dirac x) (Set.Icc 0 1) ≠ ∞ :=
    measure_ne_top _ _
  unfold lambdaRate kingmanStarLambda
  rw [Measure.restrict_add,
    integral_add_measure (integrableOn_lambdaIntegrand (h c 0) _ _)
      (integrableOn_lambdaIntegrand (h e 1) _ _),
    Measure.restrict_smul, Measure.restrict_smul, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  rfl

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem kingmanStarXi_Q_offdiag (c e : ℝ≥0) (π σ : Parts) (hσ : σ ≠ π) :
    (xiPartitionChain (kingmanStarXi c e)).Q π σ =
      (c : ℝ) * (partitionChain α).Q π σ + if σ = ⊤ then (e : ℝ) else 0 := by
  change (xiPartitionChain (lambdaRankedMeasure (kingmanStarLambda c e))).Q π σ = _
  rw [xiPartitionChain_lambdaRankedMeasure_Q, lambdaPartitionChain_Q]
  have hterm (s : Finset (Finset α)) :
      (if mergeBlocks π s = σ then lambdaRate (kingmanStarLambda c e) π.parts.card s.card
        else 0) =
      (c : ℝ) * (if mergeBlocks π s = σ then lambdaRate (Measure.dirac 0) π.parts.card s.card
        else 0) +
      (e : ℝ) * (if mergeBlocks π s = σ then lambdaRate (Measure.dirac 1) π.parts.card s.card
        else 0) := by
    split_ifs
    · exact lambdaRate_kingmanStarLambda _ _ _ _
    · simp
  have hq : lambdaPartitionQ (kingmanStarLambda c e) π σ =
      (c : ℝ) * lambdaPartitionQ (Measure.dirac 0) π σ +
        (e : ℝ) * lambdaPartitionQ (Measure.dirac 1) π σ := by
    simp only [lambdaPartitionQ, ite_eq_right hσ, sub_zero, hterm, sum_add_distrib, mul_sum]
  rw [hq, lambdaPartitionQ_dirac_zero, ← partitionChain_Q, lambdaPartitionQ_dirac_one,
    ite_eq_right (Ne.symm hσ), sub_zero, mul_ite, mul_one, mul_zero]

theorem kingmanStarXi_offdiag_abs_sum_le (c e : ℝ≥0) (hc : 0 < (c : ℝ)) (π : Parts) :
    (∑ σ ∈ univ.erase π, |(xiPartitionChain (kingmanStarXi c e)).Q π σ -
      ((partitionChain α).scaled c hc).Q π σ|) ≤ (e : ℝ) := by
  have hTerm (σ : Parts) (hσ : σ ∈ univ.erase π) :
      |(xiPartitionChain (kingmanStarXi c e)).Q π σ -
        ((partitionChain α).scaled c hc).Q π σ| = if σ = ⊤ then (e : ℝ) else 0 := by
    rw [kingmanStarXi_Q_offdiag c e π σ (ne_of_mem_erase hσ)]
    change |(c : ℝ) * (partitionChain α).Q π σ + _ - (c : ℝ) * (partitionChain α).Q π σ| = _
    rw [add_sub_cancel_left]
    split_ifs <;> simp
  rw [sum_congr rfl hTerm, sum_ite_eq']
  split_ifs
  · rfl
  · exact e.coe_nonneg

theorem kingmanStarXi_zero_Q (c : ℝ≥0) (hc : 0 < (c : ℝ)) :
    (xiPartitionChain (α := α) (kingmanStarXi c 0)).Q = ((partitionChain α).scaled c hc).Q := by
  let A := xiPartitionChain (α := α) (kingmanStarXi c 0)
  let B := (partitionChain α).scaled c hc
  have he (π σ : Parts) (hσ : σ ≠ π) : A.Q π σ = B.Q π σ := by
    change (xiPartitionChain (kingmanStarXi c 0)).Q π σ = _
    rw [kingmanStarXi_Q_offdiag c 0 π σ hσ]
    simp [B, RateChain.scaled]
  funext π σ
  by_cases hs : σ = π
  · subst σ
    have h := A.rate_eq_sum π
    rw [sum_congr rfl (fun j hj => he π j (ne_of_mem_erase hj)), ← B.rate_eq_sum] at h
    exact neg_injective h
  · exact he π σ hs

theorem kingmanStarXi_univ (c e : ℝ≥0) : kingmanStarXi c e Set.univ = (c + e : ℝ≥0) := by
  change lambdaRankedMeasure (kingmanStarLambda c e) Set.univ = _
  rw [lambdaRankedMeasure_univ]
  simp [kingmanStarLambda]

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem kingmanStarXi_path_eventTV_le [MetricSpace Parts] (c e : ℝ≥0)
    (hc : 0 < (c : ℝ)) (π : Parts) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)]
    [MeasurableSpace (D T (Parts × Parts))] [BorelSpace (D T (Parts × Parts))] :
    Probability.eventTV
      ((xiPartitionChain (kingmanStarXi c e)).pathProbabilityMeasure π hT).toMeasure
      (((partitionChain α).scaled c hc).pathProbabilityMeasure π hT).toMeasure ≤
        ENNReal.ofReal (1 - Real.exp (-(e : ℝ) * T)) :=
  RateChain.path_eventTV_le_of_offdiag _ _ π hT e.coe_nonneg
    (kingmanStarXi_offdiag_abs_sum_le c e hc)

end Rhone.Coalescent.ExchangeablePartition
