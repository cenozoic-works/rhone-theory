/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Generator
public import Rhone.Coalescent.Xi.InfiniteCoalescent
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyLambda

/-! # The infinite Lambda process as a single-family Xi process -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Rhone.MarkovChain
open scoped NNReal ENNReal

theorem xiPartitionChain_lambdaRankedMeasure_eq_of_finite_on_interval
    {α : Type*} [Fintype α] [DecidableEq α] (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ∞) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
    xiPartitionChain (α := α) (lambdaRankedMeasure Λ) = lambdaPartitionChain α Λ := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
  have h := xiPartitionChain_lambdaRankedMeasure_Q_of_finite_on_interval (α := α) Λ hΛ
  generalize hA : xiPartitionChain (α := α) (lambdaRankedMeasure Λ) = A at h ⊢
  generalize hB : lambdaPartitionChain α Λ = B at h ⊢
  cases A
  cases B
  cases h
  rfl

theorem xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ∞) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
    xiPartitionFamily (lambdaRankedMeasure Λ) = PartitionRateFamily.ofLambda Λ hΛ := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
  have h : (xiPartitionFamily (lambdaRankedMeasure Λ)).chains =
      (PartitionRateFamily.ofLambda Λ hΛ).chains := by
    funext n
    exact xiPartitionChain_lambdaRankedMeasure_eq_of_finite_on_interval Λ hΛ
  generalize hA : xiPartitionFamily (lambdaRankedMeasure Λ) = A at h ⊢
  generalize hB : PartitionRateFamily.ofLambda Λ hΛ = B at h ⊢
  cases A
  cases B
  cases h
  rfl

theorem xiProcessLaw_lambdaRankedMeasure (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ∞) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
    xiProcessLaw (lambdaRankedMeasure Λ) = infiniteLambdaProcessLaw hΛ := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
  rw [xiProcessLaw, xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda Λ hΛ,
    PartitionRateFamily.ofLambda_processLaw]

end Rhone.Coalescent.ExchangeablePartition
