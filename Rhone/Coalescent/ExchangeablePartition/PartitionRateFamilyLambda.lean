/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyRegularization

/-! # Lambda coalescents instantiate the generic partition-family extension -/

@[expose] public section

namespace Rhone.Coalescent.PartitionRateFamily

open MeasureTheory MarkovChain Finset ExchangeablePartition
open scoped NNReal ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

noncomputable def ofLambda (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    PartitionRateFamily where
  chains n := lambdaPartitionChain (Fin n) Λ
  sampling e := lambdaPartitionChain_lumps_restrictAlong hΛ e

theorem ofLambda_coarsens (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    Coarsens (ofLambda Λ hΛ) := fun _ _ _ h => lambdaPartitionQ_eq_zero_of_not_le Λ _ _ h

theorem ofLambda_processLaw (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) :
    processLaw (ofLambda Λ hΛ) = infiniteLambdaProcessLaw hΛ := by
  apply infiniteLambdaProcessLaw_unique hΛ
  intro T n
  exact processLaw_finiteTimeSample (ofLambda Λ hΛ) T n

end Rhone.Coalescent.PartitionRateFamily
