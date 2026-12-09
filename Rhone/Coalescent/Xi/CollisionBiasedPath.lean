/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.CollisionBiasedStability
public import Rhone.MarkovChain.JumpProcesses.CoupledPathTV
public import Rhone.Probability.ProbabilityTotalVariationMixture

/-! # Compact Xi path approximation by the collision-weighted Lambda measure -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.Probability Finset
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "State" => Finpartition (univ : Finset α)

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiCollisionBiasedLambda_path_eventTV_le [MetricSpace State]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T State)] [BorelSpace (D T State)]
    [MeasurableSpace (D T (State × State))] [BorelSpace (D T (State × State))]
    (π : State) :
    eventTV ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T State))
      ((lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).pathProbabilityMeasure π hT :
        Measure (D T State)) ≤
          ENNReal.ofReal (1 - Real.exp (-
            ((Fintype.card State : ℝ) * ((Fintype.card α : ℝ) + 1) ^ Fintype.card α *
              xiTwoPairRate Ξ) * T)) := by
  exact RateChain.path_eventTV_le_of_offdiag _ _ π hT
    (by positivity [xiTwoPairRate_nonneg Ξ]) (xiCollisionBiasedLambda_Q_offdiag_row_bound Ξ)

theorem xiCollisionBiasedLambda_path_eventTV_le_initial [MetricSpace State]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T State)] [BorelSpace (D T State)]
    [MeasurableSpace (D T (State × State))] [BorelSpace (D T (State × State))]
    (w : PMF State) :
    eventTV
      (∑ π, w π • ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T State)))
      (∑ π, w π •
        ((lambdaPartitionChain α (xiCollisionBiasedLambda Ξ)).pathProbabilityMeasure π hT :
          Measure (D T State))) ≤
        ENNReal.ofReal (1 - Real.exp (-
          ((Fintype.card State : ℝ) * ((Fintype.card α : ℝ) + 1) ^ Fintype.card α *
            xiTwoPairRate Ξ) * T)) := by
  let δ := (Fintype.card State : ℝ) * ((Fintype.card α : ℝ) + 1) ^ Fintype.card α * xiTwoPairRate Ξ
  have hδ : 0 ≤ δ := by positivity [xiTwoPairRate_nonneg Ξ]
  have hε : 0 ≤ 1 - Real.exp (-δ * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hT.le))
  exact eventTV_finiteMixture_le w _ _ hε
    (fun π => xiCollisionBiasedLambda_path_eventTV_le Ξ hT π)

end Rhone.Coalescent.ExchangeablePartition
