/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.NearKingmanPath
public import Rhone.Probability.ProbabilityTotalVariationMixture

/-! # Compact Xi and Kingman path comparison from a common random partition -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.Probability Finset
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "State" => Finpartition (univ : Finset α)

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiNearKingman_path_eventTV_le_initial [MetricSpace State]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T State)] [BorelSpace (D T State)]
    [MeasurableSpace (D T (State × State))] [BorelSpace (D T (State × State))]
    (w : PMF State) :
    eventTV
      (∑ π, w π • ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T State)))
      (∑ π, w π •
        ((xiMatchedKingmanChain Ξ).pathProbabilityMeasure π hT : Measure (D T State))) ≤
        ENNReal.ofReal (1 - Real.exp (-
          ((1 + ((Fintype.card α).choose 2 : ℝ)) *
            ((Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
              (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ)) * T)) := by
  let δ := (1 + ((Fintype.card α).choose 2 : ℝ)) *
    ((Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ + (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ)
  have hδ : 0 ≤ δ := (sum_nonneg fun _ _ => abs_nonneg _).trans
    (xiNearKingman_offdiag_abs_sum_le Ξ (⊥ : State))
  have hε : 0 ≤ 1 - Real.exp (-δ * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hT.le))
  exact eventTV_finiteMixture_le w _ _ hε
    (fun π => xiNearKingman_path_eventTV_le Ξ hT π)

end Rhone.Coalescent.ExchangeablePartition
