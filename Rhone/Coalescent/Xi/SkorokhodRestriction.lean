/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldProjectivity

/-! # Sample restriction of Xi Skorokhod path laws -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory
open Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open Rhone.Coalescent.ExchangeablePartition

private theorem xiPartitionChain_strict_rank (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (a b : Finpartition (univ : Finset γ)) (hne : a ≠ b)
    (hQ : (xiPartitionChain Ξ).Q a b ≠ 0) : a < b := by
  have hle : a ≤ b := by
    by_contra h
    exact hQ (xiPartitionChain_Q_zero_of_not_le Ξ a b h)
  exact lt_of_le_of_ne hle hne

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Source: schweinsberg2000, Thm. 2, eq. (11). -/
theorem map_xiPartitionChain_finiteJumpHoldPath_restrictAlong
    [MetricSpace (Finpartition (univ : Finset α))]
    [MetricSpace (Finpartition (univ : Finset β))] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [MeasurableSpace (D T (Finpartition (univ : Finset β)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset β)))]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (f : α → β)
    (π : Finpartition (univ : Finset β)) {k l : ℕ}
    (hk : Fintype.card (Finpartition (univ : Finset β)) ≤ k + 1)
    (hl : Fintype.card (Finpartition (univ : Finset α)) ≤ l + 1) :
    (((xiPartitionChain (α := β) Ξ).jumpHoldLaw π).map
      ((xiPartitionChain (α := β) Ξ).finiteJumpHoldPath (k := k) hT id)).map
      (skorokhodStateMap (continuous_of_discreteTopology : Continuous (restrictAlong f))) =
        ((xiPartitionChain (α := α) Ξ).jumpHoldLaw (restrictAlong f π)).map
          ((xiPartitionChain (α := α) Ξ).finiteJumpHoldPath (k := l) hT id) := by
  exact (xiPartitionChain_lumps_restrictAlong Ξ f).map_finiteJumpHoldPath_of_strict_ranks hT
    id id (xiPartitionChain_strict_rank Ξ) (xiPartitionChain_strict_rank Ξ) π hk hl

end Rhone.Coalescent
