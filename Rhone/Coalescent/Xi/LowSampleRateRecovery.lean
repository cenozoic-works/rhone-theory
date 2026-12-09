/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PartitionGenerator
public import Rhone.MarkovChain.JumpProcesses.JumpRateRecovery

/-! # Recovering all low-sample Xi rates from compact stopped path observations -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Finset Rhone.MarkovChain Rhone.Probability
open Rhone.MarkovChain.External.RandomTrees.Skorokhod

local notation "Parts" n => Finpartition (univ : Finset (Fin n))

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem rate_bot_le_six_mul_of_card_le_four {n : ℕ} (hn : n ≤ 4)
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {M : ℝ} (hM : Ξ.real Set.univ ≤ M) :
    (xiPartitionChain Ξ).rate (⊥ : Parts n) ≤ 6 * M := by
  have hCard : (⊥ : Parts n).parts.card = n := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  have h := xiPartitionChain_rate_bound Ξ (⊥ : Parts n)
  rw [hCard] at h
  have hchoose : (n.choose 2 : ℝ) ≤ 6 := by
    have hn' : n.choose 2 ≤ 6 := (Nat.choose_mono 2 hn).trans (by decide)
    exact_mod_cast hn'
  exact h.trans (mul_le_mul hchoose hM measureReal_nonneg (by norm_num))

theorem xiLowSample_generator_abs_sub_le_path_eventTV {n : ℕ} (hn : n ≤ 4)
    [MetricSpace (Parts n)] (Ξ Ξ' : Measure RankedMass) [IsFiniteMeasure Ξ] [IsFiniteMeasure Ξ']
    {M : ℝ} (hM : Ξ.real Set.univ ≤ M) (hM' : Ξ'.real Set.univ ≤ M)
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T (Parts n))] [BorelSpace (D T (Parts n))]
    (y : Parts n) (hy : y ≠ ⊥) :
    (T * Real.exp (-(6 * M * T))) ^ 2 *
        |(xiPartitionChain Ξ).Q (⊥ : Parts n) y - (xiPartitionChain Ξ').Q ⊥ y| ≤
      (T * Real.exp (-(6 * M * T)) + (6 * M) * (T ^ 2 / 2)) *
        (eventTV ((xiPartitionChain (α := Fin n) Ξ).pathProbabilityMeasure ⊥ hT :
          Measure (D T (Parts n)))
          ((xiPartitionChain (α := Fin n) Ξ').pathProbabilityMeasure ⊥ hT :
            Measure (D T (Parts n)))).toReal :=
  RateChain.scaled_offdiag_abs_sub_le_path_eventTV _ _ ⊥ y hy.symm hT
    (rate_bot_le_six_mul_of_card_le_four hn Ξ hM) (rate_bot_le_six_mul_of_card_le_four hn Ξ' hM')

end Rhone.Coalescent.ExchangeablePartition
