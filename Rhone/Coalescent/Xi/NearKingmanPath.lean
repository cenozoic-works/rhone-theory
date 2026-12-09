/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.NearKingmanGenerator
public import Rhone.MarkovChain.JumpProcesses.CoupledPathTV

/-! # Compact Xi and Kingman path laws at the same pair rate -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Rhone.Coalescent Rhone.MarkovChain Rhone.Probability MeasureTheory Finset
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "State" => Finpartition (univ : Finset α)

noncomputable def xiMatchedKingmanChain (Ξ : Measure RankedMass) :
    RateChain State where
  Q := fun i j => Ξ.real Set.univ * (partitionChain α).Q i j
  off_diag_nonneg := fun i j h =>
    mul_nonneg measureReal_nonneg ((partitionChain α).off_diag_nonneg i j h)
  row_sum i := by
    rw [← mul_sum, (partitionChain α).row_sum, mul_zero]

theorem xiNearKingman_offdiag_abs_sum_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : State) :
    (∑ σ ∈ univ.erase π,
      |(xiPartitionChain Ξ).Q π σ - (xiMatchedKingmanChain Ξ).Q π σ|) =
        xiBinaryDeficitRate Ξ π + xiNonbinaryRate Ξ π := by
  classical
  let X := xiPartitionChain (α := α) Ξ
  let m := Ξ.real Set.univ
  have hterms (σ : State) (hσ : σ ∈ univ.erase π) :
      |X.Q π σ - (xiMatchedKingmanChain Ξ).Q π σ| =
        (if σ ∈ merges π then m - X.Q π σ else 0) +
          (if σ ∉ merges π then X.Q π σ else 0) := by
    have hne := ne_of_mem_erase hσ
    simp only [xiMatchedKingmanChain, partitionChain_Q, partitionQ, ite_eq_right hne, sub_zero]
    by_cases h : σ ∈ merges π
    · have hD := (xiBinaryRate_deficit_le_nonbinaryRate Ξ π σ h).1
      simp only [h, ite_true, not_true_eq_false, ite_false, add_zero, mul_one]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp only [h, ite_false, not_false_eq_true, ite_true, zero_add, mul_zero, sub_zero]
      exact abs_of_nonneg (X.off_diag_nonneg π σ hne.symm)
  have hb : (univ.erase π).filter (fun σ => σ ∈ merges π) = merges π := by
    ext σ
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    intro he
    have hc := card_parts_of_mem_merges h
    rw [he] at hc
    omega
  have hn : (univ.erase π).filter (fun σ => σ ∉ merges π) =
      univ.filter (fun σ => σ ≠ π ∧ σ ∉ merges π) := by
    ext σ
    simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
  calc
    _ = ∑ σ ∈ univ.erase π, ((if σ ∈ merges π then m - X.Q π σ else 0) +
          (if σ ∉ merges π then X.Q π σ else 0)) := sum_congr rfl hterms
    _ = _ := by simp only [sum_add_distrib, ← sum_filter, hb, hn, X, m,
      xiBinaryDeficitRate, xiNonbinaryRate]

theorem xiNearKingman_offdiag_abs_sum_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (π : State) :
    (∑ σ ∈ univ.erase π,
      |(xiPartitionChain Ξ).Q π σ - (xiMatchedKingmanChain Ξ).Q π σ|) ≤
        (1 + ((Fintype.card α).choose 2 : ℝ)) *
          ((Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
            (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ) := by
  rw [xiNearKingman_offdiag_abs_sum_eq]
  let E := (Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
    (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ
  have hE : xiNonbinaryRate Ξ π ≤ E := xiNonbinaryRate_le_lowSampleRates Ξ π
  have hN := xiNonbinaryRate_nonneg Ξ π
  have hD := (xiBinaryDeficitRate_le Ξ π).2
  have hCard : ((merges π).card : ℝ) ≤ ((Fintype.card α).choose 2 : ℝ) := by
    rw [card_merges, Nat.cast_le]
    exact Nat.choose_mono 2 (π.card_parts_le_card.trans_eq card_univ)
  calc
    _ ≤ ((Fintype.card α).choose 2 : ℝ) * E + E :=
      add_le_add (hD.trans (mul_le_mul hCard hE hN (Nat.cast_nonneg _))) hE
    _ = _ := by change _ = (1 + ((Fintype.card α).choose 2 : ℝ)) * E; ring

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

theorem xiNearKingman_path_eventTV_le [MetricSpace State]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T State)] [BorelSpace (D T State)]
    [MeasurableSpace (D T (State × State))] [BorelSpace (D T (State × State))]
    (π : State) :
    eventTV ((xiPartitionChain Ξ).pathProbabilityMeasure π hT : Measure (D T State))
      ((xiMatchedKingmanChain Ξ).pathProbabilityMeasure π hT : Measure (D T State)) ≤
        ENNReal.ofReal (1 - Real.exp (-
          ((1 + ((Fintype.card α).choose 2 : ℝ)) *
            ((Fintype.card α : ℝ) ^ 3 * xiTripleMergerRate Ξ +
              (Fintype.card α : ℝ) ^ 4 * xiTwoPairRate Ξ)) * T)) := by
  refine RateChain.path_eventTV_le_of_offdiag _ _ π hT ?_
    (xiNearKingman_offdiag_abs_sum_le Ξ)
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans (xiNearKingman_offdiag_abs_sum_le Ξ π)

end Rhone.Coalescent.ExchangeablePartition
