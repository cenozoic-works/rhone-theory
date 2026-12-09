/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.MarkedPartitionPairwise
public import Rhone.Coalescent.Xi.NearKingmanGenerator
public import Rhone.Coalescent.Xi.Generator

/-! # The normalized Lambda and Xi marked pairwise-difference means -/

@[expose] public section
namespace Rhone.Statistics.MultipleMergerPairwise

open MeasureTheory Coalescent Coalescent.ExchangeablePartition MarkedPartitionPairwise
open scoped ENNReal NNReal

theorem xi_mean_pairwise (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ Set.univ = 1) {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) :
    (∫ z : Observation n, averagePairDifference z.2 ∂markedLaw (xiPartitionFamily Ξ) n θ) =
      (θ : ℝ) := by
  have hr : ((xiPartitionFamily Ξ).chains 2).Q ⊥ ⊤ = 1 := by
    change (xiPartitionChain (α := Fin 2) Ξ).Q ⊥ ⊤ = 1
    rw [xiPartitionChain_two_pair_eq_mass]
    simp [measureReal_def, hΞ]
  rw [mean_averagePairDifference _ (xiPartitionFamily_coarsens Ξ) one_pos hr hn, div_one]

theorem lambda_mean_pairwise (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) = 1)
    {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) :
    (∫ z : Observation n, averagePairDifference z.2
      ∂markedLaw (PartitionRateFamily.ofLambda Λ (by rw [hΛ]; exact ENNReal.one_ne_top)) n θ) =
        (θ : ℝ) := by
  have hf : Λ (Set.Icc 0 1) ≠ ⊤ := by rw [hΛ]; exact ENNReal.one_ne_top
  let _ := isFiniteMeasure_lambdaRankedMeasure Λ hf
  have hr : ((PartitionRateFamily.ofLambda Λ hf).chains 2).Q ⊥ ⊤ = 1 := by
    change (lambdaPartitionChain (Fin 2) Λ).Q ⊥ ⊤ = 1
    rw [← xiPartitionChain_lambdaRankedMeasure_Q_of_finite_on_interval Λ hf,
      xiPartitionChain_two_pair_eq_mass]
    simp [measureReal_def, lambdaRankedMeasure_univ, hΛ]
  rw [mean_averagePairDifference _ (PartitionRateFamily.ofLambda_coarsens Λ hf) one_pos hr hn,
    div_one]

end Rhone.Statistics.MultipleMergerPairwise
