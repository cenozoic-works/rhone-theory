/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintingTruncation
public import Rhone.MarkovChain.PerronFrobenius.SemigroupPerturbation

/-! # Quantitative finite-time error for truncated Xi painting -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Rhone.MarkovChain
open scoped ENNReal

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintingTruncation_semigroup_abs_error (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (δ : ℝ≥0∞) {α : Type*} [Fintype α] [DecidableEq α]
    (π σ : Finpartition (Finset.univ : Finset α)) {t : ℝ} (ht : 0 ≤ t) :
    |(xiPartitionChain Ξ).semigroup t π σ -
        (xiPartitionChain (xiPaintingTruncation Ξ δ)).semigroup t π σ| ≤
      (Nat.choose (Fintype.card α) 2 : ℝ) * (Ξ (xiOmittedPaintingSet δ)).toReal * t := by
  apply RateChain.abs_semigroup_sub_le_of_add _ _ _ (xiPartitionChain_truncation_Q Ξ δ) _ ht
  intro τ
  refine (xiOmittedPainting_rate_bound Ξ δ τ).trans ?_
  have hcard : τ.parts.card ≤ Fintype.card α := τ.card_parts_le_card.trans_eq Finset.card_univ
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_mono 2 hcard))
    ENNReal.toReal_nonneg

end Rhone.Coalescent.ExchangeablePartition
