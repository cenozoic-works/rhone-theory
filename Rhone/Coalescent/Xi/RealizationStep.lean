/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Finite stochastic steps of an Xi-coalescent -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25, Prop. 37, pp. 45--46. -/
def xiStep (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
  fun π σ => (if π = σ then 1 else 0) + d * (xiPartitionChain (α := α) Ξ).Q π σ

/-- Source: schweinsberg2000, Prop. 37, pp. 45--46. -/
theorem xiStep_nonneg (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {d : ℝ} (hd : 0 ≤ d)
    (π σ : Finpartition (univ : Finset α))
    (hcap : d * (xiPartitionChain (α := α) Ξ).rate π ≤ 1) :
    0 ≤ xiStep Ξ d π σ := by
  by_cases h : π = σ
  · subst σ
    simp only [xiStep, ↓reduceIte]
    unfold Rhone.MarkovChain.RateChain.rate at hcap
    linarith only [hcap, mul_neg d ((xiPartitionChain (α := α) Ξ).Q π π)]
  · simp only [xiStep, ite_eq_right h, zero_add]
    exact mul_nonneg hd ((xiPartitionChain Ξ).off_diag_nonneg π σ h)

/-- Source: schweinsberg2000, Prop. 37, pp. 45--46. -/
theorem xiStep_row_sum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ)
    (π : Finpartition (univ : Finset α)) : ∑ σ, xiStep Ξ d π σ = 1 := by
  classical
  simp [xiStep, sum_add_distrib, ← mul_sum, (xiPartitionChain (α := α) Ξ).row_sum π]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiStep_restrictAlong (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (d : ℝ)
    (f : α → β) (π : Finpartition (univ : Finset β)) (q : Finpartition (univ : Finset α)) :
    ∑ σ with restrictAlong f σ = q, xiStep Ξ d π σ = xiStep Ξ d (restrictAlong f π) q := by
  classical
  have hl := xiPartitionChain_lumps_restrictAlong Ξ f π q
  change (∑ σ with restrictAlong f σ = q, (xiPartitionChain (α := β) Ξ).Q π σ) =
    (xiPartitionChain (α := α) Ξ).Q (restrictAlong f π) q at hl
  simp [xiStep, sum_add_distrib, ← mul_sum, hl]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
def finiteXiClock (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1) ^ 2

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem finiteXiClock_pos (N : ℕ) : 0 < finiteXiClock N := by
  unfold finiteXiClock
  positivity

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem finiteXiClock_mul_rate_le (Ξ : Measure RankedMass) [IsProbabilityMeasure Ξ]
    (π : Finpartition (univ : Finset α)) (hN : Fintype.card α ≤ N) :
    finiteXiClock N * (xiPartitionChain (α := α) Ξ).rate π ≤ 1 := by
  have hb := xiPartitionChain_rate_bound Ξ π
  simp only [measure_univ, ENNReal.toReal_one, mul_one] at hb
  have hc : π.parts.card ≤ N := by
    apply le_trans π.card_parts_le_card
    simpa using hN
  have hchoose : (π.parts.card.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast (Nat.choose_le_pow π.parts.card 2).trans (Nat.pow_le_pow_left hc 2)
  calc
    _ ≤ finiteXiClock N * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (hb.trans hchoose) (finiteXiClock_pos N).le
    _ ≤ 1 := by
      rw [finiteXiClock, one_div, ← div_eq_inv_mul]
      apply (div_le_one (by positivity : 0 < ((N : ℝ) + 1) ^ 2)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) N]

end

end Rhone.Coalescent.ExchangeablePartition
