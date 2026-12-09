/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaBlockCount
public import Rhone.Coalescent.Lambda.DecreaseRates

/-! # Zero Lambda mass and tightness of block counts -/

@[expose] public section

open MeasureTheory Rhone.MarkovChain Finset
open Rhone.Coalescent.ExchangeablePartition

namespace Rhone.Coalescent

theorem lambdaRate_eq_zero_of_real_mass_zero (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (hM : Λ.real (Set.Icc 0 1) = 0) (b k : ℕ) :
    lambdaRate Λ b k = 0 := by
  apply le_antisymm _ (lambdaRate_nonneg _ _)
  simpa only [hM] using lambdaRate_le hΛ b k

theorem lambdaBlockChain_Q_eq_zero_of_real_mass_zero (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (hM : Λ.real (Set.Icc 0 1) = 0) (n : ℕ) :
    (lambdaBlockChain Λ n).Q = 0 := by
  ext b j
  simp [lambdaBlockChain_Q, lambdaBlockQ, lambdaMergeRate,
    lambdaRate_eq_zero_of_real_mass_zero Λ hΛ hM]

theorem lambdaBlockChain_semigroup_of_real_mass_zero (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (hM : Λ.real (Set.Icc 0 1) = 0) (n : ℕ) (t : ℝ) :
    (lambdaBlockChain Λ n).semigroup t = 1 := by
  rw [RateChain.semigroup, lambdaBlockChain_Q_eq_zero_of_real_mass_zero Λ hΛ hM]
  simp

theorem lambdaBlock_tail_sum_of_real_mass_zero (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (hM : Λ.real (Set.Icc 0 1) = 0)
    (n B : ℕ) (t : ℝ) :
    (∑ y, (lambdaBlockChain Λ n).semigroup t (Fin.last n) y *
      (if B < (y : ℕ) then 1 else 0)) = if B < n then 1 else 0 := by
  rw [lambdaBlockChain_semigroup_of_real_mass_zero Λ hΛ hM]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem lambda_real_mass_pos_of_tight_tails (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      (∑ y, (lambdaBlockChain Λ n).semigroup t (Fin.last n) y *
        (if B < (y : ℕ) then 1 else 0)) ≤ ε) :
    0 < Λ.real (Set.Icc 0 1) := by
  by_contra hpos
  have hM : Λ.real (Set.Icc 0 1) = 0 :=
    le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
  obtain ⟨B, hB⟩ := htight (1 / 2) (by norm_num)
  have h := hB (B + 1)
  rw [lambdaBlock_tail_sum_of_real_mass_zero Λ hΛ hM] at h
  norm_num at h

theorem lambda_decrease_pos_of_tight_tails (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      (∑ y, (lambdaBlockChain Λ n).semigroup t (Fin.last n) y *
        (if B < (y : ℕ) then 1 else 0)) ≤ ε)
    (b : ℕ) (hb : 2 ≤ b) : 0 < decreaseRate (lambdaRate Λ) b := by
  have hM := lambda_real_mass_pos_of_tight_tails Λ hΛ t htight
  apply (decreaseRate_lambda_pos_iff Λ hΛ b hb).mpr
  intro hzero
  simp [measureReal_def, hzero] at hM

end Rhone.Coalescent
