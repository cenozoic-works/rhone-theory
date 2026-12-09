/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD

/-! # Four-sample Tajima D and the one-segregating-site calculation -/

@[expose] public section

namespace Rhone.Statistics

open Rhone.Combinatorics Rhone.Coalescent

theorem tajimaA1_four : tajimaA1 4 = 11 / 6 := by
  norm_num [tajimaA1, harmonic_succ, harmonic_zero]

theorem tajimaE1_four : tajimaE1 4 = 2 / 363 := by
  norm_num [tajimaE1, tajimaC1, tajimaB1, tajimaA1_four]

theorem tajimaE2_four : tajimaE2 4 = 83 / 30855 := by
  norm_num [tajimaE2, tajimaC2, tajimaB2, tajimaA1_four, tajimaA2, Finset.sum_Icc_succ_top]

theorem tajimaD_four (π S : ℝ) :
    tajimaD 4 π S =
      (π - 6 * S / 11) / Real.sqrt ((2 / 363) * S + (83 / 30855) * S * (S - 1)) := by
  unfold tajimaD tajimaVarianceEstimate
  rw [tajimaA1_four, tajimaE1_four, tajimaE2_four]
  push_cast
  congr 1
  ring

theorem kingmanBranchPairWeight_four (B : Finset (Fin 4)) :
    kingmanBranchPairWeight 4 B =
      if B.card = 1 ∨ B.card = 3 then 1 / 2 else if B.card = 2 then 2 / 3 else 0 := by
  have hcard : B.card ≤ 4 := by simpa using B.card_le_univ
  have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
  rcases hcases with h | h | h | h | h <;> norm_num [kingmanBranchPairWeight, h]

theorem tajimaD_four_one_epoch_mean {θ : ℝ} (hθ : 0 < θ) :
    let w : ℝ → ℝ := fun j => 1 / (θ + j)
    tajimaD 4 (1 / 2 + ((w 1 + w 2) / (w 1 + w 2 + w 3)) / 18) 1 =
      (-θ * (5 * θ + 9) / (198 * (3 * θ ^ 2 + 12 * θ + 11))) /
        Real.sqrt (2 / 363) := by
  dsimp
  rw [tajimaD_four]
  norm_num
  have h1 : 0 < θ + 1 := by positivity
  have h2 : 0 < θ + 2 := by positivity
  have h3 : 0 < θ + 3 := by positivity
  have hsum : 0 < 1 / (θ + 1) + 1 / (θ + 2) + 1 / (θ + 3) := by positivity
  have hpoly : 0 < 3 * θ ^ 2 + 12 * θ + 11 := by positivity
  field_simp [h1.ne', h2.ne', h3.ne', hsum.ne', hpoly.ne']
  ring

theorem tajimaD_four_one_epoch_mean_neg {θ : ℝ} (hθ : 0 < θ) :
    let w : ℝ → ℝ := fun j => 1 / (θ + j)
    tajimaD 4 (1 / 2 + ((w 1 + w 2) / (w 1 + w 2 + w 3)) / 18) 1 < 0 := by
  dsimp
  rw [tajimaD_four_one_epoch_mean hθ]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ)
    (by positivity)) (by positivity)) (by positivity)

end Rhone.Statistics
