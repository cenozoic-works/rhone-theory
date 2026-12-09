/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.VariableSizeWatterson

/-! # Pairwise differences in a marked Kingman genealogy with changing size -/

@[expose] public section
namespace Rhone.Statistics.VariableSizePairwise

open MeasureTheory Coalescent Finset VariableSizeWatterson
open scoped NNReal

theorem branch_weight_two (B : Finset (Fin 2)) :
    kingmanBranchPairWeight 2 B = if B.card = 1 then 1 else 0 := by
  have hb : B.card ≤ 2 := by simpa using Finset.card_le_univ B
  interval_cases h : B.card <;> norm_num [kingmanBranchPairWeight, h]

theorem pairwise_eq_singleton_bin (x : KingmanMutationHistory 2 × (KingmanMutationBranch 2 → ℕ)) :
    markedKingmanPi 2 x = markedKingmanSfs 2 1 x := by
  unfold markedKingmanPi markedKingmanSfs
  apply Finset.sum_congr rfl
  intro b _
  rw [branch_weight_two]
  split_ifs <;> simp

theorem pairwise_eq_watterson_ae {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    markedKingmanPi 2 =ᵐ[variableSizeMarkedLaw 2 ν θ] markedKingmanWatterson 2 := by
  filter_upwards [Identifiability.variableSizeMarkedPair_sfs_ae_eq_total hν θ] with x hx
  have ha : tajimaA1 2 = 1 := by norm_num [tajimaA1, harmonic]
  rw [pairwise_eq_singleton_bin, hx]
  simp [markedKingmanWatterson, ha]

theorem two_epoch_mean {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (θ : ℝ≥0) :
    ∫ x, markedKingmanPi 2 x
        ∂variableSizeMarkedLaw 2 (piecewiseSize 1 (changeTimes τ) (epochSizes u v)) θ =
      (θ : ℝ) * (u + (v - u) * Real.exp (-(τ / u))) := by
  rw [integral_congr_ae (pairwise_eq_watterson_ae
    (isSizeFunction_piecewiseSize (two_epoch_schedule hτ hu hv)) θ)]
  exact pair_watterson_mean hτ hu hv θ

theorem half_size_log_two_mean (θ : ℝ≥0) :
    ∫ x, markedKingmanPi 2 x
        ∂variableSizeMarkedLaw 2
          (piecewiseSize 1 (changeTimes (Real.log 2)) (epochSizes (1 / 2) 1)) θ =
      5 * (θ : ℝ) / 8 := by
  have hs := two_epoch_schedule (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (show (0 : ℝ) < 1 / 2 by norm_num) one_pos
  rw [integral_congr_ae (pairwise_eq_watterson_ae (isSizeFunction_piecewiseSize hs) θ)]
  exact VariableSizeWatterson.half_size_log_two_mean θ

theorem calendar_pairwise_counterexample :
    (∫ x, markedKingmanPi 2 x
        ∂variableSizeMarkedLaw 2
          (piecewiseSize 1 (changeTimes (Real.log 2)) (epochSizes (1 / 2) 1)) 1) ≠ 1 := by
  rw [half_size_log_two_mean]
  norm_num

end Rhone.Statistics.VariableSizePairwise
