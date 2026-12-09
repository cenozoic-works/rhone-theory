/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.PoissonRandomField.VariableSizePairPrfOverdispersion

/-!
# The Watterson mean for two copies under a population-size change

Source: watterson1975, sec. 1.2; griffiths_tavare1994, sec. 2; polanski_kimmel2003, eq. (1). -/

@[expose] public section

namespace Rhone.Statistics.VariableSizeWatterson

open MeasureTheory Finset Coalescent Rhone.Combinatorics
open scoped NNReal

noncomputable def changeTimes (τ : ℝ) (e : ℕ) : ℝ := if e = 0 then 0 else τ

noncomputable def epochSizes (u v : ℝ) (e : ℕ) : ℝ := if e = 0 then u else v

theorem two_epoch_schedule {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v) :
    IsEpochSchedule 1 (changeTimes τ) (epochSizes u v) where
  start := by simp [changeTimes]
  lt_succ e he := by
    have : e = 0 := by omega
    simpa [this, changeTimes] using hτ
  size_pos e _ := by simp only [epochSizes]; split <;> assumption

theorem pair_watterson_mean {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (θ : ℝ≥0) :
    ∫ x, markedKingmanWatterson 2 x
        ∂variableSizeMarkedLaw 2 (piecewiseSize 1 (changeTimes τ) (epochSizes u v)) θ =
      (θ : ℝ) * (u + (v - u) * Real.exp (-(τ / u))) := by
  have h := two_epoch_schedule hτ hu hv
  have hs := Identifiability.variableSizeMarkedPair_sfs_ae_eq_total
    (isSizeFunction_piecewiseSize h) θ
  have ha : tajimaA1 2 = 1 := by norm_num [tajimaA1, harmonic]
  simp only [markedKingmanWatterson, ha, Rat.cast_one, div_one]
  rw [← integral_congr_ae hs, variableSizeMarkedLaw_piecewise_sfs_mean h (by decide)
    (show 1 < 2 by decide) θ]
  norm_num [piecewiseExpSfs, piecewiseLevelTime, lineageCoeff, coalRate, subtendProb,
    epochIntensity, changeTimes, epochSizes, Nat.factorial, Nat.choose]
  ring

theorem pair_watterson_eq_reference_iff {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u)
    (hv : 0 < v) (θ : ℝ≥0) (hθ : 0 < (θ : ℝ)) :
    (∫ x, markedKingmanWatterson 2 x
        ∂variableSizeMarkedLaw 2 (piecewiseSize 1 (changeTimes τ) (epochSizes u v)) θ =
      (θ : ℝ) * v) ↔ u = v := by
  rw [pair_watterson_mean hτ hu hv]
  have he : Real.exp (-(τ / u)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hτ hu))
  constructor
  · intro h
    have hz : (θ : ℝ) * ((u - v) * (1 - Real.exp (-(τ / u)))) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hθ.ne') with huv | heq
    · linarith
    · linarith
  · rintro rfl
    ring

theorem pair_watterson_below_reference_iff {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u)
    (hv : 0 < v) (θ : ℝ≥0) (hθ : 0 < (θ : ℝ)) :
    (∫ x, markedKingmanWatterson 2 x
        ∂variableSizeMarkedLaw 2 (piecewiseSize 1 (changeTimes τ) (epochSizes u v)) θ <
      (θ : ℝ) * v) ↔ u < v := by
  rw [pair_watterson_mean hτ hu hv, mul_lt_mul_iff_right₀ hθ, ← sub_pos]
  have he : 0 < 1 - Real.exp (-(τ / u)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hτ hu)))
  rw [show v - (u + (v - u) * Real.exp (-(τ / u))) =
    (v - u) * (1 - Real.exp (-(τ / u))) by ring, mul_pos_iff_of_pos_right he, sub_pos]

theorem half_size_log_two_mean (θ : ℝ≥0) :
    ∫ x, markedKingmanWatterson 2 x
        ∂variableSizeMarkedLaw 2
          (piecewiseSize 1 (changeTimes (Real.log 2)) (epochSizes (1 / 2) 1)) θ =
      5 * (θ : ℝ) / 8 := by
  rw [pair_watterson_mean (Real.log_pos (by norm_num)) (by norm_num) (by norm_num)]
  have he : Real.exp (-(Real.log 2 / (1 / 2))) = (1 / 4 : ℝ) := by
    rw [show -(Real.log 2 / (1 / 2)) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [he]
  ring

end Rhone.Statistics.VariableSizeWatterson
