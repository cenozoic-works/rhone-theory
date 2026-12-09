/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaD.KingmanTajimaTail
public import Rhone.Statistics.TajimaD.FourSectorCoefficients

/-! # Certified finite truncation of the four-tip Tajima mean -/

@[expose] public section
namespace Rhone.Statistics

open Coalescent Finset MeasureTheory Set
open scoped NNReal

noncomputable section

private abbrev Count := tajimaFourCount
private abbrev μ := markedKingmanLaw 4 1
private abbrev D4 := markedKingmanTajimaD 4
private abbrev S4 := markedKingmanSegregating 4

private theorem cast_Count (x : TajimaFourMarkedHistory) : (Count x : ℝ) = S4 x := by
  simp only [Count, tajimaFourCount, markedKingmanSegregating, Nat.cast_sum]

private theorem sector_measurable (s : ℕ) : MeasurableSet (tajimaFourSector s) := by
  change MeasurableSet (tajimaFourCount ⁻¹' {s})
  exact measurable_tajimaFourCount (measurableSet_singleton s)

private theorem sector_range (M : ℕ) :
    (⋃ s ∈ range (M+1), tajimaFourSector s) = {x | S4 x ≤ (M : ℝ)} := by
  ext x
  simp only [mem_iUnion, Finset.mem_range, tajimaFourSector, mem_ofPred_eq]
  rw [← cast_Count]
  constructor
  · rintro ⟨s, hs, he⟩
    change (tajimaFourCount x : ℝ) ≤ M
    rw [he]
    exact_mod_cast (Nat.le_of_lt_succ hs)
  · intro hx
    have h : Count x ≤ M := by exact_mod_cast hx
    exact ⟨Count x, Nat.lt_succ_of_le h, rfl⟩

private theorem integrate_sectors (M : ℕ) {f : TajimaFourMarkedHistory → ℝ}
    (hf : Integrable f μ) :
    (∫ x in {x | S4 x ≤ (M : ℝ)}, f x ∂μ) =
      ∑ s ∈ range (M+1), ∫ x in tajimaFourSector s, f x ∂μ := by
  rw [← sector_range]
  exact integral_biUnion_finset _ (fun s _ => sector_measurable s)
    (fun i _ j _ hij => Set.disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj))
    (fun _ _ => hf.integrableOn)

private theorem sector_standardized (s : ℕ) :
    (∫ x in tajimaFourSector s, D4 x ∂μ) = (tajimaFourCenteredCoeff s : ℝ) /
      Real.sqrt (tajimaVarianceEstimate 4 s) := by
  have h (x : TajimaFourMarkedHistory) (hx : x ∈ tajimaFourSector s) :
      D4 x = markedKingmanTajimaNumerator 4 x / Real.sqrt (tajimaVarianceEstimate 4 s) := by
    have hCount : Count x = s := hx
    have hS : markedKingmanSegregating 4 x = (s : ℝ) :=
      (cast_Count x).symm.trans (congrArg (fun k : ℕ => (k : ℝ)) hCount)
    change markedKingmanTajimaD 4 x = _
    rw [markedKingmanTajimaD_eq, markedKingmanTajimaVarianceEstimate_eq, hS]
  rw [setIntegral_congr_fun (sector_measurable s) h, integral_div,
    markedKingman_four_unit_centered_sector]

/-- The actual standardized mean equals the series of centered sector integrals. -/
theorem markedKingman_four_unit_tajimaD_series :
    HasSum (fun s => (tajimaFourCenteredCoeff s : ℝ) / Real.sqrt (tajimaVarianceEstimate 4 s))
      (∫ x, markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 1) := by
  have hUnion : (⋃ s, tajimaFourSector s) = univ := by
    ext x
    simp [tajimaFourSector]
  have hdis : Pairwise (fun i j => Disjoint (tajimaFourSector i) (tajimaFourSector j)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (ha.symm.trans hb)
  have hs := hasSum_integral_iUnion sector_measurable hdis
    (integrable_markedKingmanTajimaD (by decide : 4 ≤ 4) 1).integrableOn
  rw [hUnion, Measure.restrict_univ] at hs
  simpa only [sector_standardized] using hs

theorem markedKingman_four_retained_mean (M : ℕ) :
    (∫ x in {x | markedKingmanSegregating 4 x ≤ (M : ℝ)},
      markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 1) =
      ∑ s ∈ range (M+1), (tajimaFourCenteredCoeff s : ℝ) /
        Real.sqrt (tajimaVarianceEstimate 4 s) := by
  change (∫ x in {x | S4 x ≤ (M : ℝ)}, D4 x ∂μ) = _
  rw [integrate_sectors M (integrable_markedKingmanTajimaD (by decide) 1)]
  simp only [sector_standardized]

theorem markedKingman_four_retained_first_moment (M : ℕ) :
    (∫ x in {x | markedKingmanSegregating 4 x ≤ (M : ℝ)},
      markedKingmanSegregating 4 x ∂markedKingmanLaw 4 1) =
      ∑ s ∈ range (M+1), (s : ℝ) * (tajimaFourSiteCoeff s : ℝ) := by
  change (∫ x in {x | S4 x ≤ (M : ℝ)}, S4 x ∂μ) = _
  rw [integrate_sectors M (integrable_markedKingmanSegregating 4 1)]
  refine sum_congr rfl fun s _ => ?_
  have h (x : TajimaFourMarkedHistory) (hx : x ∈ tajimaFourSector s) : S4 x = s := by
    rw [← cast_Count, show Count x = s from hx]
  rw [setIntegral_congr_fun (sector_measurable s) h, setIntegral_const,
    markedKingman_four_unit_site_sector, smul_eq_mul, mul_comm]

end

private def precision : ℕ := 10 ^ 45
private def cutoff : ℕ := 110

private theorem sqrtFloor_pos {s : ℕ} (hs : 0 < s) : 0 < tajimaFourSqrtFloor s precision := by
  have hs' : 1 ≤ s := hs
  have hs2 : 1 ≤ s^2 := by simpa using Nat.pow_le_pow_left hs' 2
  have hm : 30855 ≤ (83 * s ^ 2 + 87 * s) * precision ^ 2 := calc
    _ ≤ 170 * precision ^ 2 := by decide
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega : 170 ≤ 83 * s ^ 2 + 87 * s)
  unfold tajimaFourSqrtFloor
  exact Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa using hm))

private def floorSqrt (s : ℕ) : ℚ := (tajimaFourSqrtFloor s precision : ℚ) / precision
private def ceilSqrt (s : ℕ) : ℚ := (tajimaFourSqrtFloor s precision + 1 : ℚ) / precision

private def lowerSector (s : ℕ) : ℚ :=
  min (tajimaFourCenteredCoeff s / floorSqrt s) (tajimaFourCenteredCoeff s / ceilSqrt s)
private def upperSector (s : ℕ) : ℚ :=
  max (tajimaFourCenteredCoeff s / floorSqrt s) (tajimaFourCenteredCoeff s / ceilSqrt s)

private def lowerInt (s : ℕ) : ℤ := ⌊(precision : ℚ) * lowerSector s⌋
private def upperInt (s : ℕ) : ℤ := ⌈(precision : ℚ) * upperSector s⌉

private def roundedLower : ℤ := ∑ s ∈ range (cutoff+1), lowerInt s
private def roundedUpper : ℤ := ∑ s ∈ range (cutoff+1), upperInt s

private def discardedFirstMoment : ℚ :=
  11/6 - ∑ s ∈ range (cutoff+1), (s : ℚ) * tajimaFourSiteCoeff s

private def discardedBound : ℚ := (2/3 : ℚ) / floorSqrt 1 * discardedFirstMoment

private theorem sector_bounds (s : ℕ) :
    (lowerInt s : ℝ) / precision ≤ (tajimaFourCenteredCoeff s : ℝ) /
      Real.sqrt (tajimaVarianceEstimate 4 s) ∧
    (tajimaFourCenteredCoeff s : ℝ) / Real.sqrt (tajimaVarianceEstimate 4 s) ≤
      (upperInt s : ℝ) / precision := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · norm_num [lowerInt, upperInt, lowerSector, upperSector, tajimaFourCenteredCoeff,
      tajimaFourSimplePole, tajimaFourDoublePole, tajimaVarianceEstimate]
  have hp : 0 < precision := by decide
  have hpR : (0 : ℝ) < precision := by exact_mod_cast hp
  have hb := tajimaFourSector_quotient_bounds s precision hp (sqrtFloor_pos hs)
    (tajimaFourCenteredCoeff s : ℝ)
  constructor
  · apply le_trans ?_ hb.1
    apply (div_le_iff₀ hpR).2
    have h : (lowerInt s : ℚ) ≤ (precision : ℚ) * lowerSector s := Int.floor_le _
    have hR : (lowerInt s : ℝ) ≤ (precision : ℝ) * (lowerSector s : ℝ) := by exact_mod_cast h
    simpa [lowerSector, floorSqrt, ceilSqrt, mul_comm (precision : ℝ)] using hR
  · apply hb.2.trans
    apply (le_div_iff₀ hpR).2
    have h : (precision : ℚ) * upperSector s ≤ (upperInt s : ℚ) := Int.le_ceil _
    have hR : (precision : ℝ) * (upperSector s : ℝ) ≤ (upperInt s : ℝ) := by exact_mod_cast h
    simpa [upperSector, floorSqrt, ceilSqrt, mul_comm (precision : ℝ)] using hR

private theorem retained_bounds :
    (roundedLower : ℝ) / precision ≤
      (∫ x in {x | S4 x ≤ (cutoff : ℝ)}, D4 x ∂μ) ∧
    (∫ x in {x | S4 x ≤ (cutoff : ℝ)}, D4 x ∂μ) ≤ (roundedUpper : ℝ) / precision := by
  rw [markedKingman_four_retained_mean]
  unfold roundedLower roundedUpper
  push_cast
  rw [sum_div, sum_div]
  exact ⟨sum_le_sum (fun s _ => (sector_bounds s).1), sum_le_sum (fun s _ => (sector_bounds s).2)⟩

private theorem discarded_first_moment_eq :
    (∫ x in {x | (cutoff : ℝ) < S4 x}, S4 x ∂μ) = discardedFirstMoment := by
  rw [markedKingmanSegregating_tail_first_moment (by decide : 2 ≤ 4),
    markedKingman_four_retained_first_moment, tajimaA1_four]
  norm_num [discardedFirstMoment]

private theorem discard_bound :
    ‖(∫ x, D4 x ∂μ) - (∫ x in {x | S4 x ≤ (cutoff : ℝ)}, D4 x ∂μ)‖ ≤
      (discardedBound : ℝ) := by
  have h := markedKingmanTajimaD_truncation_error (by decide : 4 ≤ 4) 1 cutoff
  rw [discarded_first_moment_eq] at h
  apply h.trans
  have hc : 0 ≤ (discardedFirstMoment : ℝ) := by
    rw [← discarded_first_moment_eq]
    exact integral_nonneg fun x => cast_Count x ▸ Nat.cast_nonneg _
  have hlo : (tajimaFourSqrtFloor 1 precision : ℝ) / precision ≤
      Real.sqrt (tajimaVarianceEstimate 4 1) := by
    simpa only [Nat.cast_one] using (tajimaFourSqrtFloor_bounds 1 precision (by decide)).1
  have hp : (0 : ℝ) < precision := by exact_mod_cast (show 0 < precision by decide)
  have hs : (0 : ℝ) < (tajimaFourSqrtFloor 1 precision : ℝ) / precision :=
    div_pos (by exact_mod_cast (sqrtFloor_pos (s := 1) (by decide))) hp
  have he : kingmanTajimaTailConstant 4 =
      (2/3 : ℝ) / Real.sqrt (tajimaVarianceEstimate 4 1) := by
    norm_num [kingmanTajimaTailConstant, tajimaA1_four, tajimaVarianceEstimate, tajimaE1_four,
      tajimaE2_four, div_eq_mul_inv, max_eq_left]
  rw [he]
  push_cast [discardedBound, floorSqrt]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) hs hlo) hc


set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
-- The kernel reduces 111 terms of rational arithmetic and integer square roots.
private theorem rounded_lower_certificate :
    -(1109367172437024595680499546947 : ℚ) / 10 ^ 32 ≤
      (roundedLower : ℚ) / precision - discardedBound := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
-- The kernel reduces 111 terms of rational arithmetic and integer square roots.
private theorem rounded_upper_certificate :
    (roundedUpper : ℚ) / precision + discardedBound ≤
      -(1109367172437024595680499546713 : ℚ) / 10 ^ 32 := by
  decide +kernel

/-- An interval for the mean of the four-tip Kingman Tajima D at θ = 1. -/
theorem markedKingman_four_unit_tajimaD_mean_bracket :
    (∫ x, markedKingmanTajimaD 4 x ∂markedKingmanLaw 4 1) ∈
      Set.Icc (-(1109367172437024595680499546947 : ℝ) / 10 ^ 32)
        (-(1109367172437024595680499546713 : ℝ) / 10 ^ 32) := by
  have hlo : -(1109367172437024595680499546947 : ℝ) / 10 ^ 32 ≤
      (roundedLower : ℝ) / precision - discardedBound := by
    exact_mod_cast rounded_lower_certificate
  have hhi : (roundedUpper : ℝ) / precision + discardedBound ≤
      -(1109367172437024595680499546713 : ℝ) / 10 ^ 32 := by
    exact_mod_cast rounded_upper_certificate
  have htail := discard_bound
  rw [Real.norm_eq_abs, abs_le] at htail
  exact ⟨by linarith [htail.1, retained_bounds.1],
    by linarith [htail.2, retained_bounds.2]⟩

end Rhone.Statistics
