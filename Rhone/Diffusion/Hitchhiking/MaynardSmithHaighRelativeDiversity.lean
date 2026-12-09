/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityProfile

/-! # Relative diversity profile with explicit diploid parameter substitution. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set
/-- Source: maynard_smith_haigh1974, “sec. 3, p. 28, eq. (27)”. -/
theorem maynardSmithHaigh_relative_diversity_diploid_error_le
    (p q r s : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc p (1 - p)) (hr : 0 ≤ r) (hs : 0 < s) :
    let c : ℝ := 2 * r / s
    let I : ℝ := ∫ t in (0 : ℝ)..1,
      Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
    let H : ℝ → ℝ := fun x => 2 * x * (1 - x)
    let beta0 : ℝ := q * (1 - I)
    let leading : ℝ := c * (q / (1 - p)) * Real.log (1 / p)
    let sourceLeading : ℝ := 2 * r * Real.log (1 / p) / (s * (1 - q))
    let error : ℝ := (2 * c ^ 2 * q / p + 2 * leading ^ 2) / H q
    0 < H q ∧
      0 ≤ sourceLeading / (1 - p) - H beta0 / H q ∧
      sourceLeading / (1 - p) - H beta0 / H q ≤ error ∧
      |H beta0 / H q - sourceLeading| ≤ error + p * sourceLeading / (1 - p) := by
  intro c I H beta0 leading sourceLeading error
  have hC : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) hr) hs.le
  have hA := maynardSmithHaigh_diversity_profile_log_error_and_averages p q c hp hq hC
  have hAbsolute : 0 ≤ 2 * leading - H beta0 ∧
      2 * leading - H beta0 ≤ 2 * c ^ 2 * q / p + 2 * leading ^ 2 := hA.2.2.2.1
  have hpLess : p < 1 := by linarith [hp.2]
  have hP : 0 < 1 - p := sub_pos.mpr hpLess
  have hQ : 0 < q := hp.1.trans_le hq.1
  have hQOne : q < 1 := hq.2.trans_lt (by linarith [hp.1])
  have hQRest : 0 < 1 - q := sub_pos.mpr hQOne
  have hH : 0 < H q := by dsimp only [H]; positivity
  have hIdentity : sourceLeading / (1 - p) = 2 * leading / H q := by
    dsimp only [sourceLeading, leading, c, H]
    field_simp
  have hNormalize : (2 * leading - H beta0) / H q =
      sourceLeading / (1 - p) - H beta0 / H q := by
    rw [sub_div, hIdentity]
  have hLower : 0 ≤ sourceLeading / (1 - p) - H beta0 / H q := by
    rw [← hNormalize]
    exact div_nonneg hAbsolute.1 hH.le
  have hUpper : sourceLeading / (1 - p) - H beta0 / H q ≤ error := by
    rw [← hNormalize]
    exact div_le_div_of_nonneg_right hAbsolute.2 hH.le
  have hLog : 0 ≤ Real.log (1 / p) := Real.log_nonneg
    ((one_le_div hp.1).mpr hpLess.le)
  have hSource : 0 ≤ sourceLeading := by
    dsimp only [sourceLeading]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) hLog)
      (mul_nonneg hs.le hQRest.le)
  have hCorrection : sourceLeading / (1 - p) - sourceLeading =
      p * sourceLeading / (1 - p) := by
    field_simp
    ring
  have hCorrectionNonneg : 0 ≤ sourceLeading / (1 - p) - sourceLeading := by
    rw [hCorrection]
    exact div_nonneg (mul_nonneg hp.1.le hSource) hP.le
  refine ⟨hH,hLower,hUpper,?_⟩
  calc
    |H beta0 / H q - sourceLeading| ≤
        |H beta0 / H q - sourceLeading / (1 - p)| +
        |sourceLeading / (1 - p) - sourceLeading| := abs_sub_le _ _ _
    _ = (sourceLeading / (1 - p) - H beta0 / H q) +
        p * sourceLeading / (1 - p) := by
      rw [abs_sub_comm (H beta0 / H q),abs_of_nonneg hLower,
        abs_of_nonneg hCorrectionNonneg,hCorrection]
    _ ≤ error + p * sourceLeading / (1 - p) := by linarith only [hUpper]

end Rhone.Diffusion
