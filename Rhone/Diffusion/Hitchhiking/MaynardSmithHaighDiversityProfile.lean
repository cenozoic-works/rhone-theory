/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighLogarithmicProfile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Finite-founder diversity profile averages. -/

@[expose] public section
namespace Rhone.Diffusion

open MeasureTheory Filter Set
open scoped Topology

/-- Source: maynard_smith_haigh1974, “sec. 3, pp. 28–29, eq. (27)”. -/
theorem maynardSmithHaigh_diversity_profile_log_error_and_averages
    (p q c : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc p (1 - p)) (hc : 0 ≤ c) :
    let I : ℝ := ∫ t in (0 : ℝ)..1,
      Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
    let gain : ℝ := 1 - I
    let H : ℝ → ℝ := fun x => 2 * x * (1 - x)
    let beta0 : ℝ := q * gain
    let average : ℝ → ℝ := fun x =>
      (1 - x) * H (x * gain) + x * H ((1 - x) * gain)
    let leading : ℝ := c * (q / (1 - p)) * Real.log (1 / p)
    gain ∈ Set.Icc (0 : ℝ) 1 ∧
      (q / (1 - p)) * (1 - p) * (1 - I) = beta0 ∧
      ((1 - q) / (1 - p)) * (1 - p) * (1 - I) = (1 - q) * gain ∧
      (0 ≤ 2 * leading - H beta0 ∧
        2 * leading - H beta0 ≤ 2 * c ^ 2 * q / p + 2 * leading ^ 2) ∧
      average q = H q * gain * (2 - gain) ∧
      average q ≤ H q ∧
      (∫ x in p..(1 - p), average x) =
        gain * (2 - gain) * ((1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3) ∧
      (0 ≤ gain * (2 - gain) / 3 - (∫ x in p..(1 - p), average x) ∧
        gain * (2 - gain) / 3 - (∫ x in p..(1 - p), average x) ≤ 2 * p ^ 2) := by
  intro I gain H beta0 average leading
  have hpOne : p ≤ 1 := by linarith [hp.2]
  have hpm : 0 < 1 - p := by linarith [hp.2]
  have hq0 : 0 ≤ q := hp.1.le.trans hq.1
  have hq1 : q ≤ 1 := hq.2.trans (by linarith [hp.1])
  have hrange (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      Real.rpow (p*(1-u)/(p+(1-p)*u)) c ∈ Icc (0 : ℝ) 1 := by
    have hd : 0 < p+(1-p)*u := add_pos_of_pos_of_nonneg hp.1
      (mul_nonneg (sub_nonneg.mpr hpOne) hu.1)
    have hb0 : 0 ≤ p*(1-u)/(p+(1-p)*u) :=
      div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hu.2)) hd.le
    have hb1 : p*(1-u)/(p+(1-p)*u) ≤ 1 := by
      apply (div_le_one hd).mpr
      nlinarith only [hu.1]
    exact ⟨Real.rpow_nonneg hb0 c,Real.rpow_le_one hb0 hb1 hc⟩
  have hi0 : 0 ≤ ∫ u in (0 : ℝ)..1,
      Real.rpow (p*(1-u)/(p+(1-p)*u)) c :=
    intervalIntegral.integral_nonneg zero_le_one (fun u hu => (hrange u hu).1)
  have hcont : ContinuousOn (fun u : ℝ => Real.rpow (p*(1-u)/(p+(1-p)*u)) c)
      (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.rpow_const
    · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun u hu => (add_pos_of_pos_of_nonneg hp.1
          (mul_nonneg (sub_nonneg.mpr hpOne) hu.1)).ne')
    · exact fun _ _ => Or.inr hc
  have hi1 : (∫ u in (0 : ℝ)..1,
      Real.rpow (p*(1-u)/(p+(1-p)*u)) c) ≤ 1 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hcont.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun u hu => (hrange u hu).2)
    simpa using hm
  have hGain : gain ∈ Icc (0 : ℝ) 1 := by
    dsimp only [gain, I]
    constructor <;> linarith only [hi0, hi1]
  have hB0 : (q / (1 - p)) * (1 - p) * (1 - I) = beta0 := by
    dsimp only [beta0, gain]
    field_simp
  have hB1 : ((1 - q) / (1 - p)) * (1 - p) * (1 - I) = (1 - q) * gain := by
    dsimp only [gain]
    field_simp
  have hBackground : q / (1 - p) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq0 hpm.le, (div_le_one hpm).mpr hq.2⟩
  have hLog := maynardSmithHaigh_profile_logarithmic_error_le p (q / (1-p)) c
    ⟨hp.1,hpOne⟩ hBackground hc
  change 0 ≤ leading - (q/(1-p))*(1-p)*(1-I) ∧
    leading - (q/(1-p))*(1-p)*(1-I) ≤ c^2*(q/(1-p))*(1-p)/p at hLog
  rw [hB0] at hLog
  have hCancel : c^2*(q/(1-p))*(1-p)/p = c^2*q/p := by
    field_simp
  rw [hCancel] at hLog
  have hBeta0 : 0 ≤ beta0 := mul_nonneg hq0 hGain.1
  have hLeading : 0 ≤ leading := by linarith only [hLog.1,hBeta0]
  have hSq : beta0^2 ≤ leading^2 :=
    (sq_le_sq₀ hBeta0 hLeading).mpr (by linarith only [hLog.1])
  have hError : 0 ≤ 2*leading-H beta0 ∧
      2*leading-H beta0 ≤ 2*c^2*q/p+2*leading^2 := by
    dsimp only [H]
    have hTwice : 2*c^2*q/p = 2*(c^2*q/p) := by ring
    rw [hTwice]
    constructor <;> nlinarith only [hLog.1,hLog.2,sq_nonneg beta0,hSq]
  have hAverage (x : ℝ) : average x = H x * gain * (2-gain) := by
    dsimp only [average,H]
    ring
  have hFactor : 0 ≤ gain*(2-gain) ∧ gain*(2-gain) ≤ 1 := by
    constructor
    · exact mul_nonneg hGain.1 (by linarith only [hGain.2])
    · nlinarith only [sq_nonneg (1-gain)]
  have hHq : 0 ≤ H q := mul_nonneg (mul_nonneg (by norm_num) hq0)
    (sub_nonneg.mpr hq1)
  have hDecrease : average q ≤ H q := by
    rw [hAverage]
    nlinarith only [mul_nonneg hHq (sub_nonneg.mpr hFactor.2)]
  have hPoly : (∫ x in p..(1-p), H x) =
      (1:ℝ)/3-2*p^2+(4/3:ℝ)*p^3 := by
    have hEq : H = fun x : ℝ => 2*x-2*x^2 := by funext x; dsimp only [H]; ring
    rw [hEq, intervalIntegral.integral_sub (f := fun x : ℝ => 2*x)
      (g := fun x : ℝ => 2*x^2)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_id,integral_pow]
    ring
  have hIntegral : (∫ x in p..(1-p), average x) =
      gain*(2-gain)*((1:ℝ)/3-2*p^2+(4/3:ℝ)*p^3) := by
    calc
      (∫ x in p..(1-p), average x) =
          ∫ x in p..(1-p), (gain*(2-gain))*H x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [hAverage]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul,hPoly]
  have hTruncate : 0 ≤ gain*(2-gain)/3-(∫ x in p..(1-p), average x) ∧
      gain*(2-gain)/3-(∫ x in p..(1-p), average x) ≤ 2*p^2 := by
    rw [hIntegral]
    have hRem : 0 ≤ 2*p^2-(4/3:ℝ)*p^3 ∧
        2*p^2-(4/3:ℝ)*p^3 ≤ 2*p^2 := by
      constructor
      · have : 0 ≤ p^2*(2-(4/3:ℝ)*p) :=
          mul_nonneg (sq_nonneg p) (by linarith [hp.2])
        nlinarith only [this]
      · have : 0 ≤ p^3 := pow_nonneg hp.1.le 3
        linarith only [this]
    have hProduct0 := mul_nonneg hFactor.1 hRem.1
    have hProduct1 := mul_le_of_le_one_left hRem.1 hFactor.2
    constructor <;> nlinarith only [hProduct0,hProduct1,hRem.2]
  exact ⟨hGain,hB0,hB1,hError,hAverage q,hDecrease,hIntegral,hTruncate⟩

end Rhone.Diffusion
