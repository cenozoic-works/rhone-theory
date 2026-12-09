/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighLogarithmicProfile

/-! # Relative diversity in the literal source background frequency. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter
open scoped Topology
/--
Source: maynard_smith_haigh1974, “sec. 2, p. 24; maynard_smith_haigh1974, sec. 3, p. 28, eq. (27)”. -/
theorem maynardSmithHaigh_source_relative_diversity_error_le
    (p a r s : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 < s) :
    let c : ℝ := 2 * r / s
    let beta : ℝ := a * (1 - p) *
      (1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c)
    let H : ℝ → ℝ := fun x => 2 * x * (1 - x)
    let leading : ℝ := c * a * Real.log (1 / p)
    let sourceLeading : ℝ := 2 * r * Real.log (1 / p) / (s * (1 - a))
    let error : ℝ := (2 * c ^ 2 * a * (1 - p) / p + 2 * leading ^ 2) / H a
    0 < H a ∧ 0 ≤ sourceLeading - H beta / H a ∧
      sourceLeading - H beta / H a ≤ error := by
  intro c beta H leading sourceLeading error
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) hr) hs.le
  have hpOne : p ≤ 1 := hp.2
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
  have hBeta : 0 ≤ beta :=
    mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr hi1)
  have hLog := maynardSmithHaigh_profile_logarithmic_error_le p a c hp
    ⟨ha.1.le,ha.2.le⟩ hc
  have hLogError : 0 ≤ leading-beta ∧
      leading-beta ≤ c^2*a*(1-p)/p := hLog
  have hLe : beta ≤ leading := by linarith only [hLogError.1]
  have hLeading : 0 ≤ leading := hBeta.trans hLe
  have hSq : beta^2 ≤ leading^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hLe) (add_nonneg hBeta hLeading)]
  have hAbsolute : 0 ≤ 2*leading-H beta ∧
      2*leading-H beta ≤ 2*c^2*a*(1-p)/p+2*leading^2 := by
    dsimp only [H]
    constructor
    · nlinarith only [hLogError.1,sq_nonneg beta]
    · rw [show 2*c^2*a*(1-p)/p = 2*(c^2*a*(1-p)/p) by ring]
      nlinarith only [hLogError.2,hSq]
  have hHa : 0 < H a := by
    dsimp only [H]
    exact mul_pos (mul_pos (by norm_num) ha.1) (sub_pos.mpr ha.2)
  have hIdentity : sourceLeading = 2*leading/H a := by
    dsimp only [sourceLeading,leading,c,H]
    field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne',hs.ne']
  have hNormalize : sourceLeading-H beta/H a = (2*leading-H beta)/H a := by
    rw [sub_div,← hIdentity]
  refine ⟨hHa,?_,?_⟩
  · rw [hNormalize]
    exact div_nonneg hAbsolute.1 hHa.le
  · rw [hNormalize]
    exact div_le_div_of_nonneg_right hAbsolute.2 hHa.le
end Rhone.Diffusion
