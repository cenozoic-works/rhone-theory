/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsMomentInequality

/-! # Supporting polynomials for the five-sample neutral moment cone -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent MeasureTheory Set
open scoped Interval NNReal

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveUpperSupportDenom (q : ℝ) : ℝ := 3 * q ^ 3 + 6 * q ^ 2 + 4 * q + 2

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveUpperSupportA (q : ℝ) : ℝ :=
  q ^ 5 * (4 * q ^ 5 + 8 * q ^ 4 + 12 * q ^ 3 + 9 * q ^ 2 + 6 * q + 3)

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveUpperSupportB (q : ℝ) : ℝ :=
  -q ^ 3 * (4 * q ^ 7 + 8 * q ^ 6 + 12 * q ^ 5 + 16 * q ^ 4 + 20 * q ^ 3 +
    15 * q ^ 2 + 10 * q + 5)

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveUpperSupportC (q : ℝ) : ℝ :=
  7 * q ^ 7 + 14 * q ^ 6 + 12 * q ^ 5 + 10 * q ^ 4 + 8 * q ^ 3 + 6 * q ^ 2 + 4 * q + 2

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveUpperSupportPolynomial (q x : ℝ) : ℝ :=
  fiveUpperSupportA q + fiveUpperSupportB q * x ^ 2 + fiveUpperSupportC q * x ^ 5 -
    fiveUpperSupportDenom q * x ^ 9

private noncomputable def upperResidual (q x : ℝ) : ℝ :=
  (4 * q ^ 8 + 8 * q ^ 7 + 12 * q ^ 6 + 9 * q ^ 5 + 6 * q ^ 4 + 3 * q ^ 3) +
    x * (4 * q ^ 8 + 16 * q ^ 7 + 28 * q ^ 6 + 33 * q ^ 5 + 24 * q ^ 4 +
      15 * q ^ 3 + 6 * q ^ 2) +
    x ^ 2 * (8 * q ^ 7 + 28 * q ^ 6 + 41 * q ^ 5 + 40 * q ^ 4 + 27 * q ^ 3 +
      14 * q ^ 2 + 4 * q) +
    x ^ 3 * (12 * q ^ 6 + 33 * q ^ 5 + 40 * q ^ 4 + 35 * q ^ 3 + 20 * q ^ 2 +
      8 * q + 2) +
    x ^ 4 * (9 * q ^ 5 + 24 * q ^ 4 + 27 * q ^ 3 + 20 * q ^ 2 + 8 * q + 2) +
    x ^ 5 * (6 * q ^ 4 + 15 * q ^ 3 + 14 * q ^ 2 + 8 * q + 2) +
    x ^ 6 * (3 * q ^ 3 + 6 * q ^ 2 + 4 * q + 2)

private theorem fiveUpperSupport_factor (q x : ℝ) :
    fiveUpperSupportPolynomial q x = (x - q) ^ 2 * (1 - x) * upperResidual q x := by
  unfold fiveUpperSupportPolynomial fiveUpperSupportA fiveUpperSupportB
    fiveUpperSupportC fiveUpperSupportDenom upperResidual
  ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem fiveUpperSupport_nonneg {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ fiveUpperSupportPolynomial q x := by
  rw [fiveUpperSupport_factor]
  have h := sub_nonneg.mpr hx'
  unfold upperResidual
  positivity

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem fiveUpperSupport_pos {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hx' : x < 1)
    (hneq : x ≠ q) : 0 < fiveUpperSupportPolynomial q x := by
  rw [fiveUpperSupport_factor]
  have h := sub_pos.mpr hx'
  have hsq : 0 < (x - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)
  unfold upperResidual
  positivity

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem fiveUpperSupport_zeros {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    fiveUpperSupportPolynomial q x = 0 ↔ x = q ∨ x = 1 := by
  constructor
  · intro h
    by_cases hq' : x = q
    · exact Or.inl hq'
    · right
      by_contra! h1
      exact (fiveUpperSupport_pos hq hx (lt_of_le_of_ne hx' h1) hq').ne' h
  · rintro (rfl | rfl) <;> simp [fiveUpperSupport_factor]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_five_clock_strict_upper_support {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    fiveUpperSupportDenom q * clockLaplace ν 10 <
      fiveUpperSupportA q * clockLaplace ν 1 + fiveUpperSupportB q * clockLaplace ν 3 +
        fiveUpperSupportC q * clockLaplace ν 6 := by
  let E (r t : ℝ) := Real.exp (-(r * cumIntensity ν t))
  let F₁ (t : ℝ) := fiveUpperSupportA q * E 1 t
  let F₃ (t : ℝ) := fiveUpperSupportB q * E 3 t
  let F₆ (t : ℝ) := fiveUpperSupportC q * E 6 t
  let F₁₀ (t : ℝ) := fiveUpperSupportDenom q * E 10 t
  let g : ℝ → ℝ := (F₁ + F₃ + F₆) - F₁₀
  have h₁ : IntegrableOn F₁ (Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 1)).const_mul _
  have h₃ : IntegrableOn F₃ (Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 3)).const_mul _
  have h₆ : IntegrableOn F₆ (Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 6)).const_mul _
  have h₁₀ : IntegrableOn F₁₀ (Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI (by norm_num : (1 : ℝ) ≤ 10)).const_mul _
  have hg : IntegrableOn g (Ioi 0) := ((h₁.add h₃).add h₆).sub h₁₀
  have hfactor (t : ℝ) : g t = E 1 t * fiveUpperSupportPolynomial q (E 1 t) := by
    have hpow (r : ℕ) : E r t = E 1 t ^ r := by
      rw [← Real.exp_nat_mul]
      simp only [E, one_mul, mul_neg]
    dsimp [g, F₁, F₃, F₆, F₁₀, fiveUpperSupportPolynomial]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpow 3,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hpow 6,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, hpow 10]
    ring
  let u := cumIntensityInv ν (-Real.log q)
  have hu : 0 ≤ u := (hν.cumIntensityInv_mem _).1
  have hlog : 0 ≤ -Real.log q := (neg_pos.mpr (Real.log_neg hq hq')).le
  have hstrict (t : ℝ) (ht : u < t) : 0 < g t := by
    have h := hν.strictMonoOn hu (hu.trans ht.le) ht
    change cumIntensity ν (cumIntensityInv ν (-Real.log q)) < cumIntensity ν t at h
    rw [hν.cumIntensity_cumIntensityInv hlog] at h
    have hz : E 1 t < q := by
      rw [← Real.exp_log hq]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [hfactor]
    exact mul_pos (Real.exp_pos _) (fiveUpperSupport_pos hq (Real.exp_pos _).le
      (hz.trans hq') (ne_of_lt hz))
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hle : E 1 t ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simpa using hν.cumIntensity_nonneg ht.le)
    rw [hfactor]
    exact mul_nonneg (Real.exp_pos _).le (fiveUpperSupport_nonneg hq.le (Real.exp_pos _).le hle)
  have hpos : 0 < ∫ t in Ioi 0, g t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnon hg]
    have hs : Ioo u (u + 1) ⊆ Function.support g ∩ Ioi 0 := fun t ht =>
      ⟨ne_of_gt (hstrict t ht.1), hu.trans_lt ht.1⟩
    have hv : 0 < volume (Ioo u (u + 1)) := by rw [Real.volume_Ioo]; norm_num
    exact hv.trans_le (measure_mono hs)
  change 0 < ∫ t in Ioi 0, (F₁ + F₃ + F₆) t - F₁₀ t at hpos
  rw [integral_sub ((h₁.add h₃).add h₆) h₁₀] at hpos
  change 0 < (∫ t in Ioi 0, (F₁ + F₃) t + F₆ t) - _ at hpos
  rw [integral_add (h₁.add h₃) h₆] at hpos
  change 0 < (∫ t in Ioi 0, F₁ t + F₃ t) + _ - _ at hpos
  rw [integral_add h₁ h₃] at hpos
  simp only [F₁, F₃, F₆, F₁₀, integral_const_mul] at hpos
  exact sub_pos.mp hpos

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveLowerSupportPolynomial (q x : ℝ) : ℝ :=
  4 * q ^ 7 * x ^ 2 - 7 * q ^ 4 * x ^ 5 + 3 * x ^ 9

private theorem fiveLowerSupport_factor (q x : ℝ) :
    fiveLowerSupportPolynomial q x =
      x ^ 2 * (x - q) ^ 2 *
        (4 * q ^ 5 + 8 * q ^ 4 * x + 12 * q ^ 3 * x ^ 2 +
          9 * q ^ 2 * x ^ 3 + 6 * q * x ^ 4 + 3 * x ^ 5) := by
  unfold fiveLowerSupportPolynomial
  ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem fiveLowerSupport_nonneg {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    0 ≤ fiveLowerSupportPolynomial q x := by
  rw [fiveLowerSupport_factor]
  positivity

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem fiveLowerSupport_zeros {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    fiveLowerSupportPolynomial q x = 0 ↔ x = 0 ∨ x = q := by
  constructor
  · intro he
    by_cases h0 : x = 0
    · exact Or.inl h0
    · by_cases hq' : x = q
      · exact Or.inr hq'
      · have hh : 0 < fiveLowerSupportPolynomial q x := by
          rw [fiveLowerSupport_factor]
          have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
          have hdiff : 0 < (x - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq')
          positivity
        exact False.elim (hh.ne' he)
  · rintro (rfl | rfl) <;> simp [fiveLowerSupport_factor]

private noncomputable def upperRatio (q : ℝ) : ℝ := 1 + q ^ 2 + q ^ 4 / (1 + q)

private theorem upperRatio_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    upperRatio q = (1 - q ^ 5) / (1 - q ^ 2) := by
  have hq₁ : 1 + q ≠ 0 := by positivity
  have hq₂ : 1 - q ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq hq' (by decide))).ne'
  unfold upperRatio
  field_simp [hq₁, hq₂]
  ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_five_clock_principal_pairs {b c : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hc : Real.sqrt b ^ 5 < c) (hc' : c < b) :
    ∃ s t wL wU : ℝ,
      0 < s ∧ s < Real.sqrt b ∧ Real.sqrt b < t ∧ t < 1 ∧
      0 < wL ∧ wL < 1 ∧ 0 < wU ∧ wU < 1 ∧
      wL * t ^ 2 = b ∧ wL * t ^ 5 = c ∧
      wU * s ^ 2 + (1 - wU) = b ∧ wU * s ^ 5 + (1 - wU) = c := by
  let q := Real.sqrt b
  have hq : 0 < q := Real.sqrt_pos.mpr hb
  have hq' : q < 1 := by simpa [q] using Real.sqrt_lt_sqrt hb.le hb'
  have hq₂ : q ^ 2 = b := Real.sq_sqrt hb.le
  have hc₀ : 0 < c := (pow_pos hq 5).trans hc
  let t := (c / b) ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hc₀ hb) _
  have ht₃ : t ^ 3 = c / b := by
    unfold t
    rw [← Real.rpow_mul_natCast (div_pos hc₀ hb).le]
    norm_num
  have ht' : t < 1 := by
    apply (show StrictMono (fun x : ℝ => x ^ (3 : ℕ)) from
      (show Odd (3 : ℕ) by decide).strictMono_pow).lt_iff_lt.mp
    rw [ht₃, one_pow]
    exact (div_lt_one hb).mpr hc'
  have hqt : q < t := by
    apply (show StrictMono (fun x : ℝ => x ^ (3 : ℕ)) from
      (show Odd (3 : ℕ) by decide).strictMono_pow).lt_iff_lt.mp
    rw [ht₃]
    apply (lt_div_iff₀ hb).mpr
    rw [← hq₂]
    convert hc using 1
    ring
  let wL := b / t ^ 2
  have hwL : 0 < wL := div_pos hb (pow_pos ht 2)
  have hwL' : wL < 1 := (div_lt_one (pow_pos ht 2)).mpr
    (hq₂ ▸ pow_lt_pow_left₀ hqt hq.le (by decide : (2 : ℕ) ≠ 0))
  have hbL : wL * t ^ 2 = b := div_mul_cancel₀ _ (pow_pos ht 2).ne'
  have hcL : wL * t ^ 5 = c := by
    calc
      _ = (wL * t ^ 2) * t ^ 3 := by ring
      _ = c := by rw [hbL, ht₃]; field_simp
  let r := (1 - c) / (1 - b)
  have hden : 0 < 1 - b := sub_pos.mpr hb'
  have hF : ContinuousOn upperRatio (Icc 0 q) := by
    unfold upperRatio
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hh : 0 ≤ x := hx.1
    positivity
  have hr0 : upperRatio 0 < r := by
    have hzero : upperRatio 0 = 1 := by norm_num [upperRatio]
    rw [hzero]
    exact (lt_div_iff₀ hden).mpr (by linarith)
  have hrq : r < upperRatio q := by
    rw [upperRatio_eq hq.le hq', hq₂]
    exact div_lt_div_of_pos_right (sub_lt_sub_left hc 1) hden
  obtain ⟨s, hs, hsval⟩ := intermediate_value_Icc hq.le hF ⟨hr0.le, hrq.le⟩
  have hs₀ : 0 < s := by
    apply lt_of_le_of_ne hs.1
    intro hn
    rw [← hn] at hsval
    exact hr0.ne hsval
  have hs' : s < q := by
    apply lt_of_le_of_ne hs.2
    intro hn
    rw [hn] at hsval
    exact hrq.ne' hsval
  have hs₁ : s < 1 := hs'.trans hq'
  have hs₂ : s ^ 2 < b := hq₂ ▸ pow_lt_pow_left₀ hs' hs₀.le (by decide : (2 : ℕ) ≠ 0)
  have hsden : 0 < 1 - s ^ 2 := sub_pos.mpr (hs₂.trans hb')
  let wU := (1 - b) / (1 - s ^ 2)
  have hwU : 0 < wU := div_pos hden hsden
  have hwU' : wU < 1 := (div_lt_one hsden).mpr (by linarith)
  have hbU : wU * s ^ 2 + (1 - wU) = b := by
    have hh : wU * (1 - s ^ 2) = 1 - b := div_mul_cancel₀ _ hsden.ne'
    linarith only [hh, show wU * s ^ 2 + (1 - wU) = 1 - wU * (1 - s ^ 2) by ring]
  have hcU : wU * s ^ 5 + (1 - wU) = c := by
    rw [upperRatio_eq hs₀.le hs₁] at hsval
    have hh := (div_eq_div_iff hsden.ne' hden.ne').mp hsval
    have hmul : wU * (1 - s ^ 5) = 1 - c := by
      unfold wU
      field_simp
      simpa only [mul_comm] using hh
    linarith only [hmul, show wU * s ^ 5 + (1 - wU) = 1 - wU * (1 - s ^ 5) by ring]
  exact ⟨s, t, wL, wU, hs₀, hs', hqt, ht', hwL, hwL', hwU, hwU', hbL, hcL, hbU, hcU⟩

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
def fiveClockPrincipalInterior (b c d : ℝ) : Prop :=
  ∃ s t wL wU : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
    0 < wL ∧ wL < 1 ∧ 0 < wU ∧ wU < 1 ∧
    wL * t ^ 2 = b ∧ wL * t ^ 5 = c ∧
    wU * s ^ 2 + (1 - wU) = b ∧ wU * s ^ 5 + (1 - wU) = c ∧
    wL * t ^ 9 < d ∧ d < wU * s ^ 9 + (1 - wU)

private theorem neutral_five_between_bounds {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0))
    (hA : 0 < clockLaplace ν 1)
    {s t wL wU : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t)
    (hBl : wL * t ^ 2 = clockLaplace ν 3 / clockLaplace ν 1)
    (hCl : wL * t ^ 5 = clockLaplace ν 6 / clockLaplace ν 1)
    (hBu : wU * s ^ 2 + (1 - wU) = clockLaplace ν 3 / clockLaplace ν 1)
    (hCu : wU * s ^ 5 + (1 - wU) = clockLaplace ν 6 / clockLaplace ν 1) :
    wL * t ^ 9 < clockLaplace ν 10 / clockLaplace ν 1 ∧
      clockLaplace ν 10 / clockLaplace ν 1 < wU * s ^ 9 + (1 - wU) := by
  let A := clockLaplace ν 1
  let D := clockLaplace ν 10
  constructor
  · apply (lt_div_iff₀ hA).mpr
    have hB := (div_eq_iff hA.ne').mp hBl.symm
    have hC := (div_eq_iff hA.ne').mp hCl.symm
    have h := neutral_five_clock_strict_tangent hν hI ht
    rw [hB, hC] at h
    have hf :
        4 * t ^ 7 * (wL * t ^ 2 * A) - 7 * t ^ 4 * (wL * t ^ 5 * A) + 3 * D =
          3 * (D - wL * t ^ 9 * A) := by ring
    linarith only [h, hf]
  · apply (div_lt_iff₀ hA).mpr
    have hden : 0 < fiveUpperSupportDenom s := by
      unfold fiveUpperSupportDenom
      positivity
    apply (mul_lt_mul_iff_of_pos_left hden).mp
    have hB := (div_eq_iff hA.ne').mp hBu.symm
    have hC := (div_eq_iff hA.ne').mp hCu.symm
    have h := neutral_five_clock_strict_upper_support hν hI hs hs'
    rw [hB, hC] at h
    have hzS : fiveUpperSupportPolynomial s s = 0 :=
      (fiveUpperSupport_zeros hs hs.le hs'.le).mpr (Or.inl rfl)
    have hz1 : fiveUpperSupportPolynomial s 1 = 0 :=
      (fiveUpperSupport_zeros hs (by norm_num) le_rfl).mpr (Or.inr rfl)
    unfold fiveUpperSupportPolynomial at hzS hz1
    have hf :
        fiveUpperSupportA s * A +
          fiveUpperSupportB s * ((wU * s ^ 2 + (1 - wU)) * A) +
          fiveUpperSupportC s * ((wU * s ^ 5 + (1 - wU)) * A) =
        fiveUpperSupportDenom s * ((wU * s ^ 9 + (1 - wU)) * A) := by
      linear_combination (wU * A) * hzS + ((1 - wU) * A) * hz1
    exact h.trans_eq hf

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_five_clock_principal_interior {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    let A := clockLaplace ν 1
    0 < A ∧ fiveClockPrincipalInterior (clockLaplace ν 3 / A)
      (clockLaplace ν 6 / A) (clockLaplace ν 10 / A) := by
  let A := clockLaplace ν 1
  let b := clockLaplace ν 3 / A
  let c := clockLaplace ν 6 / A
  obtain ⟨hA, q, hq, hq', hB, hC, hCB⟩ := neutral_four_clock_strict_moments hν hI
  have hbq : b = q ^ 2 := by
    unfold b
    rw [hB]
    exact mul_div_cancel_left₀ _ hA.ne'
  have hb : 0 < b := hbq ▸ pow_pos hq 2
  have hb' : b < 1 := hbq ▸ pow_lt_one₀ hq.le hq' (by decide)
  have hc : Real.sqrt b ^ 5 < c := by
    rw [hbq, Real.sqrt_sq_eq_abs, abs_of_nonneg hq.le]
    apply (lt_div_iff₀ hA).mpr
    simpa only [mul_comm] using hC
  have hc' : c < b := div_lt_div_of_pos_right hCB hA
  obtain ⟨s, t, wL, wU, hs, hs', ht, ht', hwL, hwL', hwU, hwU', hbL, hcL, hbU, hcU⟩ :=
    exists_five_clock_principal_pairs hb hb' hc hc'
  have hst : s < t := hs'.trans ht
  have hbds := neutral_five_between_bounds hν hI hA hs (hst.trans ht') (hs.trans hst)
    hbL hcL hbU hcU
  exact ⟨hA, s, t, wL, wU, hs, hst, ht', hwL, hwL', hwU, hwU', hbL, hcL, hbU, hcU, hbds.1, hbds.2⟩

end Rhone.Statistics.Identifiability
