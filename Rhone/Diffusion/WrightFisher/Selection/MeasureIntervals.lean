/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.StationaryMeasure

/-!
# Actual interval masses of the selected Wright measure

Source: durrett2008, 7.17, eq. (7.28), pp. 270–271. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set

/-- Source: durrett2008, 7.17, eq. (7.28), pp. 270–271. -/
theorem wrightMeasureSel_real_Icc_eq_density
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l ≤ u) :
    let Z : ℝ := ∫ x in (0 : ℝ)..1,
      Real.exp (2 * sigma * x) * Real.rpow x (a - 1) * Real.rpow (1 - x) (b - 1)
    (wrightMeasureSel sigma a b).real (Set.Icc l u) =
      (∫ x in l..u, wrightDensitySel sigma a b x) / Z := by
  intro Z
  have hZeq : Z = ∫ x in (0 : ℝ)..1, wrightDensitySel sigma a b x := by
    simp only [Z, wrightDensitySel, wrightDensity, Real.rpow_eq_pow, mul_assoc]
  have hZ : 0 < Z := by
    rw [hZeq]
    exact integral_wrightDensitySel_pos sigma ha hb
  have hB : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let D : ℝ := ∫ x, Real.exp (2*sigma*x) ∂ProbabilityTheory.betaMeasure a b
  have hD : D = (1/ProbabilityTheory.beta a b)*Z := by
    rw [hZeq]
    simpa only [wrightDensitySel] using integral_betaMeasure_eq_wrightDensity ha hb
      (fun x => Real.exp (2*sigma*x)) (by fun_prop)
  have hDpos : 0 < D := by rw [hD]; positivity
  have hPDFm : Measurable (ProbabilityTheory.betaPDF a b) :=
    (ProbabilityTheory.measurable_betaPDFReal a b).ennreal_ofReal
  have hPDFtop : ∀ᵐ x ∂volume.restrict (Icc l u), ProbabilityTheory.betaPDF a b x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hnum : (∫ x in Icc l u, Real.exp (2*sigma*x) ∂ProbabilityTheory.betaMeasure a b) =
      (1/ProbabilityTheory.beta a b)*(∫ x in l..u, wrightDensitySel sigma a b x) := by
    calc
      _ = ∫ x in Icc l u, (ProbabilityTheory.betaPDF a b x).toReal *
          Real.exp (2*sigma*x) := by
        rw [ProbabilityTheory.betaMeasure,
          setIntegral_withDensity_eq_setIntegral_toReal_smul hPDFm hPDFtop _ measurableSet_Icc]
        simp only [smul_eq_mul]
      _ = ∫ x in Ioo l u, (ProbabilityTheory.betaPDF a b x).toReal *
          Real.exp (2*sigma*x) := by
        rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      _ = (1/ProbabilityTheory.beta a b)*∫ x in Ioo l u, wrightDensitySel sigma a b x := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        have hx0 : 0 < x := hl.trans_lt hx.1
        have hx1 : x < 1 := hx.2.trans_le hu
        simp only [ProbabilityTheory.betaPDF]
        rw [ENNReal.toReal_ofReal
          (ProbabilityTheory.betaPDFReal_pos hx0 hx1 ha hb).le,
          ProbabilityTheory.betaPDFReal, ite_eq_left ⟨hx0, hx1⟩]
        unfold wrightDensitySel wrightDensity
        ring
      _ = _ := by
        rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
  have hmass : (wrightMeasureSel sigma a b).real (Icc l u) =
      (∫ x in Icc l u, Real.exp (2*sigma*x) ∂ProbabilityTheory.betaMeasure a b) / D := by
    rw [measureReal_def, wrightMeasureSel, tilted_apply_eq_ofReal_integral]
    rw [ENNReal.toReal_ofReal]
    · exact integral_div D _
    · exact integral_nonneg fun x => div_nonneg (Real.exp_pos _).le hDpos.le
  rw [hmass, hnum, hD]
  field_simp

end Rhone.Diffusion
