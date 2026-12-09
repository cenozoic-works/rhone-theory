/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Mutation.Beta
public import Rhone.Diffusion.WrightStationaryDensitySelection
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The normalized selected Wright measure

Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
noncomputable def wrightMeasureSel (sigma theta1 theta2 : ℝ) : Measure ℝ :=
  (ProbabilityTheory.betaMeasure theta1 theta2).tilted
    (fun x => 2 * sigma * x)

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem isProbabilityMeasure_wrightMeasureSel (sigma : ℝ) {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2) :
    IsProbabilityMeasure (wrightMeasureSel sigma theta1 theta2) := by
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  have hr : (ProbabilityTheory.betaMeasure theta1 theta2).restrict (Icc (0 : ℝ) 1) =
      ProbabilityTheory.betaMeasure theta1 theta2 :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2))
  have hi : Integrable (fun x : ℝ => Real.exp (2 * sigma * x))
      (ProbabilityTheory.betaMeasure theta1 theta2) := by
    rw [← hr]
    have hc : Continuous fun x : ℝ => Real.exp (2 * sigma * x) := by fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  exact isProbabilityMeasure_tilted hi

theorem wrightMeasureSel_Icc_compl (sigma theta1 theta2 : ℝ) :
    wrightMeasureSel sigma theta1 theta2 (Icc (0 : ℝ) 1)ᶜ = 0 := by
  exact (tilted_absolutelyContinuous (ProbabilityTheory.betaMeasure theta1 theta2)
    (fun x => 2 * sigma * x)) (betaMeasure_Icc_compl theta1 theta2)

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem integral_wrightMeasureSel_eq_wrightDensitySel
    (sigma : ℝ) {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂wrightMeasureSel sigma theta1 theta2) =
      (∫ x in (0 : ℝ)..1, f x * wrightDensitySel sigma theta1 theta2 x) /
        (∫ x in (0 : ℝ)..1, wrightDensitySel sigma theta1 theta2 x) := by
  have hc : Continuous fun x : ℝ => Real.exp (2 * sigma * x) := by fun_prop
  have hden : (∫ x, Real.exp (2 * sigma * x)
      ∂ProbabilityTheory.betaMeasure theta1 theta2) =
      (1 / ProbabilityTheory.beta theta1 theta2) *
        ∫ x in (0 : ℝ)..1, wrightDensitySel sigma theta1 theta2 x := by
    simpa only [wrightDensitySel] using
      integral_betaMeasure_eq_wrightDensity h1 h2 (fun x => Real.exp (2 * sigma * x)) hc
  have hnum : (∫ x, Real.exp (2 * sigma * x) * f x
      ∂ProbabilityTheory.betaMeasure theta1 theta2) =
      (1 / ProbabilityTheory.beta theta1 theta2) *
        ∫ x in (0 : ℝ)..1, f x * wrightDensitySel sigma theta1 theta2 x := by
    rw [integral_betaMeasure_eq_wrightDensity h1 h2
      (fun x => Real.exp (2 * sigma * x) * f x) (hc.mul hf)]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold wrightDensitySel
    ring
  have ht : (∫ x, f x ∂wrightMeasureSel sigma theta1 theta2) =
      (∫ x, Real.exp (2 * sigma * x) * f x
        ∂ProbabilityTheory.betaMeasure theta1 theta2) /
        (∫ x, Real.exp (2 * sigma * x)
          ∂ProbabilityTheory.betaMeasure theta1 theta2) := by
    rw [wrightMeasureSel, integral_tilted]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div]
  rw [ht, hnum, hden]
  have hb : ProbabilityTheory.beta theta1 theta2 ≠ 0 :=
    (ProbabilityTheory.beta_pos h1 h2).ne'
  have hz : (∫ x in (0 : ℝ)..1, wrightDensitySel sigma theta1 theta2 x) ≠ 0 :=
    (integral_wrightDensitySel_pos sigma h1 h2).ne'
  field_simp [hb, hz]

end Rhone.Diffusion
