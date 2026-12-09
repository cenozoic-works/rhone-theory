/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightStationaryDensity
public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality
public import Rhone.Analysis.HausdorffMoment
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Beta measure and the neutral mutation generator

Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

theorem betaMeasure_Icc_compl (theta1 theta2 : ℝ) :
    ProbabilityTheory.betaMeasure theta1 theta2 (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [ProbabilityTheory.betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  by_cases hx0 : x ≤ 0
  · exact ProbabilityTheory.betaPDF_eq_zero_of_nonpos hx0
  · have hx1 : 1 ≤ x := by
      by_contra h
      exact hx ⟨(lt_of_not_ge hx0).le, (lt_of_not_ge h).le⟩
    exact ProbabilityTheory.betaPDF_eq_zero_of_one_le hx1

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem integral_betaMeasure_eq_wrightDensity {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂ProbabilityTheory.betaMeasure theta1 theta2) =
      (1 / ProbabilityTheory.beta theta1 theta2) *
        ∫ x in (0 : ℝ)..1, f x * wrightDensity theta1 theta2 x := by
  have hfi : IntervalIntegrable (fun x => f x * wrightDensity theta1 theta2 x) volume 0 1 :=
    (intervalIntegrable_wrightDensity h1 h2).continuousOn_mul hf.continuousOn
  have hfi' : IntegrableOn (fun x => f x * wrightDensity theta1 theta2 x) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hfi).mono_set
      Ioo_subset_Ioc_self
  have hp : ∀ x, 0 ≤ ProbabilityTheory.betaPDFReal theta1 theta2 x := by
    intro x
    by_cases hx : 0 < x ∧ x < 1
    · exact (ProbabilityTheory.betaPDFReal_pos hx.1 hx.2 h1 h2).le
    · simp [ProbabilityTheory.betaPDFReal, hx]
  have hm : Measurable (ProbabilityTheory.betaPDF theta1 theta2) :=
    (ProbabilityTheory.measurable_betaPDFReal theta1 theta2).ennreal_ofReal
  have ht : ∀ᵐ x : ℝ, ProbabilityTheory.betaPDF theta1 theta2 x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  calc
    (∫ x, f x ∂ProbabilityTheory.betaMeasure theta1 theta2) =
        ∫ x, ProbabilityTheory.betaPDFReal theta1 theta2 x * f x := by
      rw [ProbabilityTheory.betaMeasure,
        integral_withDensity_eq_integral_toReal_smul hm ht]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [ProbabilityTheory.betaPDF, ENNReal.toReal_ofReal (hp x), smul_eq_mul]
    _ = ∫ x, (Ioo (0 : ℝ) 1).indicator
        (fun y => (1 / ProbabilityTheory.beta theta1 theta2) *
          (f y * wrightDensity theta1 theta2 y)) x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : 0 < x ∧ x < 1
      · rw [Set.indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from hx)]
        simp only [ProbabilityTheory.betaPDFReal, ite_eq_left hx]
        unfold wrightDensity
        ring
      · rw [Set.indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from hx)]
        simp only [ProbabilityTheory.betaPDFReal, ite_eq_right hx, zero_mul]
    _ = (1 / ProbabilityTheory.beta theta1 theta2) *
        ∫ x in Ioo (0 : ℝ) 1, f x * wrightDensity theta1 theta2 x := by
      rw [integral_indicator measurableSet_Ioo]
      exact integral_const_mul_of_integrable hfi'
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem integral_wfSelectionMutationGenerator_betaMeasure {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2) (p : ℝ[X]) :
    (∫ x, wfSelectionMutationGenerator 0 theta1 theta2
      (fun z => p.eval z) x ∂ProbabilityTheory.betaMeasure theta1 theta2) = 0 := by
  have he : (fun x => wfSelectionMutationGenerator 0 theta1 theta2
      (fun z => p.eval z) x) =
      fun x => x * (1 - x) / 2 * (p.derivative.derivative).eval x +
        (theta1 * (1 - x) - theta2 * x) / 2 * p.derivative.eval x := by
    funext x
    rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    simp
  have hc : Continuous fun x => wfSelectionMutationGenerator 0 theta1 theta2
      (fun z => p.eval z) x := by
    rw [he]
    fun_prop
  rw [integral_betaMeasure_eq_wrightDensity h1 h2 _ hc]
  have he' : ∀ x, wfSelectionMutationGenerator 0 theta1 theta2
      (fun z => p.eval z) x = wfGeneratorMut theta1 theta2 (fun z => p.eval z) x := by
    intro x
    simp [wfSelectionMutationGenerator, wfGeneratorMut]
  simp_rw [he']
  rw [integral_wfGeneratorMut_polynomial_mul_wrightDensity h1 h2 p, mul_zero]

theorem wfMutation_moment_recurrence (theta1 theta2 : ℝ)
    {mu : Measure ℝ} [IsProbabilityMeasure mu]
    (hmu : mu (Icc (0 : ℝ) 1)ᶜ = 0)
    (hA : ∀ p : ℝ[X],
      (∫ x, wfSelectionMutationGenerator 0 theta1 theta2
        (fun z => p.eval z) x ∂mu) = 0) (n : ℕ) :
    ((n : ℝ) + theta1 + theta2) * (∫ x, x ^ (n + 1) ∂mu) =
      ((n : ℝ) + theta1) * (∫ x, x ^ n ∂mu) := by
  have hrestrict : mu.restrict (Icc (0 : ℝ) 1) = mu :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hmu)
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) mu := by
    intro k
    rw [← hrestrict]
    exact (continuous_id.pow k).continuousOn.integrableOn_compact isCompact_Icc
  have he : (fun x => wfSelectionMutationGenerator 0 theta1 theta2
      (fun z => (X ^ (n + 1) : ℝ[X]).eval z) x) =
      fun x => ((n : ℝ) + 1) / 2 *
        (((n : ℝ) + theta1) * x ^ n -
          ((n : ℝ) + theta1 + theta2) * x ^ (n + 1)) := by
    funext x
    rw [wfSelectionMutationGenerator_monomial]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, neg_zero, zero_mul,
      wfMomentRate]
    ring
  have hm := hA (X ^ (n + 1))
  rw [he, integral_const_mul,
    integral_sub ((hint n).const_mul _) ((hint (n + 1)).const_mul _),
    integral_const_mul, integral_const_mul] at hm
  have hn : ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hm' := (mul_eq_zero.mp hm).resolve_left hn
  linarith

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem eq_betaMeasure_of_wfMutation_annihilator {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu : Measure ℝ} [IsProbabilityMeasure mu]
    (hmu : mu (Icc (0 : ℝ) 1)ᶜ = 0)
    (hA : ∀ p : ℝ[X],
      (∫ x, wfSelectionMutationGenerator 0 theta1 theta2
        (fun z => p.eval z) x ∂mu) = 0) :
    mu = ProbabilityTheory.betaMeasure theta1 theta2 := by
  have := ProbabilityTheory.isProbabilityMeasureBeta h1 h2
  have hb := betaMeasure_Icc_compl theta1 theta2
  apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq hmu hb
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := wfMutation_moment_recurrence theta1 theta2 hmu hA n
    have hn := wfMutation_moment_recurrence theta1 theta2 hb
      (integral_wfSelectionMutationGenerator_betaMeasure h1 h2) n
    have hc : (n : ℝ) + theta1 + theta2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hc
    rw [hm, hn, ih]

end Rhone.Diffusion
