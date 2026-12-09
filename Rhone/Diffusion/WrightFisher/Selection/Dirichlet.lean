/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.StationaryCharacterization

/-!
# Polynomial Dirichlet identity for the selected Wright measure -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

theorem wfSelectionMutationGenerator_polynomial_mul
    (sigma theta1 theta2 : ℝ) (p q : ℝ[X]) (x : ℝ) :
    wfSelectionMutationGenerator sigma theta1 theta2 (fun z => (p * q).eval z) x =
      p.eval x * wfSelectionMutationGenerator sigma theta1 theta2 (fun z => q.eval z) x +
        q.eval x * wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) x +
        x * (1 - x) * p.derivative.eval x * q.derivative.eval x := by
  simp only [wfSelectionMutationGenerator]
  rw [wfGenerator_eval (p * q), wfGenerator_eval q, wfGenerator_eval p]
  rw [Polynomial.deriv (p * q), Polynomial.deriv q, Polynomial.deriv p]
  simp only [derivative_mul, derivative_add, eval_add, eval_mul]
  ring

theorem integral_wfSelectionMutationGenerator_wrightMeasureSel_symm
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p q : ℝ[X]) :
    (∫ x, p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => q.eval z) x ∂wrightMeasureSel sigma theta1 theta2) =
      ∫ x, q.eval x * wfSelectionMutationGenerator sigma theta1 theta2
        (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2 := by
  have := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable f (wrightMeasureSel sigma theta1 theta2) := by
    have hr : (wrightMeasureSel sigma theta1 theta2).restrict (Icc (0 : ℝ) 1) =
        wrightMeasureSel sigma theta1 theta2 :=
      Measure.restrict_eq_self_of_ae_mem
        (mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2))
    rw [← hr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  have hAc (r : ℝ[X]) : Continuous (wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => r.eval z)) := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => r.eval z) x)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  have hanti : ∀ r : ℝ[X], ∃ u : ℝ[X], u.derivative = r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [derivative_add, hu, hv]⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (a / (n + 1 : ℝ)), ?_⟩
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨u, hu⟩ := hanti (p * q.derivative - q * p.derivative)
  have he (x : ℝ) : wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => u.eval z) x =
      p.eval x * wfSelectionMutationGenerator sigma theta1 theta2 (fun z => q.eval z) x -
        q.eval x * wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) x := by
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv, hu,
      derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul]
    ring
  have hzero := integral_wfSelectionMutationGenerator_wrightMeasureSel sigma h1 h2 u
  simp_rw [he] at hzero
  rw [integral_sub
    (f := fun x => p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => q.eval z) x)
    (g := fun x => q.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x) (hi _ (p.continuous.mul (hAc q)))
    (hi _ (q.continuous.mul (hAc p)))] at hzero
  exact sub_eq_zero.mp hzero

theorem integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p q : ℝ[X]) :
    (∫ x, p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => q.eval z) x ∂wrightMeasureSel sigma theta1 theta2) =
      -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * p.derivative.eval x * q.derivative.eval x
        ∂wrightMeasureSel sigma theta1 theta2 := by
  have := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable f (wrightMeasureSel sigma theta1 theta2) := by
    have hr : (wrightMeasureSel sigma theta1 theta2).restrict (Icc (0 : ℝ) 1) =
        wrightMeasureSel sigma theta1 theta2 :=
      Measure.restrict_eq_self_of_ae_mem
        (mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2))
    rw [← hr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  have hAc (r : ℝ[X]) : Continuous (wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => r.eval z)) := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => r.eval z) x)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  have hleft := hi _ (p.continuous.mul (hAc q))
  have hright := hi _ (q.continuous.mul (hAc p))
  have henergy : Integrable
      (fun x : ℝ => x * (1 - x) * p.derivative.eval x * q.derivative.eval x)
      (wrightMeasureSel sigma theta1 theta2) := hi _ (by fun_prop)
  have hzero := integral_wfSelectionMutationGenerator_wrightMeasureSel sigma h1 h2 (p * q)
  simp_rw [wfSelectionMutationGenerator_polynomial_mul] at hzero
  rw [integral_add
    (f := fun x => p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => q.eval z) x + q.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x) (hleft.add hright) henergy,
    integral_add
      (f := fun x => p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
        (fun z => q.eval z) x)
      (g := fun x => q.eval x * wfSelectionMutationGenerator sigma theta1 theta2
        (fun z => p.eval z) x) hleft hright,
    ← integral_wfSelectionMutationGenerator_wrightMeasureSel_symm sigma h1 h2 p q] at hzero
  linarith

theorem integral_wfSelectionMutationGenerator_wrightMeasureSel_nonpos
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p : ℝ[X]) :
    (∫ x, p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2) ≤ 0 := by
  rw [integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet sigma h1 h2 p p]
  have hpos : 0 ≤ ∫ x, x * (1 - x) * p.derivative.eval x * p.derivative.eval x
      ∂wrightMeasureSel sigma theta1 theta2 := by
    apply integral_nonneg_of_ae
    filter_upwards [mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)] with x hx
    have hweight : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    calc 0 ≤ (x * (1 - x)) * (p.derivative.eval x) ^ 2 :=
          mul_nonneg hweight (sq_nonneg _)
         _ = _ := by ring
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hpos

end Rhone.Diffusion
