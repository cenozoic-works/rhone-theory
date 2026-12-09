/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.Dirichlet

/-!
# Strict polynomial energy and the selected generator nullspace -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

theorem integral_wfSelectionMutationGenerator_wrightMeasureSel_eq_zero_iff
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p : ℝ[X]) :
    ((∫ x, p.eval x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2) = 0) ↔
      p = Polynomial.C (p.coeff 0) := by
  constructor
  · intro hz
    let F : ℝ → ℝ := fun x => x * (1 - x) * p.derivative.eval x * p.derivative.eval x
    have hFc : Continuous F := by dsimp [F]; fun_prop
    have hFn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ F x := by
      have hweight : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
      calc 0 ≤ (x * (1 - x)) * (p.derivative.eval x) ^ 2 :=
            mul_nonneg hweight (sq_nonneg _)
           _ = F x := by dsimp [F]; ring
    have hE : (∫ x, F x ∂wrightMeasureSel sigma theta1 theta2) = 0 := by
      have hd := integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet
        sigma h1 h2 p p
      change _ = -(1 / 2 : ℝ) * ∫ x, F x ∂wrightMeasureSel sigma theta1 theta2 at hd
      rw [hz] at hd
      linarith
    have hratio := integral_wrightMeasureSel_eq_wrightDensitySel sigma h1 h2 F hFc
    rw [hE] at hratio
    have hden := (integral_wrightDensitySel_pos sigma h1 h2).ne'
    have hW : (∫ x in (0 : ℝ)..1, F x * wrightDensitySel sigma theta1 theta2 x) = 0 := by
      have hh := (eq_div_iff hden).mp hratio
      simpa only [zero_mul] using hh.symm
    have hWi : IntervalIntegrable
        (fun x => F x * wrightDensitySel sigma theta1 theta2 x) volume 0 1 :=
      (intervalIntegrable_wrightDensitySel sigma h1 h2).continuousOn_mul hFc.continuousOn
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hW
    have hWn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x => F x * wrightDensitySel sigma theta1 theta2 x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (hFn x ⟨hx.1.le, hx.2.le⟩)
        (wrightDensitySel_pos sigma theta1 theta2 hx.1 hx.2).le
    have hWa := (integral_eq_zero_iff_of_nonneg_ae hWn
      (hWi.1.mono_set Ioo_subset_Ioc_self)).mp hW
    have hFa : F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [hWa, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
      exact (mul_eq_zero.mp hx).resolve_right
        (wrightDensitySel_pos sigma theta1 theta2 hxmem.1 hxmem.2).ne'
    have hFzero : EqOn F (fun _ => 0) (Ioo (0 : ℝ) 1) :=
      Measure.eqOn_Ioo_of_ae_eq volume hFa hFc.continuousOn continuousOn_const
    have hderiv : p.derivative = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
      intro x hx
      have he := hFzero hx
      have hweight : x * (1 - x) ≠ 0 :=
        (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
      have he' : x * (1 - x) * (p.derivative.eval x) ^ 2 = 0 := by
        dsimp [F] at he
        nlinarith [he]
      have hs : (p.derivative.eval x) ^ 2 = 0 := (mul_eq_zero.mp he').resolve_left hweight
      exact sq_eq_zero_iff.mp hs
    exact Polynomial.eq_C_of_derivative_eq_zero hderiv
  · intro hp
    rw [hp]
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv,
      derivative_C, derivative_zero, eval_zero, mul_zero, add_zero, integral_zero]

theorem wfSelectionMutationGenerator_polynomial_nullspace
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p : ℝ[X]) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) x = 0) ↔
      p = Polynomial.C (p.coeff 0) := by
  constructor
  · intro hp
    apply (integral_wfSelectionMutationGenerator_wrightMeasureSel_eq_zero_iff
      sigma h1 h2 p).mp
    apply integral_eq_zero_of_ae
    filter_upwards [mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)] with x hx
    simp only [hp x hx, mul_zero, Pi.zero_apply]
  · intro hp
    rw [hp]
    intro x _
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv,
      derivative_C, derivative_zero, eval_zero, mul_zero, add_zero]

end Rhone.Diffusion
