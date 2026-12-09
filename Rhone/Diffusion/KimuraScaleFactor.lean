/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.KimuraBoundaryProblem
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth Kimura scale factor and signed comparison -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Set

theorem kimuraFixationFn_exists_contDiff_factor (s : ℝ) :
    ∃ d : ℝ → ℝ, ContDiff ℝ 2 d ∧
      ∀ y : ℝ, y * d y = kimuraFixationFn s y := by
  have ha (z : ℝ) : AnalyticAt ℝ (kimuraFixationFn s) z := by
    by_cases hs : s = 0
    · subst s
      rw [kimuraFixationFn_zero_left]
      exact analyticAt_id
    · rw [kimuraFixationFn_of_ne hs]
      unfold kimuraFixation
      fun_prop
  obtain ⟨d, hd0, he⟩ := (ha 0).exists_eq_sum_add_pow_mul 1
  have hf (y : ℝ) : y * d y = kimuraFixationFn s y := by
    simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, mul_zero, iteratedDeriv_zero, kimuraFixationFn_zero, zero_add,
      pow_one, smul_eq_mul] using (he y).symm
  have hd (z : ℝ) : AnalyticAt ℝ d z := by
    by_cases hz : z = 0
    · subst z
      exact hd0
    · have hq : AnalyticAt ℝ (fun y => kimuraFixationFn s y / y) z :=
        (ha z).div analyticAt_id hz
      apply hq.congr
      filter_upwards [eventually_ne_nhds hz] with y hy
      exact (div_eq_iff hy).mpr (by simpa only [mul_comm] using (hf y).symm)
  exact ⟨d, contDiff_iff_contDiffAt.mpr (fun z => (hd z).contDiffAt), hf⟩

theorem kimuraFixationFn_selection_comparison (s y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ s * y * kimuraFixationFn s y +
      y * deriv (kimuraFixationFn s) y - kimuraFixationFn s y := by
  by_cases hs : s = 0
  · subst s
    rw [kimuraFixationFn_zero_left]
    simp
  let F : ℝ → ℝ := fun a => a - 1 + (a + 1) * Real.exp (-(2*a))
  have hFd (a : ℝ) : HasDerivAt F (1 - (2*a+1) * Real.exp (-(2*a))) a := by
    have hl : HasDerivAt (fun b : ℝ => -(2*b)) (-2) a := by
      simpa using ((hasDerivAt_id a).const_mul 2).fun_neg
    convert ((hasDerivAt_id a).sub_const 1).add
      (((hasDerivAt_id a).add_const 1).mul hl.exp) using 1
    · funext z
      dsimp only [F, Pi.add_apply, Pi.mul_apply, id_eq]
    · simp only [id_eq]
      ring
  have hFnonneg (a : ℝ) : 0 ≤ deriv F a := by
    rw [(hFd a).deriv]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*a))
      (Real.exp_pos (-(2*a))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
    linarith
  have hmono : Monotone F := monotone_of_deriv_nonneg
    (fun a => (hFd a).differentiableAt) hFnonneg
  have hF0 : F 0 = 0 := by simp [F]
  have hd (z : ℝ) : HasDerivAt (kimuraFixationFn s)
      (2 * s * Real.exp (-(2*s*z)) / (1 - Real.exp (-(2*s)))) z := by
    rw [kimuraFixationFn_of_ne hs]
    unfold kimuraFixation
    have hl : HasDerivAt (fun z : ℝ => -(2*s*z)) (-(2*s)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2*s)).fun_neg
    convert ((hl.exp).const_sub 1).div_const (1 - Real.exp (-(2*s))) using 1
    ring
  have hrepr : s * y * kimuraFixationFn s y +
      y * deriv (kimuraFixationFn s) y - kimuraFixationFn s y =
        F (s*y) / (1 - Real.exp (-(2*s))) := by
    rw [(hd y).deriv, kimuraFixationFn_of_ne hs]
    unfold kimuraFixation
    dsimp only [F]
    rw [show -(2*(s*y)) = -(2*s*y) by ring]
    ring
  rw [hrepr]
  rcases lt_or_gt_of_ne hs with hsneg | hspos
  · have hnum : F (s*y) ≤ 0 := by
      have he := hmono (mul_nonpos_of_nonpos_of_nonneg hsneg.le hy.1)
      simpa only [hF0] using he
    have hden : 1 - Real.exp (-(2*s)) < 0 := by
      have he : 1 < Real.exp (-(2*s)) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    exact div_nonneg_of_nonpos hnum hden.le
  · have hnum : 0 ≤ F (s*y) := by
      have he := hmono (mul_nonneg hspos.le hy.1)
      simpa only [hF0] using he
    have hden : 0 < 1 - Real.exp (-(2*s)) := by
      have he : Real.exp (-(2*s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    exact div_nonneg hnum hden.le

end Rhone.Diffusion
