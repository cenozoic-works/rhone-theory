/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Ground-state transform for the selected Wright–Fisher generator -/

@[expose] public section

namespace Rhone.Diffusion

open Set

noncomputable def wfSelectionGroundPotential (sigma theta1 theta2 x : ℝ) : ℝ :=
  sigma ^ 2 * (x * (1 - x)) / 2 + sigma * (theta1 * (1 - x) - theta2 * x) / 2

theorem wfSelectionGroundPotential_abs_le
    (sigma : ℝ) {theta1 theta2 x : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |wfSelectionGroundPotential sigma theta1 theta2 x| ≤
      sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 := by
  unfold wfSelectionGroundPotential
  calc
    _ ≤ |sigma ^ 2 * (x * (1 - x)) / 2| +
          |sigma * (theta1 * (1 - x) - theta2 * x) / 2| := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg sigma)
            (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))) (by norm_num))]
        have hxq : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        nlinarith [mul_le_mul_of_nonneg_left hxq (sq_nonneg sigma)]
      · rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        have hd : |theta1 * (1 - x) - theta2 * x| ≤ max theta1 theta2 := by
          apply (abs_sub _ _).trans
          rw [abs_of_nonneg (mul_nonneg h1 (sub_nonneg.mpr hx.2)),
            abs_of_nonneg (mul_nonneg h2 hx.1)]
          calc
            _ ≤ max theta1 theta2 * (1 - x) + max theta1 theta2 * x :=
              add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr hx.2))
                (mul_le_mul_of_nonneg_right (le_max_right ..) hx.1)
            _ = _ := by ring
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (by norm_num)

private theorem hasDerivAt_groundState (sigma x : ℝ) :
    HasDerivAt (fun y => Real.exp (sigma * y)) (sigma * Real.exp (sigma * x)) x := by
  simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id x).const_mul sigma).exp

theorem wfSelectionMutationGenerator_groundState_mul
    (sigma theta1 theta2 : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    wfSelectionMutationGenerator 0 theta1 theta2 (fun y => Real.exp (sigma * y) * f y) x =
      Real.exp (sigma * x) * (wfSelectionMutationGenerator sigma theta1 theta2 f x +
        wfSelectionGroundPotential sigma theta1 theta2 x * f x) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfirst : deriv (fun y => Real.exp (sigma * y) * f y) =
      fun y => sigma * Real.exp (sigma * y) * f y + Real.exp (sigma * y) * deriv f y := by
    funext y
    exact ((hasDerivAt_groundState sigma y).mul (hfd y).hasDerivAt).deriv
  have hedge := hasDerivAt_groundState sigma x
  have hsecond : deriv (deriv (fun y => Real.exp (sigma * y) * f y)) x =
      sigma ^ 2 * Real.exp (sigma * x) * f x +
        2 * sigma * Real.exp (sigma * x) * deriv f x +
        Real.exp (sigma * x) * deriv (deriv f) x := by
    have hh := ((hedge.const_mul sigma).mul (hfd x).hasDerivAt).add
      (hedge.mul (hf.differentiable_deriv_two x).hasDerivAt)
    change HasDerivAt (fun y => sigma * Real.exp (sigma * y) * f y +
      Real.exp (sigma * y) * deriv f y) _ x at hh
    rw [hfirst, hh.deriv]
    ring
  unfold wfSelectionMutationGenerator wfGenerator wfSelectionGroundPotential
  rw [hsecond, hfirst]
  ring

theorem wfSelectionMutationGenerator_groundState
    (sigma theta1 theta2 : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    wfSelectionMutationGenerator sigma theta1 theta2 f x =
      Real.exp (-(sigma * x)) *
          wfSelectionMutationGenerator 0 theta1 theta2 (fun y => Real.exp (sigma * y) * f y) x -
        wfSelectionGroundPotential sigma theta1 theta2 x * f x := by
  rw [wfSelectionMutationGenerator_groundState_mul sigma theta1 theta2 hf, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, add_sub_cancel_right]

end Rhone.Diffusion
