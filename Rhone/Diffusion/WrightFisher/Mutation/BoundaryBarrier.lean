/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularized logarithm barrier at the critical mutation threshold -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Set

theorem wrightFisher_regularizedLog_barrier
    (s theta1 theta2 eps : ℝ) (h1 : 1 ≤ theta1)
    (h2 : 0 ≤ theta2) (heps : 0 < eps) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        f z = Real.log (1 + eps) - Real.log (z + eps)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        wfSelectionMutationGenerator s theta1 theta2 f z ≤ |s| + theta2 / 2) := by
  let g : ℝ → ℝ := fun y => eps + y * Real.smoothTransition (2 * y / eps + 2)
  have hgpos (y : ℝ) : 0 < g y := by
    by_cases hy : 0 ≤ y
    · exact add_pos_of_pos_of_nonneg heps
        (mul_nonneg hy (Real.smoothTransition.nonneg _))
    · by_cases hy' : -eps < y
      · have hh := mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one (2 * y / eps + 2))
          (le_of_not_ge hy)
        dsimp only [g]
        nlinarith
      · have hh : 2 * y / eps + 2 ≤ 0 := by
          have : 2 * y / eps ≤ -2 := (div_le_iff₀ heps).mpr (by linarith)
          linarith
        simp only [g, Real.smoothTransition.zero_of_nonpos hh, mul_zero, add_zero]
        exact heps
  have hgc : ContDiff ℝ 2 g := by
    apply ContDiff.add contDiff_const
    apply ContDiff.mul contDiff_id
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  let f : ℝ → ℝ := fun y => Real.log (1 + eps) - Real.log (g y)
  have hfc : ContDiff ℝ 2 f := contDiff_const.sub (hgc.log fun y => (hgpos y).ne')
  have heq (z : ℝ) (hz : -eps / 2 < z) :
      f z = Real.log (1 + eps) - Real.log (z + eps) := by
    have hh : 1 ≤ 2 * z / eps + 2 := by
      have : -1 ≤ 2 * z / eps := (le_div_iff₀ heps).mpr (by linarith)
      linarith
    simp only [f, g, Real.smoothTransition.one_of_one_le hh, mul_one]
    rw [add_comm eps z]
  have hlog (z : ℝ) (hz : z + eps ≠ 0) :
      HasDerivAt (fun y : ℝ => Real.log (1 + eps) - Real.log (y + eps))
        (-(z + eps)⁻¹) z := by
    convert (((hasDerivAt_id z).add_const eps).log hz).const_sub (Real.log (1+eps)) using 1 <;>
      simp [one_div]
  refine ⟨f, hfc, ?_, ?_⟩
  · intro z hz
    exact heq z (by linarith [hz.1])
  · intro z hz
    have hzp : 0 < z + eps := add_pos_of_nonneg_of_pos hz.1 heps
    have hEq : f =ᶠ[𝓝 z] (fun y : ℝ => Real.log (1 + eps) - Real.log (y + eps)) := by
      filter_upwards [eventually_gt_nhds (show -eps / 2 < z by linarith [hz.1])] with y hy
      exact heq y hy
    have hd : deriv f z = -(z + eps)⁻¹ := hEq.deriv_eq.trans (hlog z hzp.ne').deriv
    have hdeq : deriv f =ᶠ[𝓝 z] (fun y : ℝ => -(y + eps)⁻¹) := by
      filter_upwards [hEq.deriv, eventually_gt_nhds (show -eps < z by linarith [hz.1])]
        with y hy hy'
      exact hy.trans (hlog y (by linarith)).deriv
    have hsecond : HasDerivAt (fun y : ℝ => -(y + eps)⁻¹) ((z + eps) ^ 2)⁻¹ z := by
      convert (((hasDerivAt_id z).add_const eps).inv hzp.ne').neg using 1 <;> try rfl
      change ((z + eps) ^ 2)⁻¹ = -(-1 / (z + eps) ^ 2)
      rw [neg_div, neg_neg, one_div]
    have hd2 : deriv (deriv f) z = ((z + eps) ^ 2)⁻¹ :=
      hdeq.deriv_eq.trans hsecond.deriv
    have hmut :
        z * (1 - z) / 2 / (z + eps) ^ 2 -
          theta1 * (1 - z) / 2 / (z + eps) ≤ 0 := by
      have hh : 0 ≤ (theta1 - 1) * z + theta1 * eps := by
        have ht : 0 ≤ theta1 := zero_le_one.trans h1
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hz.1) (mul_nonneg ht heps.le)
      have hid : z * (1-z) / 2 / (z+eps)^2 - theta1 * (1-z) / 2 / (z+eps) =
          -((1-z) * ((theta1-1)*z+theta1*eps)) / (2*(z+eps)^2) := by
        field_simp
        ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hz.2) hh)) (by positivity)
    have hsel : -s * (z / (z + eps)) * (1 - z) ≤ |s| := by
      have hzratio : 0 ≤ z / (z + eps) := div_nonneg hz.1 hzp.le
      have hzratio1 : z / (z + eps) ≤ 1 := (div_le_one hzp).mpr (by linarith)
      have hzprod : z / (z + eps) * (1 - z) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hzratio (sub_nonneg.mpr hz.2),
          (mul_le_mul hzratio1 (by linarith [hz.1] : 1-z ≤ 1)
            (sub_nonneg.mpr hz.2) zero_le_one).trans_eq (one_mul 1)⟩
      calc
        -s * (z / (z + eps)) * (1 - z) = -s * (z / (z + eps) * (1-z)) := by ring
        _ ≤ |s| * (z / (z + eps) * (1-z)) :=
          mul_le_mul_of_nonneg_right (neg_le_abs s) hzprod.1
        _ ≤ |s| := mul_le_of_le_one_right (abs_nonneg s) hzprod.2
    have hmut2 : theta2 * z / 2 / (z + eps) ≤ theta2 / 2 := by
      apply (div_le_iff₀ hzp).mpr
      nlinarith [mul_nonneg h2 heps.le]
    have hformula : wfSelectionMutationGenerator s theta1 theta2 f z =
        -s * (z / (z + eps)) * (1 - z) +
        (z * (1 - z) / 2 / (z + eps) ^ 2 - theta1 * (1 - z) / 2 / (z + eps)) +
        theta2 * z / 2 / (z + eps) := by
      rw [wfSelectionMutationGenerator, wfGenerator, hd, hd2]
      ring
    linarith

end Rhone.Diffusion
