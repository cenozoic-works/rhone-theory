/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # A local first-jump-moment bound for symmetric trait substitution -/

@[expose] public section

namespace Rhone.Dynamics

private theorem positive_part_sub_neg (x : ℝ) :
    max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem paired_establishment_error (a : ℝ → ℝ) (g C d : ℝ)
    (hpos : |a d - g * d| ≤ C * d ^ 2)
    (hneg : |a (-d) - g * (-d)| ≤ C * d ^ 2) :
    |(max (a d) 0 - max (a (-d)) 0) - g * d| ≤ 2 * C * d ^ 2 := by
  have hlinear : max (g * d) 0 - max (g * (-d)) 0 = g * d := by
    rw [mul_neg, positive_part_sub_neg]
  have hp := (abs_max_sub_max_le_abs (a d) (g * d) 0).trans hpos
  have hn := (abs_max_sub_max_le_abs (a (-d)) (g * (-d)) 0).trans hneg
  calc
    _ = |(max (a d) 0 - max (g * d) 0) -
        (max (a (-d)) 0 - max (g * (-d)) 0)| := by
        exact congrArg abs (by linarith only [hlinear])
    _ ≤ |max (a d) 0 - max (g * d) 0| + |max (a (-d)) 0 - max (g * (-d)) 0| :=
        abs_sub _ _
    _ ≤ _ := by linarith only [hp, hn]

/-- Source: dieckmann_law1996, sec. 4.2, eq. (4.7)–(4.13), pp. 593–594. -/
theorem symmetric_trait_substitution_local_drift_error {ι : Type*}
    (s : Finset ι) (w d : ι → ℝ) (a : ℝ → ℝ) (supply gradient C : ℝ)
    (hsupply : 0 ≤ supply) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : ∀ i ∈ s, |a (d i) - gradient * d i| ≤ C * d i ^ 2)
    (hneg : ∀ i ∈ s, |a (-d i) - gradient * (-d i)| ≤ C * d i ^ 2) :
    |(∑ i ∈ s, supply * w i / 2 * d i * (max (a (d i)) 0 - max (a (-d i)) 0)) -
        ∑ i ∈ s, supply * w i / 2 * gradient * d i ^ 2| ≤
      ∑ i ∈ s, supply * w i * C * |d i| ^ 3 := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ s).trans
  apply Finset.sum_le_sum
  intro i hi
  have hweight : 0 ≤ supply * w i / 2 := by
    exact div_nonneg (mul_nonneg hsupply (hw i hi)) (by positivity)
  rw [show supply * w i / 2 * d i * (max (a (d i)) 0 - max (a (-d i)) 0) -
      supply * w i / 2 * gradient * d i ^ 2 =
      supply * w i / 2 * d i * ((max (a (d i)) 0 - max (a (-d i)) 0) -
        gradient * d i) by ring, abs_mul, abs_mul, abs_of_nonneg hweight]
  calc
    _ ≤ supply * w i / 2 * |d i| * (2 * C * d i ^ 2) :=
      mul_le_mul_of_nonneg_left (paired_establishment_error a gradient C (d i)
        (hpos i hi) (hneg i hi)) (mul_nonneg hweight (abs_nonneg _))
    _ = _ := by rw [← sq_abs (d i)]; ring

end Rhone.Dynamics
