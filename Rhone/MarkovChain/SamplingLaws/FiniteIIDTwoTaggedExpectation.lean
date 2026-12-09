/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCount

/-! # Two tagged replacements of finite independent draws -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

omit [Fintype I] [Fintype Z] in
private theorem update_two_tag_comm (y : I → Z) (i j : I) (w : Z) (hij : i ≠ j) :
    Function.update (Function.update y i w) j w =
      Function.update (Function.update y j w) i w :=
  Function.update_comm hij w w y

theorem iidExpect_mul_two_tagged_update (q a : Z → ℝ) (hq : ∑ z, q z = 1)
    (i j : I) (hij : i ≠ j) (w : Z) (f : (I → Z) → ℝ) :
    iidExpect q (fun y => a (y i) * a (y j) *
      f (Function.update (Function.update y i w) j w)) =
        (∑ z, q z * a z) ^ 2 * iidExpect q
          (fun y => f (Function.update (Function.update y i w) j w)) := by
  let g (y : I → Z) := a (y j) * f (Function.update y j w)
  have hleft (y : I → Z) : a (y i) * g (Function.update y i w) =
      a (y i) * a (y j) * f (Function.update (Function.update y i w) j w) := by
    simp only [g, Function.update_of_ne hij.symm, mul_assoc]
  have hfirst := iidExpect_mul_tagged_update q a hq i w g
  simp_rw [hleft] at hfirst
  rw [hfirst]
  have hsecond := iidExpect_mul_tagged_update q a hq j w
    (fun y => f (Function.update y i w))
  simp_rw [← update_two_tag_comm _ i j w hij] at hsecond
  have he (y : I → Z) : g (Function.update y i w) =
      a (y j) * f (Function.update (Function.update y i w) j w) := by
    simp only [g, Function.update_of_ne hij.symm]
  simp_rw [he, hsecond, pow_two, mul_assoc]

theorem iidExpect_indicator_eq_two_tagged_update [DecidableEq Z] (q : Z → ℝ) (hq : ∑ z, q z = 1)
    (i j : I) (hij : i ≠ j) (w : Z) (f : (I → Z) → ℝ) :
    iidExpect q (fun y => (if y i = w then 1 else 0) * (if y j = w then 1 else 0) * f y) =
        (q w)^2 * iidExpect q (fun y => f (Function.update (Function.update y i w) j w)) := by
  let a (z : Z) : ℝ := if z = w then 1 else 0
  have h := iidExpect_mul_two_tagged_update q a hq i j hij w f
  have he (y : I → Z) :
      a (y i) * a (y j) * f (Function.update (Function.update y i w) j w) =
        a (y i) * a (y j) * f y := by
    by_cases hi : y i = w
    · by_cases hj : y j = w
      · have hi' : Function.update y i w = y := hi ▸ Function.update_eq_self i y
        have hj' : Function.update y j w = y := hj ▸ Function.update_eq_self j y
        rw [hi', hj']
      · simp [a, hj]
    · simp [a, hi]
  simp_rw [he] at h
  simpa only [a, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h

end Rhone.MarkovChain
