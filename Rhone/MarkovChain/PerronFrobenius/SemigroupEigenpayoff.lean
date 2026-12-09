/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Semigroup
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact evolution of a generator eigenpayoff -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

theorem RateChain.semigroup_eigenpayoff {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (v : S → ℝ) (c : ℝ)
    (h : ∀ i, ∑ j, R.Q i j * v j = c * v i) (t : ℝ) (i : S) :
    ∑ j, R.semigroup t i j * v j = Real.exp (c * t) * v i := by
  let f (t : ℝ) := ∑ j, R.semigroup t i j * v j
  have hf (s : ℝ) : HasDerivAt f (c * f s) s := by
    have hd := HasDerivAt.fun_sum (u := univ) fun j _ =>
      (R.hasDerivAt_semigroup s i j).mul_const (v j)
    have hEq : (∑ j, (R.semigroup s * R.Q) i j * v j) =
        ∑ k, R.semigroup s i k * (∑ j, R.Q k j * v j) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hEq] at hd
    have hSum : (∑ j, R.semigroup s i j * (∑ k, R.Q j k * v k)) = c * f s := by
      simp only [h, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rwa [hSum] at hd
  let g (s : ℝ) := Real.exp (-c * s) * f s
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have he := ((hasDerivAt_id s).const_mul (-c)).exp
    have hProd := he.mul (hf s)
    convert hProd using 1
    · funext u
      rfl
    · ring
  have hConst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have h0 : g 0 = v i := by simp [g, f, R.semigroup_zero, Matrix.one_apply]
  have hg' : g t = v i := hConst.trans h0
  have hCancel : Real.exp (c * t) * g t = f t := by
    unfold g
    rw [← mul_assoc, ← Real.exp_add]
    simp
  exact hCancel.symm.trans (congrArg (Real.exp (c * t) * ·) hg')

end Rhone.MarkovChain
