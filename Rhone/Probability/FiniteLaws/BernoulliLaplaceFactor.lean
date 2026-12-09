/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

/-! # A quadratic lower bound on the centred Bernoulli Laplace factor -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

private theorem exp_ge_one_add_quarter_sq {x : ℝ} (hx : |x| ≤ 1) :
    1 + x + x ^ 2 / 4 ≤ Real.exp x := by
  have h := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hh := (abs_le.mp h).1
  have hpow : |x| ^ 3 ≤ x ^ 2 := calc
    _ = |x|^2 * |x| := by ring
    _ ≤ |x|^2 := mul_le_of_le_one_right (sq_nonneg _) hx
    _ = _ := sq_abs x
  nlinarith

theorem bernoulli_centeredLaplace_ge {p s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Real.exp (p * (1 - p) * s ^ 2 / 8) ≤
      Real.exp (s * p) * (1 - p + p * Real.exp (-s)) := by
  have hnp : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have hnp' : 1 - p ≤ 1 := by linarith
  have h₀ : |s * p| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hs hp)]
    exact (mul_le_of_le_one_right hs hp').trans hs'
  have h₁ : |-(s * (1 - p))| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hs hnp)]
    exact (mul_le_of_le_one_right hs hnp').trans hs'
  have hmix : 1 + p*(1-p)*s^2/4 ≤
      (1-p)*Real.exp (s*p) + p*Real.exp (-(s*(1-p))) := calc
    _ = (1-p)*(1+s*p+(s*p)^2/4) + p*(1+(-(s*(1-p)))+(-(s*(1-p)))^2/4) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (exp_ge_one_add_quarter_sq h₀) hnp)
      (mul_le_mul_of_nonneg_left (exp_ge_one_add_quarter_sq h₁) hp)
  let g := p*(1-p)*s^2/8
  have hg : 0 ≤ g := by unfold g; positivity
  have hg' : |g| ≤ 1 := by
    rw [abs_of_nonneg hg]
    have hh : p*(1-p) ≤ 1 := (mul_le_of_le_one_right hp hnp').trans hp'
    have hs2 : s^2 ≤ 1 := by nlinarith
    have hprod : p*(1-p)*s^2 ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg hp hnp) hs2).trans hh
    unfold g
    linarith
  have h := le_abs_self (Real.exp g - 1) |>.trans (Real.abs_exp_sub_one_le hg')
  rw [abs_of_nonneg hg] at h
  calc
    Real.exp g ≤ 1 + p*(1-p)*s^2/4 := by unfold g at h; linarith
    _ ≤ _ := hmix
    _ = _ := by
      have he : Real.exp (-(s * (1-p))) = Real.exp (s*p) * Real.exp (-s) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring

end Rhone.MarkovChain
