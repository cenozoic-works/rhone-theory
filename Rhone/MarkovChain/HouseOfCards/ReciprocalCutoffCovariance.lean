/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.ReciprocalCutoffExpectation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A covariance lower bound controls the reciprocal-test Jensen gap -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.FinChain

open Finset

variable {S : Type*} [Fintype S]

theorem reciprocalCutoff_mean_sub_expect_eq (C : FinChain S) (L : ℝ) (hL : 0 < L)
    (f : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S) :
    let a := C.expect f x
    reciprocalCutoff L a - C.expect (fun y => reciprocalCutoff L (f y)) x =
      (L^2 / (L+a) ^ 2) * C.expect (fun y => (f y - a) ^ 2 / (L + f y)) x := by
  let a := C.expect f x
  let d := L^2 / (L+a) ^ 2
  let g (y : S) := (f y - a) ^ 2 / (L + f y)
  have ha : 0 ≤ a := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _) (hf y)
  have he (y : S) : C.P x y * reciprocalCutoff L (f y) =
      C.P x y * reciprocalCutoff L a + d * (C.P x y * (f y - a)) -
        d * (C.P x y * g y) := by
    rw [reciprocalCutoff_expansion hL ha (hf y)]
    unfold d g
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hzero : (∑ y, C.P x y * (f y - a)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, C.row_sum, one_mul]
    exact sub_self a
  have hconst : (∑ y, C.P x y * reciprocalCutoff L a) = reciprocalCutoff L a := by
    rw [← sum_mul, C.row_sum, one_mul]
  change reciprocalCutoff L a - C.expect (fun y => reciprocalCutoff L (f y)) x = d * C.expect g x
  simp only [expect_apply]
  simp_rw [he, sum_sub_distrib, sum_add_distrib, hconst, ← mul_sum, hzero, mul_zero, add_zero]
  ring

theorem reciprocalCutoff_expect_le (C : FinChain S) (L : ℝ) (hL : 0 < L)
    (f : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S) :
    C.expect (fun y => reciprocalCutoff L (f y)) x ≤ reciprocalCutoff L (C.expect f x) := by
  have h := reciprocalCutoff_mean_sub_expect_eq C L hL f hf x
  dsimp at h
  apply sub_nonneg.mp
  rw [h]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _)
      (div_nonneg (sq_nonneg _) (add_pos_of_pos_of_nonneg hL (hf y)).le))

theorem reciprocalCutoff_mean_sub_expect_ge_cov (C : FinChain S) (L : ℝ) (hL : 0 < L)
    (f D : S → ℝ) (hf : ∀ y, 0 ≤ f y) (x : S)
    (δ v B : ℝ) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hB : 0 < B)
    (hcov : δ * v ≤ C.expect (fun y => (f y - C.expect f x) * D y) x)
    (hden : C.expect (fun y => (L + f y) * (D y) ^ 2) x ≤ B * v) :
    (L^2 / (L + C.expect f x) ^ 2) * (δ^2*v/B) ≤
      reciprocalCutoff L (C.expect f x) - C.expect (fun y => reciprocalCutoff L (f y)) x := by
  rw [reciprocalCutoff_mean_sub_expect_eq C L hL f hf x]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  let a := C.expect f x
  let R := C.expect (fun y => (f y-a) ^ 2/(L+f y)) x
  let T := C.expect (fun y => (L+f y)*(D y) ^ 2) x
  have hR : 0 ≤ R := sum_nonneg fun y _ => mul_nonneg (C.nonneg _ _)
    (div_nonneg (sq_nonneg _) (add_pos_of_pos_of_nonneg hL (hf y)).le)
  have hcs : (C.expect (fun y => (f y - a)*D y) x) ^ 2 ≤ R*T := by
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun y => C.P x y * ((f y - a)*D y))
      (f := fun y => C.P x y * ((f y-a) ^ 2/(L+f y)))
      (g := fun y => C.P x y * ((L+f y)*(D y) ^ 2))
      (fun y _ => mul_nonneg (C.nonneg _ _)
        (div_nonneg (sq_nonneg _) (add_pos_of_pos_of_nonneg hL (hf y)).le))
      (fun y _ => mul_nonneg (C.nonneg _ _) (mul_nonneg
        (add_pos_of_pos_of_nonneg hL (hf y)).le (sq_nonneg _)))
      (fun y _ => by
        have h := (add_pos_of_pos_of_nonneg hL (hf y)).ne'
        field_simp [h]
        nlinarith)
  change δ^2*v/B ≤ R
  rcases hv.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero, zero_div]
    exact hR
  · have hp := (sq_le_sq₀ (mul_nonneg hδ hv) ((mul_nonneg hδ hv).trans hcov)).2 hcov
    have hh : (δ^2*v)*v ≤ (R*B)*v := calc
      _ = (δ * v) ^ 2 := by ring
      _ ≤ R*T := hp.trans hcs
      _ ≤ R*(B * v) := mul_le_mul_of_nonneg_left hden hR
      _ = _ := by ring
    exact (div_le_iff₀ hB).2 (le_of_mul_le_mul_right hh hpos)

end Rhone.MarkovChain.FinChain
