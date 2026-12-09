/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Exact centred cross-products of finite integer observations -/

@[expose] public section
namespace Rhone.Probability.FiniteCenteredMoments
open Finset

def covariance {n : Nat} (x y : Fin n → Int) : Int :=
  (n : Int) * ∑ i, x i * y i - (∑ i, x i) * ∑ i, y i

def variation {n : Nat} (x : Fin n → Int) : Int := covariance x x

theorem centered_product_identity {n : Nat} (x y : Fin n → Int) :
    (∑ i, ((n : Int) * x i - ∑ j, x j) * ((n : Int) * y i - ∑ j, y j)) =
      (n : Int) * covariance x y := by
  calc
    _ = ∑ i, ((n : Int) ^ 2 * (x i * y i) -
        (n : Int) * (∑ j, y j) * x i - (n : Int) * (∑ j, x j) * y i +
        (∑ j, x j) * ∑ j, y j) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
      simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold covariance
      ring

theorem centered_square_identity {n : Nat} (x : Fin n → Int) :
    (∑ i, ((n : Int) * x i - ∑ j, x j) ^ 2) = (n : Int) * variation x := by
  simpa only [variation, pow_two] using centered_product_identity x x

theorem variation_nonneg {n : Nat} (x : Fin n → Int) : 0 ≤ variation x := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : Int)) x
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  unfold variation covariance
  simp only [← pow_two]
  linarith

theorem covariance_squared_le {n : Nat} (x y : Fin n → Int) :
    covariance x y ^ 2 ≤ variation x * variation y := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => (n : Int) * x i - ∑ j, x j)
    (fun i => (n : Int) * y i - ∑ j, y j)
  rw [centered_product_identity, centered_square_identity, centered_square_identity] at h
  by_cases hn : n = 0
  · subst n
    simp [covariance, variation]
  · have hpos : 0 < (n : Int) ^ 2 := by positivity
    apply le_of_mul_le_mul_left (a := (n : Int) ^ 2) _ hpos
    convert h using 1 <;> ring

end Rhone.Probability.FiniteCenteredMoments
