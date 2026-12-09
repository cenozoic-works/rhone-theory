/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.WrightFisher

/-! # Centred second and third moments of the finite binomial row -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

private theorem sum_binomRow_cube (n : ℕ) (p : ℝ) :
    (∑ j ∈ range (n + 1), binomRow n p j * (j : ℝ) ^ 3) =
      ((n : ℝ) * p) ^ 3 + 3 * ((n : ℝ) * p) ^ 2 * (1 - p) +
        (n : ℝ) * p * (1 - p) * (1 - 2 * p) := by
  cases n with
  | zero => simp [binomRow]
  | succ n =>
    have h := sum_binomRow_shift n p (fun j => (j : ℝ) ^ 2)
    have h₂ : (∑ j ∈ range (n + 1), binomRow n p j * (((j + 1 : ℕ) : ℝ)) ^ 2) =
        (n : ℝ) * p * (1 - p) + ((n : ℝ) * p) ^ 2 + 2 * ((n : ℝ) * p) + 1 := by
      have ht (j : ℕ) : binomRow n p j * (((j + 1 : ℕ) : ℝ)) ^ 2 =
          binomRow n p j * ((j : ℝ) * j) + 2 * (binomRow n p j * j) + binomRow n p j := by
        push_cast
        ring
      simp_rw [ht, sum_add_distrib, ← mul_sum, sum_binomRow_mul_mul, sum_binomRow_mul,
        sum_binomRow]
    rw [h₂] at h
    simp only [show ∀ j : ℕ, (j : ℝ) ^ 3 = (j : ℝ) * (j : ℝ) ^ 2 from
      fun j => pow_succ' _ _]
    rw [h]
    push_cast
    ring

theorem sum_binomRow_centered_sq (n : ℕ) (p : ℝ) :
    (∑ j ∈ range (n + 1), binomRow n p j * ((j : ℝ) - (n : ℝ) * p) ^ 2) =
      (n : ℝ) * p * (1 - p) := by
  let m := (n : ℝ) * p
  have h (j : ℕ) : binomRow n p j * ((j : ℝ) - m)^2 =
      binomRow n p j * ((j : ℝ) * j) - (2*m) * (binomRow n p j * j) +
        m^2 * binomRow n p j := by ring
  change (∑ j ∈ range (n+1), binomRow n p j * ((j : ℝ) - m)^2) = _
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_binomRow_mul_mul,
    sum_binomRow_mul, sum_binomRow]
  unfold m
  ring

theorem sum_binomRow_centered_cube (n : ℕ) (p : ℝ) :
    (∑ j ∈ range (n + 1), binomRow n p j * ((j : ℝ) - (n : ℝ) * p) ^ 3) =
      (n : ℝ) * p * (1 - p) * (1 - 2*p) := by
  let m := (n : ℝ) * p
  have h (j : ℕ) : binomRow n p j * ((j : ℝ) - m)^3 =
      binomRow n p j * (j : ℝ)^3 - (3*m) * (binomRow n p j * ((j : ℝ) * j)) +
        (3*m^2) * (binomRow n p j * j) - m^3 * binomRow n p j := by ring
  change (∑ j ∈ range (n+1), binomRow n p j * ((j : ℝ) - m)^3) = _
  simp_rw [h, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_binomRow_cube, sum_binomRow_mul_mul, sum_binomRow_mul, sum_binomRow]
  unfold m
  ring

theorem sum_binomRow_count_mul_centered_sq (n : ℕ) (p : ℝ) :
    (∑ j ∈ range (n + 1), binomRow n p j * ((j : ℝ) * ((j : ℝ) - (n : ℝ) * p) ^ 2)) =
      ((n : ℝ) * p + 1 - 2*p) * ((n : ℝ) * p * (1 - p)) := by
  let m := (n : ℝ) * p
  have h (j : ℕ) : binomRow n p j * ((j : ℝ) * ((j : ℝ) - m)^2) =
      binomRow n p j * ((j : ℝ) - m)^3 + m * (binomRow n p j * ((j : ℝ) - m)^2) := by ring
  change (∑ j ∈ range (n+1), binomRow n p j * ((j : ℝ) * ((j : ℝ) - m)^2)) = _
  simp_rw [h, sum_add_distrib, ← mul_sum]
  unfold m
  rw [sum_binomRow_centered_cube, sum_binomRow_centered_sq]
  ring

end Rhone.MarkovChain
