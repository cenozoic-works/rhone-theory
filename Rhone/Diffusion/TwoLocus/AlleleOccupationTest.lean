/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.AllelePolynomial

/-! # Polynomial tests for occupation near a disappearing allele -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Set

noncomputable def alleleOccupationCoefficient (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) * (n + 2))⁻¹

noncomputable def alleleOccupationTest (n m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range m, Polynomial.C (alleleOccupationCoefficient (n + k)) *
    (1 - Polynomial.X) ^ (n + k + 2)

private theorem alleleOccupationCoefficient_nonneg (n : ℕ) : 0 ≤ alleleOccupationCoefficient n := by
  unfold alleleOccupationCoefficient
  positivity

private theorem alleleOccupationCoefficient_eq_sub (n : ℕ) :
    alleleOccupationCoefficient n = (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ := by
  unfold alleleOccupationCoefficient
  have h₁ : (n + 1 : ℝ) ≠ 0 := by positivity
  have h₂ : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem sum_alleleOccupationCoefficient (n m : ℕ) :
    ∑ k ∈ range m, alleleOccupationCoefficient (n + k) =
      (n + 1 : ℝ)⁻¹ - (n + m + 1 : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [sum_range_succ, hm, alleleOccupationCoefficient_eq_sub]
    push_cast
    rw [show (n + (↑m + 1) + 1 : ℝ) = (n + ↑m + 2 : ℝ) by ring]
    ring

theorem alleleOccupationTest_eval_mem_unitInterval (n m : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : (alleleOccupationTest n m).eval y ∈ Icc (0 : ℝ) 1 := by
  have hq : 1 - y ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  have h₁ : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  simp only [alleleOccupationTest, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  refine ⟨sum_nonneg (fun _ _ =>
    mul_nonneg (alleleOccupationCoefficient_nonneg _) (pow_nonneg hq.1 _)), ?_⟩
  calc
    _ ≤ ∑ k ∈ range m, alleleOccupationCoefficient (n + k) := by
      apply sum_le_sum
      intro k _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (pow_le_one₀ hq.1 hq.2) (alleleOccupationCoefficient_nonneg (n + k))
    _ ≤ 1 := by
      rw [sum_alleleOccupationCoefficient]
      exact (sub_le_self _ (by positivity)).trans (inv_le_one_of_one_le₀ h₁)

private theorem complementPower_generator_eval (n : ℕ) (y b : ℝ) :
    let p : Polynomial ℝ := (1 - Polynomial.X) ^ (n + 2)
    p.derivative.eval y * b + p.derivative.derivative.eval y * (y * (1 - y)) =
      (n + 2 : ℝ) * (1 - y) ^ (n + 1) * ((n + 1 : ℝ) * y - b) := by
  let r : Polynomial ℝ := 1 - Polynomial.X
  have hr : r.derivative = -1 := by simp [r]
  have hfirst : (r ^ (n + 1 + 1)).derivative =
      -(Polynomial.C (n + 2 : ℝ) * r ^ (n + 1)) := by
    rw [Polynomial.derivative_pow_succ, hr, mul_neg_one]
    push_cast
    congr 3
    ring
  have hsecond : (-(Polynomial.C (n + 2 : ℝ) * r ^ (n + 1))).derivative =
      Polynomial.C (n + 2 : ℝ) * (Polynomial.C (n + 1 : ℝ) * r ^ n) := by
    rw [Polynomial.derivative_neg, Polynomial.derivative_C_mul, Polynomial.derivative_pow_succ,
      hr, mul_neg_one, mul_neg, neg_neg]
  change (r ^ (n + 1 + 1)).derivative.eval y * b +
    (r ^ (n + 1 + 1)).derivative.derivative.eval y * (y * (1 - y)) = _
  rw [hfirst, hsecond]
  simp only [r, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [pow_succ (1 - y) n]
  ring

private theorem sum_occupationGeometric (n m : ℕ) (y : ℝ) :
    ∑ k ∈ range m, y * (1 - y) ^ (n + k + 1) =
      (1 - y) ^ (n + 1) * (1 - (1 - y) ^ m) := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [sum_range_succ, hm, pow_succ (1 - y) m, show n + m + 1 = n + 1 + m by omega, pow_add]
    ring

theorem alleleOccupationTest_generator_lower (n m : ℕ) {y b : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hb : b ≤ (n + 1 : ℝ) / 2 * y) :
    let p := alleleOccupationTest n m
    (1 / 2 : ℝ) * (1 - y) ^ (n + 1) * (1 - (1 - y) ^ m) ≤
      p.derivative.eval y * b + p.derivative.derivative.eval y * (y * (1 - y)) := by
  dsimp only
  have hval (j : ℕ) :
      let r : Polynomial ℝ := (1 - Polynomial.X) ^ (j + 2)
      let p := Polynomial.C (alleleOccupationCoefficient j) * r
      p.derivative.eval y * b + p.derivative.derivative.eval y * (y * (1 - y)) =
        (1 - y) ^ (j + 1) * (((j + 1 : ℝ) * y - b) / (j + 1 : ℝ)) := by
    let r : Polynomial ℝ := (1 - Polynomial.X) ^ (j + 2)
    change (Polynomial.C (alleleOccupationCoefficient j) * r).derivative.eval y * b +
      (Polynomial.C (alleleOccupationCoefficient j) * r).derivative.derivative.eval y *
      (y * (1 - y)) = _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    calc
      _ = alleleOccupationCoefficient j *
          (r.derivative.eval y * b + r.derivative.derivative.eval y * (y * (1 - y))) := by ring
      _ = _ := by
        rw [complementPower_generator_eval j y b]
        unfold alleleOccupationCoefficient
        have h₁ : (j + 1 : ℝ) ≠ 0 := by positivity
        have h₂ : (j + 2 : ℝ) ≠ 0 := by positivity
        field_simp
  have hterm (k : ℕ) :
      (1 / 2 : ℝ) * (y * (1 - y) ^ (n + k + 1)) ≤
        (1 - y) ^ (n + k + 1) * (((n + k + 1 : ℝ) * y - b) / (n + k + 1 : ℝ)) := by
    have hj : (0 : ℝ) < n + k + 1 := by positivity
    have hle : b ≤ ((n + k + 1 : ℝ) / 2) * y :=
      hb.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hy.1)
    rw [show (1 / 2 : ℝ) * (y * (1 - y) ^ (n + k + 1)) =
      (1 - y) ^ (n + k + 1) * (y / 2) by ring]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hy.2) _)
    apply (le_div_iff₀ hj).2
    linarith only [hle]
  have hsum (j : ℕ) :
      (alleleOccupationTest n j).derivative.eval y * b +
        (alleleOccupationTest n j).derivative.derivative.eval y * (y * (1 - y)) =
      ∑ k ∈ range j,
        (1 - y) ^ (n + k + 1) * (((n + k + 1 : ℝ) * y - b) / (n + k + 1 : ℝ)) := by
    induction j with
    | zero => simp [alleleOccupationTest]
    | succ j hj =>
      have hadd : alleleOccupationTest n (j + 1) = alleleOccupationTest n j +
          Polynomial.C (alleleOccupationCoefficient (n + j)) * (1 - Polynomial.X) ^ (n + j + 2) :=
        by simp only [alleleOccupationTest, sum_range_succ]
      rw [hadd, sum_range_succ]
      simp only [Polynomial.derivative_add, Polynomial.eval_add]
      rw [add_mul, add_mul, add_add_add_comm, hj]
      congr 1
      simpa only [Nat.cast_add] using hval (n + j)
  rw [hsum, mul_assoc, ← sum_occupationGeometric, mul_sum]
  exact sum_le_sum fun k _ => hterm k

end Rhone.Diffusion
