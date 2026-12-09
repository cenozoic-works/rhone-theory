/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The first correction to a binary uniform-paintbox jump -/

@[expose] public section

namespace Rhone.Coalescent

open Polynomial Finset
open scoped Polynomial

noncomputable def uniformPaletteFirstSum (b : ℕ) : ℝ :=
  ∑ i ∈ range b, (i : ℝ)

noncomputable def uniformPaletteSecondSum (b : ℕ) : ℝ :=
  ∑ j ∈ range b, ∑ i ∈ range j, (i : ℝ) * j

theorem uniformPaletteFirstSum_eq_choose (b : ℕ) :
    uniformPaletteFirstSum b = (b.choose 2 : ℝ) := by
  unfold uniformPaletteFirstSum
  rw [Nat.cast_choose_two]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem uniformPaletteSecondSum_eq (b : ℕ) :
    uniformPaletteSecondSum b =
      (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * (3 * (b : ℝ) - 1) / 24 := by
  induction b with
  | zero => simp [uniformPaletteSecondSum]
  | succ b ih =>
    have h : uniformPaletteSecondSum (b + 1) =
        uniformPaletteSecondSum b + uniformPaletteFirstSum b * b := by
      unfold uniformPaletteSecondSum uniformPaletteFirstSum
      rw [sum_range_succ, sum_mul]
    rw [h, ih, uniformPaletteFirstSum_eq_choose, Nat.cast_choose_two, Nat.cast_succ]
    ring

noncomputable def uniformPaletteNoLossPolynomial (b : ℕ) : ℝ[X] :=
  ∏ i ∈ range b, (1 - C (i : ℝ) * X)

theorem uniformPaletteNoLossPolynomial_expand_two (b : ℕ) :
    ∃ rest : ℝ[X], uniformPaletteNoLossPolynomial b =
      1 - C (uniformPaletteFirstSum b) * X + C (uniformPaletteSecondSum b) * X ^ 2 +
        X ^ 3 * rest := by
  induction b with
  | zero =>
    exact ⟨0, by simp [uniformPaletteNoLossPolynomial, uniformPaletteFirstSum,
      uniformPaletteSecondSum]⟩
  | succ b ih =>
    obtain ⟨rest, hr⟩ := ih
    use rest * (1 - C (b : ℝ) * X) - C (uniformPaletteSecondSum b * b)
    have h₁ : uniformPaletteFirstSum (b + 1) = uniformPaletteFirstSum b + b := by
      simp only [uniformPaletteFirstSum, sum_range_succ]
    have h₂ : uniformPaletteSecondSum (b + 1) =
        uniformPaletteSecondSum b + uniformPaletteFirstSum b * b := by
      unfold uniformPaletteSecondSum uniformPaletteFirstSum
      rw [sum_range_succ, sum_mul]
    have hprod : uniformPaletteNoLossPolynomial (b + 1) =
        uniformPaletteNoLossPolynomial b * (1 - C (b : ℝ) * X) := by
      simp only [uniformPaletteNoLossPolynomial, prod_range_succ]
    rw [hprod, hr, h₁, h₂, map_add, map_add, map_mul, map_mul]
    ring

theorem uniformPalette_nonbinary_first_coefficient (b : ℕ) (hb : 2 ≤ b) :
    uniformPaletteFirstSum (b - 1) - uniformPaletteSecondSum b / uniformPaletteFirstSum b =
      ((b : ℝ) - 2) * (3 * (b : ℝ) - 5) / 12 := by
  have h₁ : 1 ≤ b := by omega
  have hBr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (b : ℝ) ≠ 0 := by positivity
  have hb₁ : (b : ℝ) - 1 ≠ 0 := by linarith
  rw [uniformPaletteFirstSum_eq_choose, uniformPaletteFirstSum_eq_choose,
    uniformPaletteSecondSum_eq, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub h₁,
    Nat.cast_one]
  field_simp
  ring

theorem uniformPalette_nonbinary_first_coefficient_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ b ∈ Icc 2 n,
      (uniformPaletteFirstSum (b - 1) - uniformPaletteSecondSum b / uniformPaletteFirstSum b) =
      ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 / 12 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    norm_num [uniformPalette_nonbinary_first_coefficient 2 (by decide)]
  | succ k ih =>
    have he : Icc 2 (2 + (k + 1)) = insert (2 + k + 1) (Icc 2 (2 + k)) := by
      ext b
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), ih,
      uniformPalette_nonbinary_first_coefficient _ (by omega)]
    push_cast
    ring

end Rhone.Coalescent
