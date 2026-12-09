/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.FinChain
public import Mathlib.Tactic

/-! # Positive-time mean bounds from quadratic drift -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

theorem mul_excess_le_of_quadratic_drift (u : ℕ → ℝ) {b M L : ℝ}
    (hb : 0 < b) (hM : 0 ≤ M) (hL : b * L ≤ 1)
    (hu : ∀ n, u n ∈ Set.Icc 0 L)
    (hstep : ∀ n, u (n + 1) ≤ u n + b * u n * (M - u n)) (n : ℕ) :
    b * (n : ℝ) * max 0 (u n - M) ≤ 1 := by
  let v (n : ℕ) := max 0 (u n - M)
  have hv0 (n : ℕ) : 0 ≤ v n := le_max_left _ _
  have hvu (n : ℕ) : v n ≤ u n := max_le (hu n).1 (sub_le_self _ hM)
  have hbv (n : ℕ) : b * v n ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hvu n).trans (hu n).2) hb.le).trans hL
  have hrec (n : ℕ) : v (n + 1) ≤ v n * (1 - b * v n) := by
    have hrhs : 0 ≤ v n * (1 - b * v n) := mul_nonneg (hv0 n) (sub_nonneg.mpr (hbv n))
    apply max_le hrhs
    have hrewrite : u n + b * u n * (M - u n) - M = (u n - M) * (1 - b * u n) := by ring
    have hbun : b * u n ≤ 1 := (mul_le_mul_of_nonneg_left (hu n).2 hb.le).trans hL
    calc
      _ ≤ (u n - M) * (1 - b * u n) := hrewrite ▸ sub_le_sub_right (hstep n) M
      _ ≤ v n * (1 - b * u n) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hbun)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (hvu n) hb.le) _) (hv0 n)
  have hprod (n : ℕ) : v (n + 1) * (1 + b * v n) ≤ v n := by
    calc
      _ ≤ v n * (1 - b * v n) * (1 + b * v n) :=
        mul_le_mul_of_nonneg_right (hrec n) (by positivity)
      _ = v n - v n * (b * v n) ^ 2 := by ring
      _ ≤ _ := sub_le_self _ (by positivity)
  change b * (n : ℝ) * v n ≤ 1
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 0 < 1 + b * v n := by positivity
    have hnext := (le_div_iff₀ hpos).2 (hprod n)
    calc
      _ ≤ b * ((n + 1 : ℕ) : ℝ) * (v n / (1 + b * v n)) :=
        mul_le_mul_of_nonneg_left hnext (by positivity)
      _ = (b * ((n + 1 : ℕ) : ℝ) * v n) / (1 + b * v n) := by ring
      _ ≤ 1 := (div_le_iff₀ hpos).2 (by push_cast; nlinarith only [ih])

theorem FinChain.sq_expectN_le_expectN_sq {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (f : S → ℝ) (n : ℕ) (x : S) :
    (C.expectN n f x) ^ 2 ≤ C.expectN n (fun y => (f y) ^ 2) x := by
  let u := C.expectN n f x
  have h := C.expectN_nonneg n (f := fun y => (f y - u) ^ 2) (fun y => sq_nonneg _) x
  simp only [C.expectN_apply, sub_sq, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h
  have hfirst : (∑ y, C.stepN n x y * (2 * f y * u)) = 2 * u * u := by
    calc
      _ = (2 * u) * ∑ y, C.stepN n x y * f y := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        ring
      _ = _ := rfl
  rw [hfirst, ← sum_mul, C.stepN_row_sum, one_mul] at h
  change u ^ 2 ≤ C.expectN n (fun y => (f y) ^ 2) x
  rw [C.expectN_apply]
  nlinarith only [h]

theorem FinChain.expectN_le_of_quadratic_drift {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (f : S → ℝ) {b M L : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hL : b * L ≤ 1) (hf : ∀ x, f x ∈ Set.Icc 0 L)
    (hstep : ∀ x, C.expect f x ≤ f x + (b * M) * f x - b * (f x) ^ 2)
    {n : ℕ} (hn : 0 < n) (x : S) :
    C.expectN n f x ≤ M + 1 / (b * (n : ℝ)) := by
  let u (m : ℕ) := C.expectN m f x
  have hu (m : ℕ) : u m ∈ Set.Icc 0 L := by
    refine ⟨C.expectN_nonneg m (fun y => (hf y).1) x, ?_⟩
    have h := C.expectN_mono m (g := fun _ => L) (fun y => (hf y).2) x
    rwa [C.expectN_const] at h
  have hr (m : ℕ) : u (m + 1) ≤ u m + b * u m * (M - u m) := by
    have he := C.expectN_mono m (f := C.expect f)
      (g := f + (b * M) • f - b • (fun y => (f y) ^ 2)) hstep x
    rw [← C.expectN_succ', C.expectN_sub_fun, C.expectN_add_fun, C.expectN_smul,
      C.expectN_smul] at he
    have hq := mul_le_mul_of_nonneg_left (C.sq_expectN_le_expectN_sq f m x) hb.le
    change u (m + 1) ≤ u m + (b * M) * u m - b * C.expectN m (fun y => (f y) ^ 2) x at he
    change b * (u m) ^ 2 ≤ b * C.expectN m (fun y => (f y) ^ 2) x at hq
    nlinarith only [he, hq]
  have h := mul_excess_le_of_quadratic_drift u hb hM hL hu hr n
  have hbn : 0 < b * (n : ℝ) := mul_pos hb (Nat.cast_pos.mpr hn)
  have hv : max 0 (u n - M) ≤ 1 / (b * (n : ℝ)) :=
    (le_div_iff₀ hbn).2 (by rwa [mul_comm])
  change u n ≤ _
  linarith only [hv, le_max_right 0 (u n - M)]

end Rhone.MarkovChain
