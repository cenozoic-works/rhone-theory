/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FinChain

/-! # Stationary finite-chain reversal and excursion entry -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Finset Matrix

variable {S : Type*} [Fintype S] (C : FinChain S) {π : S → ℝ}

noncomputable def stationaryReverse (π : S → ℝ) (hπ₀ : ∀ x, 0 ≤ π x)
    (hπ : π ᵥ* C.P = π) : FinChain S where
  P x y := if π x = 0 then C.P x y else π y * C.P y x / π x
  nonneg x y := by
    split_ifs
    · exact C.nonneg x y
    · exact div_nonneg (mul_nonneg (hπ₀ y) (C.nonneg y x)) (hπ₀ x)
  row_sum x := by
    by_cases hx : π x = 0
    · simpa only [ite_eq_left hx] using C.row_sum x
    simp only [ite_eq_right hx, ← sum_div]
    change (π ᵥ* C.P) x / π x = 1
    rw [hπ, div_self hx]

theorem stationaryReverse_diag (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* C.P = π) (x : S) :
    (C.stationaryReverse π hπ₀ hπ).P x x = C.P x x := by
  simp only [stationaryReverse]
  split_ifs with hx
  · rfl
  · exact mul_div_cancel_left₀ _ hx

theorem mul_stationaryReverse (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* C.P = π) (x y : S) :
    π x * (C.stationaryReverse π hπ₀ hπ).P x y = π y * C.P y x := by
  simp only [stationaryReverse]
  split_ifs with hx
  · have hs : (∑ z, π z * C.P z x) = 0 := by
      change (π ᵥ* C.P) x = 0
      rw [hπ, hx]
    rw [hx, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (hπ₀ z) (C.nonneg z x))).1 hs y (mem_univ _)).symm
  · rw [mul_div_left_comm, div_self hx, mul_one]

theorem stationaryReverse_path_weight (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* C.P = π)
    (path : ℕ → S) (n : ℕ) :
    π (path 0) * ∏ i ∈ range n, (C.stationaryReverse π hπ₀ hπ).P (path i) (path (i + 1)) =
      π (path n) * ∏ i ∈ range n, C.P (path (i + 1)) (path i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih]
    rw [mul_right_comm, C.mul_stationaryReverse hπ₀ hπ]
    ac_rfl

theorem stationary_outside_le_exit_div (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : π ᵥ* C.P = π) (z : S) {q : ℝ} (hq : 0 < q)
    (hhit : ∀ x, x ≠ z → q ≤ C.P x z) :
    1 - π z ≤ (1 - C.P z z) / q := by
  classical
  have hπle : π z ≤ 1 := by
    rw [← hπsum]
    exact single_le_sum (fun x _ => hπ₀ x) (mem_univ z)
  have hs : (∑ x ∈ univ.erase z, π x) = 1 - π z := by
    have h := add_sum_erase univ π (mem_univ z)
    rw [hπsum] at h
    linarith
  have hstat : (∑ x ∈ univ.erase z, π x * C.P x z) = π z * (1 - C.P z z) := by
    have h := add_sum_erase univ (fun x => π x * C.P x z) (mem_univ z)
    change π z * C.P z z + (∑ x ∈ univ.erase z, π x * C.P x z) = (π ᵥ* C.P) z at h
    rw [hπ] at h
    linarith
  have hP : C.P z z ≤ 1 := by
    rw [← C.row_sum z]
    exact single_le_sum (fun x _ => C.nonneg z x) (mem_univ z)
  apply (le_div_iff₀ hq).2
  calc
    _ = ∑ x ∈ univ.erase z, π x * q := by rw [← sum_mul, hs]
    _ ≤ ∑ x ∈ univ.erase z, π x * C.P x z :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hhit x (ne_of_mem_erase hx)) (hπ₀ x)
    _ = π z * (1 - C.P z z) := hstat
    _ ≤ 1 - C.P z z := mul_le_of_le_one_left (sub_nonneg.2 hP) hπle

end Rhone.MarkovChain.FinChain
