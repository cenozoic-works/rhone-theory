/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.FinChain
public import Mathlib.Tactic.Linarith

/-! # Finite chains specified by weighted deterministic updates -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

theorem sum_weightedUpdate_mul {S J : Type*} [Fintype S] [Fintype J]
    [DecidableEq S] (w : J → ℝ) (step : S → J → S) (x : S) (f : S → ℝ) :
    ∑ y, (∑ j, w j * if step x j = y then 1 else 0) * f y = ∑ j, w j * f (step x j) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

noncomputable def FinChain.ofWeightedUpdate {S J : Type*} [Fintype S] [Fintype J]
    (w : J → ℝ) (hnonneg : ∀ j, 0 ≤ w j) (hnorm : ∑ j, w j = 1) (step : S → J → S) :
    FinChain S := by
  classical
  refine ⟨fun x y => ∑ j, w j * if step x j = y then 1 else 0, ?_, ?_⟩
  · intro x y
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg j) (by split_ifs <;> norm_num)
  · intro x
    have he := sum_weightedUpdate_mul w step x (fun _ => 1)
    simp only [mul_one] at he
    exact he.trans hnorm

theorem FinChain.expect_ofWeightedUpdate {S J : Type*} [Fintype S] [Fintype J]
    (w : J → ℝ) (hnonneg : ∀ j, 0 ≤ w j) (hnorm : ∑ j, w j = 1) (step : S → J → S)
    (f : S → ℝ) (x : S) :
    (FinChain.ofWeightedUpdate w hnonneg hnorm step).expect f x = ∑ j, w j * f (step x j) := by
  classical
  rw [FinChain.expect_apply]
  exact sum_weightedUpdate_mul w step x f

theorem FinChain.mul_expectN_le_of_subinvariant_potential {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (V I : S → ℝ) {d : ℝ} (hd : 0 ≤ d) (hV0 : ∀ x, 0 ≤ V x)
    (hI : ∀ x, C.expect I x ≤ I x) (hV : ∀ x, C.expect V x + d * I x ≤ V x)
    (x : S) (n : ℕ) : (n : ℝ) * d * C.expectN n I x ≤ V x := by
  have hstepI (k : ℕ) : C.expectN (k + 1) I x ≤ C.expectN k I x := by
    rw [C.expectN_succ']
    exact C.expectN_mono k hI x
  have hstepV (k : ℕ) : C.expectN (k + 1) V x + d * C.expectN k I x ≤ C.expectN k V x := by
    have hh := C.expectN_mono k (f := C.expect V + d • I) (g := V) hV x
    rw [C.expectN_add_fun, C.expectN_smul, ← C.expectN_succ'] at hh
    exact hh
  have h (k : ℕ) : C.expectN k V x + (k : ℝ) * d * C.expectN k I x ≤ V x := by
    induction k with
    | zero => simp [FinChain.expectN, FinChain.stepN_zero]
    | succ k ih =>
        have h1 := mul_le_mul_of_nonneg_left (hstepI k)
          (mul_nonneg (Nat.cast_nonneg (k + 1)) hd)
        have h2 := hstepV k
        push_cast at h1 ⊢
        linarith [h1, h2, ih]
  linarith [h n, C.expectN_nonneg n hV0 x]

theorem FinChain.expectN_sum_mul {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    (C : FinChain S) (n : ℕ) (w : J → ℝ) (f : J → S → ℝ) (x : S) :
    C.expectN n (fun y => ∑ j, w j * f j y) x = ∑ j, w j * C.expectN n (f j) x := by
  simp only [FinChain.expectN_apply, mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem FinChain.expectN_comp_of_expect_comp {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] (C : FinChain S) (D : FinChain T) (p : S → T)
    (h : ∀ f : T → ℝ, C.expect (f ∘ p) = D.expect f ∘ p) (n : ℕ) (f : T → ℝ) :
    C.expectN n (f ∘ p) = D.expectN n f ∘ p := by
  induction n generalizing f with
  | zero => simp [FinChain.expectN_zero]
  | succ n ih => rw [C.expectN_succ', D.expectN_succ', h f, ih]

end Rhone.MarkovChain
