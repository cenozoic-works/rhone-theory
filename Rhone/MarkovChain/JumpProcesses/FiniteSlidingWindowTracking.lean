/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteStationaryIterationTracking

/-! # Pathwise control of deterministic updates on sliding finite windows -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {E : Type*}

theorem slidingWindow_tracking_le (D : E → E) (d : E → E → ℝ)
    (hrefl : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (L η : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, d (D x) (D y) ≤ L * d x y)
    (x : ℕ → E) (j k : ℕ)
    (herr : ∀ i < k, d (x (j + i + 1)) (D (x (j + i))) ≤ η) :
    d (x (j + k)) ((D^[k]) (x j)) ≤ η * ∑ i ∈ range k, L ^ i := by
  induction k with
  | zero => simp [hrefl]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ d (x (j + k + 1)) (D (x (j + k))) +
          d (D (x (j + k))) (D ((D^[k]) (x j))) :=
        htri _ _ _
      _ ≤ η + L * (η * ∑ i ∈ range k, L ^ i) :=
        add_le_add (herr k (Nat.lt_succ_self k))
          ((hlip _ _).trans (mul_le_mul_of_nonneg_left
            (ih fun i hi => herr i (hi.trans (Nat.lt_succ_self k))) hL))
      _ = _ := by
        rw [sum_range_succ', pow_zero]
        simp_rw [pow_succ']
        rw [← mul_sum]
        ring

theorem slidingWindow_attraction_le (D : E → E) (d : E → E → ℝ)
    (hrefl : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (L η : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, d (D x) (D y) ≤ L * d x y)
    (x : ℕ → E) (m k : ℕ) (a : E) (B : ℝ) (hclose : ∀ y, d ((D^[k]) y) a ≤ B)
    (herr : ∀ i < m, d (x (i + 1)) (D (x i)) ≤ η) :
    ∀ n, k ≤ n → n ≤ m → d (x n) a ≤ η * (∑ i ∈ range k, L ^ i) + B := by
  intro n hn hm
  let j := n - k
  have hstep (i : ℕ) (hi : i < k) : d (x (j + i + 1)) (D (x (j + i))) ≤ η := by
    apply herr
    dsimp [j]
    omega
  have h := slidingWindow_tracking_le D d hrefl htri L η hL hlip x j k hstep
  have hj : j + k = n := Nat.sub_add_cancel hn
  rw [hj] at h
  exact (htri _ _ _).trans (add_le_add h (hclose (x j)))

end Rhone.MarkovChain
