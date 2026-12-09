/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Exact fixed-sample binomial tail certificates -/

@[expose] public section
namespace Rhone.Computation.BinomialBand
open Finset

def mass (n : ℕ) (p : ℚ) (k : ℕ) : ℚ :=
  (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)

def lowerTail (n : ℕ) (p : ℚ) (lo : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), if k < lo then mass n p k else 0

def upperTail (n : ℕ) (p : ℚ) (hi : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), if hi < k then mass n p k else 0

def rejectedMass (n : ℕ) (p : ℚ) (lo hi : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), if k < lo ∨ hi < k then mass n p k else 0

def acceptedMass (n : ℕ) (p : ℚ) (lo hi : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), if lo ≤ k ∧ k ≤ hi then mass n p k else 0

def checkBand (n : ℕ) (p gamma : ℚ) (lo hi : ℕ) : Bool :=
  decide (0 ≤ p ∧ p ≤ 1 ∧ 0 < gamma ∧ gamma < 1 ∧ lo ≤ hi ∧ hi ≤ n ∧
    lowerTail n p lo ≤ gamma / 2 ∧ upperTail n p hi ≤ gamma / 2)

theorem mass_nonneg {n : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ mass n p k := by
  have hq : 0 ≤ 1 - p := by linarith
  unfold mass
  positivity

theorem mass_total (n : ℕ) (p : ℚ) :
    ∑ k ∈ range (n + 1), mass n p k = 1 := by
  have h := (add_pow p (1 - p) n).symm
  simpa [mass, mul_comm, mul_left_comm, mul_assoc] using h

theorem rejectedMass_eq_tails (n : ℕ) (p : ℚ) {lo hi : ℕ} (horder : lo ≤ hi) :
    rejectedMass n p lo hi = lowerTail n p lo + upperTail n p hi := by
  unfold rejectedMass lowerTail upperTail
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hl : k < lo
  · have hh : ¬ hi < k := by omega
    simp [hl, hh]
  · by_cases hh : hi < k <;> simp [hl, hh]

theorem acceptedMass_add_rejectedMass (n : ℕ) (p : ℚ) (lo hi : ℕ) :
    acceptedMass n p lo hi + rejectedMass n p lo hi = 1 := by
  unfold acceptedMass rejectedMass
  rw [← sum_add_distrib]
  calc
    (∑ k ∈ range (n + 1),
      ((if lo ≤ k ∧ k ≤ hi then mass n p k else 0) +
       (if k < lo ∨ hi < k then mass n p k else 0))) =
        ∑ k ∈ range (n + 1), mass n p k := by
          apply sum_congr rfl
          intro k _
          by_cases h : lo ≤ k ∧ k ≤ hi
          · have hnot : ¬ (k < lo ∨ hi < k) := by omega
            simp [h, hnot]
          · have hout : k < lo ∨ hi < k := by omega
            simp [h, hout]
    _ = 1 := mass_total n p

theorem checkBand_rejected_le {n : ℕ} {p gamma : ℚ} {lo hi : ℕ}
    (hcheck : checkBand n p gamma lo hi = true) :
    rejectedMass n p lo hi ≤ gamma := by
  have h := of_decide_eq_true hcheck
  rw [rejectedMass_eq_tails n p h.2.2.2.2.1]
  linarith [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

theorem checkBand_accepted_ge {n : ℕ} {p gamma : ℚ} {lo hi : ℕ}
    (hcheck : checkBand n p gamma lo hi = true) :
    1 - gamma ≤ acceptedMass n p lo hi := by
  have hr := checkBand_rejected_le hcheck
  have ht := acceptedMass_add_rejectedMass n p lo hi
  linarith

end Rhone.Computation.BinomialBand
