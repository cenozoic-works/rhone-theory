/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteTailPValue
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Exact equal-tailed Clopper-Pearson coverage -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.ClopperPearson
open Finset
open Rhone.Probability

def mass (n : Nat) (p : Real) (k : Nat) : Real :=
  (n.choose k : Real) * p^k * (1-p)^(n-k)

def cdf (n : Nat) (p : Real) (k : Nat) : Real :=
  FiniteTailPValue.lowerTail n (mass n p) k

def survival (n : Nat) (p : Real) (k : Nat) : Real :=
  FiniteTailPValue.upperTail n (mass n p) k

def lowerEndpoint (n : Nat) (alpha : Real) (k : Nat) : Real :=
  sInf {q : Real | q ∈ Set.Icc 0 1 ∧ alpha / 2 ≤ survival n q k}

def upperEndpoint (n : Nat) (alpha : Real) (k : Nat) : Real :=
  sSup {q : Real | q ∈ Set.Icc 0 1 ∧ alpha / 2 ≤ cdf n q k}

theorem mass_nonneg {n : Nat} {p : Real} (hp : p ∈ Set.Icc 0 1) (k : Nat) :
    0 ≤ mass n p k := by
  have hp0 : 0 ≤ p := hp.1
  have hq0 : 0 ≤ 1-p := by linarith [hp.2]
  unfold mass
  positivity

theorem mass_total (n : Nat) (p : Real) :
    ∑ k ∈ range (n+1), mass n p k = 1 := by
  have h := (add_pow p (1-p) n).symm
  simpa [mass, mul_comm, mul_left_comm, mul_assoc] using h

theorem lower_endpoint_le {n k : Nat} {alpha p : Real} (hp : p ∈ Set.Icc 0 1)
    (htail : alpha / 2 ≤ survival n p k) : lowerEndpoint n alpha k ≤ p := by
  apply csInf_le
  · exact ⟨0, fun q hq => hq.1.1⟩
  · exact ⟨hp, htail⟩

theorem le_upper_endpoint {n k : Nat} {alpha p : Real} (hp : p ∈ Set.Icc 0 1)
    (htail : alpha / 2 ≤ cdf n p k) : p ≤ upperEndpoint n alpha k := by
  apply le_csSup
  · exact ⟨1, fun q hq => hq.1.2⟩
  · exact ⟨hp, htail⟩

theorem coverage (n : Nat) {alpha p : Real} (hp : p ∈ Set.Icc 0 1)
    (halpha : 0 < alpha ∧ alpha < 1) :
    1-alpha ≤ ∑ k ∈ range (n+1),
      if lowerEndpoint n alpha k ≤ p ∧ p ≤ upperEndpoint n alpha k then mass n p k else 0 := by
  classical
  have h := FiniteTailPValue.coverage_of_tail_acceptance
    (n := n) (weight := mass n p) (a := alpha / 2)
    (accepts := fun k => lowerEndpoint n alpha k ≤ p ∧ p ≤ upperEndpoint n alpha k)
    (fun k _ => mass_nonneg hp k) (mass_total n p) (by linarith [halpha.1])
    (fun k _ hlow hupp => ⟨lower_endpoint_le hp hupp, le_upper_endpoint hp hlow⟩)
  have hlevel : 1 - 2 * (alpha / 2) = 1-alpha := by ring
  rw [hlevel] at h
  exact h

end Rhone.Statistics.ClopperPearson
