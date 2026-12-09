/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init

/-! # Executable exact rational outward Clopper-Pearson endpoint certificates -/

@[expose] public section
namespace Rhone.Computation.ClopperPearsonCert

def choose (n : Nat) : Nat → Rat
  | 0 => 1
  | k+1 => choose n k * (n-k : Nat) / (k+1 : Nat)

def mass (n : Nat) (p : Rat) (k : Nat) : Rat :=
  choose n k * p^k * (1-p)^(n-k)

def cdf (n : Nat) (p : Rat) (k : Nat) : Rat :=
  (List.ofFn (fun j : Fin (n+1) => if j.val ≤ k then mass n p j.val else 0)).sum

def survival (n : Nat) (p : Rat) (k : Nat) : Rat :=
  (List.ofFn (fun j : Fin (n+1) => if k ≤ j.val then mass n p j.val else 0)).sum

def check (n k : Nat) (alpha lo hi : Rat) : Bool :=
  decide (k ≤ n ∧ 0 < alpha ∧ alpha < 1 ∧ 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧
    (lo = 0 ∨ survival n lo k ≤ alpha / 2) ∧
    (hi = 1 ∨ cdf n hi k ≤ alpha / 2))

end Rhone.Computation.ClopperPearsonCert
