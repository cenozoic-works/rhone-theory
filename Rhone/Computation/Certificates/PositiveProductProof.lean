/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.PositiveRoundingProof
public import Rhone.Analysis.PositiveProductError

/-! # PositiveProductProof -/

@[expose] public section
namespace Rhone.Computation.PositiveRounding
open Rhone.Analysis.RoundingError

theorem checked_positive_product (n : Nat) (input rounded : Nat → Rat)
    (bits : Nat → Nat) (exponent : Nat → Int)
    (hinput : ∀ k, k < n → 0 ≤ input k) (hz : rounded 0 = 1)
    (hn : (n : Real) * (1 / (2 : Real) ^ 53) < 1)
    (hcheck : ∀ k, k < n →
      Binary64Scientific.guardedAccepted (rounded k * input k) (bits k) (exponent k) = true)
    (hdecode : ∀ k, k < n →
      Binary64FiniteNearest.decodeFinite (bits k) = some (rounded (k + 1))) :
    |(rounded n : Real) - ∏ i ∈ Finset.range n, (input i : Real)| ≤
      gamma n (1 / (2 : Real) ^ 53) * ∏ i ∈ Finset.range n, (input i : Real) := by
  apply positive_product_relative n (fun k => (input k : Real))
    (fun k => (rounded k : Real)) (by positivity) hn (by exact_mod_cast hz)
    (fun k hk => by exact_mod_cast hinput k hk)
  intro k hk
  have hlocal := guarded_word_real_error (hcheck k hk) (hdecode k hk)
  push_cast at hlocal
  rw [abs_of_nonneg hlocal.1]
  exact hlocal.2

end Rhone.Computation.PositiveRounding
