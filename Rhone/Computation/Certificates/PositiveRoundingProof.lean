/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Binary64Scientific
public import Rhone.Analysis.RoundingError
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas

/-! # PositiveRoundingProof -/

@[expose] public section
namespace Rhone.Computation.PositiveRounding
open Rhone.Analysis.RoundingError

theorem guarded_word_error {x y : Rat} {bits : Nat} {exponent : Int}
    (h : Binary64Scientific.guardedAccepted x bits exponent = true)
    (hy : Binary64FiniteNearest.decodeFinite bits = some y) :
    0 ≤ x ∧ |y - x| ≤ (1 / (2 : Rat) ^ 53) * x := by
  have ha := Binary64Scientific.guarded_sound h
  have hs := ha
  simp only [Binary64Scientific.accepted, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨hx, hb⟩ | hn
  · subst x
    subst bits
    have hd : Binary64FiniteNearest.decodeFinite 0 = some 0 := by
      norm_num [Binary64FiniteNearest.decodeFinite]
    rw [hd] at hy
    have hz : y = 0 := (Option.some.inj hy).symm
    simp [hz]
  · have hdom := of_decide_eq_true hn
    have hx : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : Rat) < 2) _)
      hdom.1
    exact ⟨hx.le, (div_le_iff₀ hx).mp (Binary64Scientific.accepted_relative ha hy)⟩

theorem guarded_word_real_error {x y : Rat} {bits : Nat} {exponent : Int}
    (h : Binary64Scientific.guardedAccepted x bits exponent = true)
    (hy : Binary64FiniteNearest.decodeFinite bits = some y) :
    0 ≤ (x : Real) ∧ |(y : Real) - (x : Real)| ≤ (1 / (2 : Real) ^ 53) * (x : Real) := by
  have hrat := guarded_word_error h hy
  constructor
  · exact_mod_cast hrat.1
  · have hcast : ((|y - x| : Rat) : Real) ≤ (((1 / (2 : Rat) ^ 53) * x : Rat) : Real) := by
      exact_mod_cast hrat.2
    rw [Rat.cast_abs, Rat.cast_sub] at hcast
    push_cast at hcast
    exact hcast

theorem checked_positive_sum (n : Nat) (input rounded : Nat → Rat)
    (bits : Nat → Nat) (exponent : Nat → Int)
    (hinput : ∀ k, k < n → 0 ≤ input k) (hz : rounded 0 = 0)
    (hn : (n : Real) * (1 / (2 : Real) ^ 53) < 1)
    (hcheck : ∀ k, k < n →
      Binary64Scientific.guardedAccepted (rounded k + input k) (bits k) (exponent k) = true)
    (hdecode : ∀ k, k < n →
      Binary64FiniteNearest.decodeFinite (bits k) = some (rounded (k + 1))) :
    |(rounded n : Real) - ∑ i ∈ Finset.range n, (input i : Real)| ≤
      gamma n (1 / (2 : Real) ^ 53) * ∑ i ∈ Finset.range n, (input i : Real) := by
  apply positive_sum_relative n (fun k => (input k : Real)) (fun k => (rounded k : Real))
    (by positivity) hn (by exact_mod_cast hz)
    (fun k hk => by exact_mod_cast hinput k hk)
  intro k hk
  have hlocal := guarded_word_real_error (hcheck k hk) (hdecode k hk)
  push_cast at hlocal
  rw [abs_of_nonneg hlocal.1]
  exact hlocal.2

end Rhone.Computation.PositiveRounding
