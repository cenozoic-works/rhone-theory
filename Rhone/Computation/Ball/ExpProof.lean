/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Exp
public import Rhone.Computation.Ball.Proof
public import Mathlib.Analysis.Complex.Exponential

/-! # Analytic soundness of the reduced exponential Taylor certificate -/

@[expose] public section
namespace Rhone.Computation.BallExp
open Rhone.Computation.Ball

theorem terms_next (z : Rat) (n : Nat) : (terms z n).2 = z^n/(n.factorial : Rat) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    simp only [terms, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n+1 : Rat) ≠ 0 := by positivity
    have hf : (n.factorial : Rat) ≠ 0 := by positivity
    field_simp

theorem terms_sum (z : Rat) (n : Nat) :
    (terms z n).1 = ∑ k ∈ Finset.range n, z^k/(k.factorial : Rat) := by
  induction n with
  | zero => simp [terms]
  | succ n ih => simp [terms, ih, terms_next, Finset.sum_range_succ]

theorem reduced_exp_bounds {x : Real} {n : Nat} (hx : 0 ≤ x) (half : x ≤ 1 / 2)
    (hn : 0 < n) :
    (∑ k ∈ Finset.range n, x^k/(k.factorial : Real)) ≤ Real.exp x ∧
    Real.exp x ≤ (∑ k ∈ Finset.range n, x^k/(k.factorial : Real)) +
      2*(x^n/(n.factorial : Real)) := by
  constructor
  · exact Real.sum_le_exp_of_nonneg hx n
  · have h := Real.exp_bound' hx (show x ≤ 1 by linarith) hn
    have hnf : (0 : Real) < n := by exact_mod_cast hn
    have hf : (0 : Real) < n.factorial := by positivity
    have hnext : (n+1 : Real) ≤ 2*n := by
      have hi : (1 : Real) ≤ n := by exact_mod_cast hn
      linarith
    have hratio : (n+1 : Real)/((n.factorial : Real)*n) ≤ 2/(n.factorial : Real) := by
      apply (div_le_div_iff₀ (mul_pos hf hnf) hf).mpr
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hratio (pow_nonneg hx n)
    have hremainder : x^n*(n+1)/((n.factorial : Real)*n) ≤
        2*(x^n/(n.factorial : Real)) := by
      calc
        x^n*(n+1)/((n.factorial : Real)*n) = x^n*((n+1)/((n.factorial : Real)*n)) := by ring
        _ ≤ x^n*(2/(n.factorial : Real)) := hm
        _ = 2*(x^n/(n.factorial : Real)) := by ring
    linarith

theorem endpoints_sound {z : Rat} {n : Nat} (hz : 0 ≤ z) (half : z ≤ 1 / 2)
    (hn : 0 < n) :
    (lower z n : Real) ≤ Real.exp z ∧ Real.exp z ≤ (upper z n : Real) := by
  have hh : (z : Real) ≤ 1 / 2 := by
    have hcast : (z : Real) ≤ ((1 / 2 : Rat) : Real) := by exact_mod_cast half
    norm_num at hcast
    exact hcast
  have h := reduced_exp_bounds (x := (z : Real)) (by exact_mod_cast hz) hh hn
  simpa [lower, upper, terms_sum, terms_next] using h

theorem enclose_sound {z : Rat} {n : Nat} {e : Int} {result : Ball.Dyadic}
    (success : enclose z n e = some result) :
    (result.lower : Real) ≤ Real.exp z ∧ Real.exp z ≤ (result.upper : Real) := by
  unfold enclose at success
  split_ifs at success with h
  · have heq : roundBounds (lower z n) (upper z n) e = result := Option.some.inj success
    subst result
    exact roundBounds_contains_real e (endpoints_sound h.1 h.2.1 h.2.2)

theorem check_sound {z : Rat} {n : Nat} {result : Ball.Dyadic}
    (accepted : check z n result = true) :
    (result.lower : Real) ≤ Real.exp z ∧ Real.exp z ≤ (result.upper : Real) := by
  simp only [check, decide_eq_true_eq] at accepted
  have h := endpoints_sound accepted.1 accepted.2.1 accepted.2.2.1
  constructor
  · have hl : (result.lower : Real) ≤ (lower z n : Real) := by exact_mod_cast accepted.2.2.2.1
    exact hl.trans h.1
  · have hh : (upper z n : Real) ≤ (result.upper : Real) := by exact_mod_cast accepted.2.2.2.2
    exact h.2.trans hh

theorem squareChain_sound {ball : Ball.Dyadic} {x : Real} (steps : List Int)
    (hx : (ball.lower : Real) ≤ x ∧ x ≤ (ball.upper : Real)) :
    ((squareChain ball steps).lower : Real) ≤ x^(2^steps.length) ∧
      x^(2^steps.length) ≤ ((squareChain ball steps).upper : Real) := by
  induction steps generalizing ball x with
  | nil => simpa [squareChain] using hx
  | cons e rest ih =>
    have h := ih (ball := mul ball ball e) (x := x*x) (mul_contains_real e hx hx)
    have he : (x*x)^(2^rest.length) = x^(2^(e::rest).length) := by
      calc
        (x*x)^(2^rest.length) = (x^2)^(2^rest.length) := by rw [pow_two]
        _ = x^(2*(2^rest.length)) := by rw [pow_mul]
        _ = x^(2^(e::rest).length) := by
          congr 1
          simp only [List.length_cons, pow_succ]
          omega
    simpa only [squareChain, he] using h

theorem enclosePositive_sound {x : Rat} {n : Nat} {e : Int} {steps : List Int}
    {result : Ball.Dyadic} (success : enclosePositive x n e steps = some result) :
    (result.lower : Real) ≤ Real.exp x ∧ Real.exp x ≤ (result.upper : Real) := by
  unfold enclosePositive at success
  cases hc : enclose (x/(2^steps.length : Nat)) n e with
  | none =>
    rw [hc] at success
    contradiction
  | some ball =>
    simp only [hc, Option.map_some, Option.some.injEq] at success
    subst result
    have h := squareChain_sound steps (enclose_sound hc)
    have he : Real.exp ((x/(2^steps.length : Nat) : Rat) : Real)^(2^steps.length) = Real.exp x := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      have hp : (2 : Real)^steps.length ≠ 0 := by positivity
      field_simp
    simpa only [he] using h

theorem enclosePoint_sound {x : Rat} {n : Nat} {e : Int} {steps : List Int}
    {result : Ball.Dyadic} (success : enclosePoint x n e steps = some result) :
    (result.lower : Real) ≤ Real.exp x ∧ Real.exp x ≤ (result.upper : Real) := by
  unfold enclosePoint at success
  split_ifs at success with hx
  · exact enclosePositive_sound success
  · cases hc : enclosePositive (-x) n e steps with
    | none => simp [hc] at success
    | some ball =>
      simp only [hc, Option.bind_some] at success
      have h := reciprocal_contains_real e success (enclosePositive_sound hc)
      have he : 1/Real.exp ((-x : Rat) : Real) = Real.exp x := by
        push_cast
        rw [Real.exp_neg]
        simp
      simpa only [he] using h

theorem encloseBall_sound {input result : Ball.Dyadic} {n : Nat} {e : Int}
    {steps : List Int} {x : Real} (success : encloseBall input n e steps = some result)
    (hx : (input.lower : Real) ≤ x ∧ x ≤ (input.upper : Real)) :
    (result.lower : Real) ≤ Real.exp x ∧ Real.exp x ≤ (result.upper : Real) := by
  unfold encloseBall at success
  cases hl : enclosePoint input.lower n e steps with
  | none => simp [hl] at success
  | some left =>
    cases hr : enclosePoint input.upper n e steps with
    | none => simp [hl, hr] at success
    | some right =>
      simp only [hl, hr, Option.bind_some, Option.map_some, Option.some.injEq] at success
      subst result
      have hleft := enclosePoint_sound hl
      have hright := enclosePoint_sound hr
      apply roundBounds_contains_real e
      exact ⟨hleft.1.trans (Real.exp_le_exp.mpr hx.1),
        (Real.exp_le_exp.mpr hx.2).trans hright.2⟩

end Rhone.Computation.BallExp
