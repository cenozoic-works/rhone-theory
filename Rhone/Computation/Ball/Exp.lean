/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic

/-! # Exact reduced exponential Taylor certificate -/

@[expose] public section
namespace Rhone.Computation.BallExp
open Rhone.Computation.Ball

def terms (z : Rat) : Nat → Rat × Rat
  | 0 => (0,1)
  | n+1 => let state := terms z n
           (state.1+state.2, state.2*z/(n+1 : Nat))

def lower (z : Rat) (n : Nat) : Rat := (terms z n).1

def upper (z : Rat) (n : Nat) : Rat := (terms z n).1+2*(terms z n).2

def enclose (z : Rat) (n : Nat) (exponent : Int) : Option Ball.Dyadic :=
  if 0 ≤ z ∧ z ≤ 1/2 ∧ 0 < n then
    some (roundBounds (lower z n) (upper z n) exponent)
  else none

def check (z : Rat) (n : Nat) (result : Ball.Dyadic) : Bool :=
  decide (0 ≤ z ∧ z ≤ 1/2 ∧ 0 < n ∧
    result.lower ≤ lower z n ∧ upper z n ≤ result.upper)

def squareChain (ball : Ball.Dyadic) : List Int → Ball.Dyadic
  | [] => ball
  | e::rest => squareChain (mul ball ball e) rest

def enclosePositive (x : Rat) (n : Nat) (e : Int) (steps : List Int) : Option Ball.Dyadic :=
  (enclose (x/(2^steps.length : Nat)) n e).map (fun ball => squareChain ball steps)

def enclosePoint (x : Rat) (n : Nat) (e : Int) (steps : List Int) : Option Ball.Dyadic :=
  if 0 ≤ x then enclosePositive x n e steps
  else (enclosePositive (-x) n e steps).bind (fun ball => reciprocal ball e)

def encloseBall (input : Ball.Dyadic) (n : Nat) (e : Int) (steps : List Int) : Option Ball.Dyadic :=
  (enclosePoint input.lower n e steps).bind (fun left =>
    (enclosePoint input.upper n e steps).map (fun right =>
      roundBounds left.lower right.upper e))

end Rhone.Computation.BallExp
