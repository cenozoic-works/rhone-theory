/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic
public import Rhone.Computation.Ball.Log

/-! # Directed integer endpoint operations -/

@[expose] public section
namespace Rhone.Computation.BallFixed

structure Bounds where
  lo : Int
  hi : Int
  deriving BEq, Inhabited

def point (x : Int) : Bounds := ⟨x,x⟩

def add (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩

def productLower (a b : Bounds) : Int :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))

def productUpper (a b : Bounds) : Int :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))

def divide (a : Bounds) (divisor : Nat) : Bounds :=
  ⟨a.lo/(divisor : Int), -((-a.hi)/(divisor : Int))⟩

def mul (a b : Bounds) (bits : Nat) : Bounds :=
  divide ⟨productLower a b,productUpper a b⟩ (2^bits)

def fromRat (x : Rat) (bits : Nat) : Bounds :=
  let scaled := x*(2^bits : Nat)
  ⟨scaled.floor,-(-scaled).floor⟩

def expState (z : Bounds) (bits : Nat) : Nat → Bounds × Bounds
  | 0 => (point 0,point (2^bits : Nat))
  | n+1 => let state := expState z bits n
           (add state.1 state.2, divide (mul state.2 z bits) (n+1))

def encloseExp (z : Rat) (bits n : Nat) (exponent : Int) : Option Ball.Dyadic :=
  if 0 ≤ z ∧ z ≤ 1/2 ∧ 0 < n then
    let state := expState (fromRat z bits) bits n
    let scale : Rat := (2^bits : Nat)
    some (Ball.roundBounds ((state.1.lo : Rat)/scale)
      (((state.1.hi+2*state.2.hi : Int) : Rat)/scale) exponent)
  else none

def absInt (x : Int) : Int := if x < 0 then -x else x

def absBound (a : Bounds) : Int := max (absInt a.lo) (absInt a.hi)

def logState (z square : Bounds) (bits : Nat) : Nat → Bounds × Bounds
  | 0 => (point 0,z)
  | n+1 => let state := logState z square bits n
           (add state.1 (divide (add state.2 state.2) (2*n+1)),mul state.2 square bits)

def encloseLog (y : Rat) (bits n : Nat) (exponent : Int) : Option Ball.Dyadic :=
  if 1/2 ≤ y ∧ y ≤ 2 ∧ 0 < n then
    let z := BallLog.argument y
    let state := logState (fromRat z bits) (fromRat (z*z) bits) bits n
    let error := 3*absBound state.2
    let scale : Rat := (2^bits : Nat)
    some (Ball.roundBounds (((state.1.lo-error : Int) : Rat)/scale)
      (((state.1.hi+error : Int) : Rat)/scale) exponent)
  else none

end Rhone.Computation.BallFixed
