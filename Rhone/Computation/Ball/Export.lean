/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic

/-! # Exact relative-error checker for finite binary64 ball exports -/

@[expose] public section
namespace Rhone.Computation.BallExport
open Rhone.Computation.Ball

def absRat (x : Rat) : Rat := if x < 0 then -x else x

def decode (word : Nat) : Option Rat :=
  if word < 2^64 then
    let exponent : Nat := (word / 2^52) % 2048
    let fraction : Nat := word % 2^52
    if exponent = 2047 then none
    else
      let coefficient : Nat := if exponent = 0 then fraction else fraction + 2^52
      let signed : Rat := if 2^63 ≤ word then -(coefficient : Rat) else (coefficient : Rat)
      some (signed * unit (if exponent = 0 then -1074 else (exponent : Int)-1075))
  else none

def endpointError (ball : Ball.Dyadic) (value : Rat) : Rat :=
  max (absRat (value-ball.lower)) (absRat (value-ball.upper))

def minMagnitude (ball : Ball.Dyadic) : Rat :=
  if ball.lower ≤ 0 ∧ 0 ≤ ball.upper then 0
  else min (absRat ball.lower) (absRat ball.upper)

def checkRelative (ball : Ball.Dyadic) (word : Nat) : Bool :=
  match decode word with
  | none => false
  | some value => decide (0 < minMagnitude ball ∧
      endpointError ball value ≤ unit (-53) * minMagnitude ball)

end Rhone.Computation.BallExport
