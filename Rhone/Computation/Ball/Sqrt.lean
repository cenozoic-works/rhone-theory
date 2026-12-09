/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic

/-! # Executable outward dyadic ball square root -/

@[expose] public section
namespace Rhone.Computation.BallSqrt

def sqrtLowerInt (q : Rat) (e : Int) : Int :=
  let u := Ball.unit e
  let s := (q / (u * u)).floor
  (Nat.sqrt s.toNat : Int)

def sqrtUpperInt (q : Rat) (e : Int) : Int :=
  let u := Ball.unit e
  let s := -(-(q / (u * u))).floor
  if s ≤ 0 then 0 else ((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int)

def sqrtPoint (q : Rat) (e : Int) : Option Ball.Dyadic :=
  if 0 ≤ q then
    some (Ball.encloseIntegers (sqrtLowerInt q e) (sqrtUpperInt q e) e)
  else none

def sqrt (e : Int) (b : Ball.Dyadic) : Option Ball.Dyadic :=
  if 0 ≤ b.lower then
    some (Ball.encloseIntegers (sqrtLowerInt b.lower e) (sqrtUpperInt b.upper e) e)
  else none

def sqrtClamped (e : Int) (b : Ball.Dyadic) : Option Ball.Dyadic :=
  if 0 ≤ b.upper then
    some (Ball.encloseIntegers (sqrtLowerInt (max 0 b.lower) e) (sqrtUpperInt b.upper e) e)
  else none

def check (b result : Ball.Dyadic) : Bool :=
  decide (0 ≤ b.lower ∧ 0 ≤ result.lower ∧
    result.lower * result.lower ≤ b.lower ∧ b.upper ≤ result.upper * result.upper)

end Rhone.Computation.BallSqrt
