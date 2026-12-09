/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic

/-! # Binary exponentiation and exponent-bound guards for dyadic balls -/

@[expose] public section
namespace Rhone.Computation.BallPow

def minSafeExponent : Int := -16384

def maxSafeExponent : Int := 16384

def checkExponentBound (e : Int) : Bool :=
  decide (minSafeExponent ≤ e ∧ e ≤ maxSafeExponent)

def checkBallExponent (b : Ball.Dyadic) : Bool :=
  checkExponentBound b.exponent

def safeRoundBounds (lo hi : Rat) (e : Int) : Option Ball.Dyadic :=
  if checkExponentBound e then some (Ball.roundBounds lo hi e) else none

def safeMul (a b : Ball.Dyadic) (e : Int) : Option Ball.Dyadic :=
  if checkExponentBound e then some (Ball.mul a b e) else none

def oneBall : Ball.Dyadic := ⟨1, 0, 0⟩

def powNatAux (acc base : Ball.Dyadic) (n : Nat) (e : Int) : Ball.Dyadic :=
  match n with
  | 0 => acc
  | n + 1 =>
    let m := n + 1
    let acc' := if m % 2 = 1 then Ball.mul acc base e else acc
    powNatAux acc' (Ball.mul base base e) (m / 2) e
termination_by n

def powNat (b : Ball.Dyadic) (n : Nat) (e : Int) : Ball.Dyadic :=
  powNatAux oneBall b n e

def powNatSafe (b : Ball.Dyadic) (n : Nat) (e : Int) : Option Ball.Dyadic :=
  if checkExponentBound e && checkBallExponent b then some (powNat b n e) else none

def powInt (b : Ball.Dyadic) (z : Int) (e : Int) : Option Ball.Dyadic :=
  if 0 ≤ z then some (powNat b z.toNat e)
  else (Ball.reciprocal b e).map (fun r => powNat r (-z).toNat e)

def powIntSafe (b : Ball.Dyadic) (z : Int) (e : Int) : Option Ball.Dyadic :=
  if checkExponentBound e && checkBallExponent b then powInt b z e else none

end Rhone.Computation.BallPow
