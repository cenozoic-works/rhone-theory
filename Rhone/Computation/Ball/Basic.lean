/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init

/-! # Executable integer dyadic balls -/

@[expose] public section
namespace Rhone.Computation.Ball

structure Dyadic where
  mantissa : Int
  exponent : Int
  radius : Nat
  deriving BEq, Inhabited

def unit (exponent : Int) : Rat :=
  if 0 ≤ exponent then ((2 ^ exponent.toNat : Nat) : Rat)
  else 1 / ((2 ^ (-exponent).toNat : Nat) : Rat)

def Dyadic.lower (b : Dyadic) : Rat := (b.mantissa - (b.radius : Int) : Int) * unit b.exponent

def Dyadic.upper (b : Dyadic) : Rat := (b.mantissa + (b.radius : Int) : Int) * unit b.exponent

def encloseIntegers (lo hi exponent : Int) : Dyadic :=
  let midpoint := (lo + hi) / 2
  ⟨midpoint, exponent, (max (midpoint - lo) (hi - midpoint)).toNat⟩

def roundBounds (lo hi : Rat) (exponent : Int) : Dyadic :=
  let q := unit exponent
  encloseIntegers (lo / q).floor (-(-hi / q).floor) exponent

def add (a b : Dyadic) (exponent : Int) : Dyadic :=
  roundBounds (a.lower + b.lower) (a.upper + b.upper) exponent

def sub (a b : Dyadic) (exponent : Int) : Dyadic :=
  roundBounds (a.lower - b.upper) (a.upper - b.lower) exponent

def endpointProductLower (al ah bl bh : Rat) : Rat :=
  min (min (al*bl) (al*bh)) (min (ah*bl) (ah*bh))

def endpointProductUpper (al ah bl bh : Rat) : Rat :=
  max (max (al*bl) (al*bh)) (max (ah*bl) (ah*bh))

def productLower (a b : Dyadic) : Rat := endpointProductLower a.lower a.upper b.lower b.upper

def productUpper (a b : Dyadic) : Rat := endpointProductUpper a.lower a.upper b.lower b.upper

def mul (a b : Dyadic) (exponent : Int) : Dyadic :=
  roundBounds (productLower a b) (productUpper a b) exponent

def reciprocal (a : Dyadic) (exponent : Int) : Option Dyadic :=
  if a.lower ≤ 0 ∧ 0 ≤ a.upper then none
  else some (roundBounds (1 / a.upper) (1 / a.lower) exponent)

def div (a b : Dyadic) (exponent : Int) : Option Dyadic :=
  if b.lower ≤ 0 ∧ 0 ≤ b.upper then none
  else some (roundBounds
    (endpointProductLower a.lower a.upper (1/b.upper) (1/b.lower))
    (endpointProductUpper a.lower a.upper (1/b.upper) (1/b.lower)) exponent)

def checkBounds (lo hi : Rat) (result : Dyadic) : Bool :=
  decide (lo ≤ hi ∧ result.lower ≤ lo ∧ hi ≤ result.upper)

end Rhone.Computation.Ball
