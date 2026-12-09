/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Init

/-! # Integer construction of a rounded binary64 mantissa -/

@[expose] public section
namespace Rhone.Computation.Binary64IntegerMantissa

def roundQuotient (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  let twice := r <<< 1
  if d < twice then q + 1
  else if twice = d then q + (q &&& 1) else q

def scaledNumerator (n : Nat) (e : Int) : Nat :=
  let t := 52 - e
  if 0 ≤ t then n <<< t.toNat else n

def scaledDenominator (d : Nat) (e : Int) : Nat :=
  let t := 52 - e
  if 0 ≤ t then d else d <<< (-t).toNat

def mantissa (n d : Nat) (e : Int) : Nat :=
  roundQuotient (scaledNumerator n e) (scaledDenominator d e)

end Rhone.Computation.Binary64IntegerMantissa
