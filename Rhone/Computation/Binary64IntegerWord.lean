/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Computation.Binary64IntegerMantissa

/-! # Positive integer binary64 carry and masked word construction -/

@[expose] public section
namespace Rhone.Computation.Binary64IntegerWord

def carryExponent (e : Int) (m : Nat) : Int :=
  if m = 2 ^ 53 then e + 1 else e

def carryMantissa (m : Nat) : Nat :=
  if m = 2 ^ 53 then 2 ^ 52 else m

def pack (e : Int) (m : Nat) : Nat :=
  ((e + 1023).toNat <<< 52) ||| (m &&& (2 ^ 52 - 1))

def word (n d : Nat) (e : Int) : Nat :=
  let m := Binary64IntegerMantissa.mantissa n d e
  pack (carryExponent e m) (carryMantissa m)

def emit (n d : Nat) (e : Int) : Option Nat :=
  let m := Binary64IntegerMantissa.mantissa n d e
  let finalExponent := carryExponent e m
  if finalExponent < -1022 ∨ 1023 < finalExponent then none else some (word n d e)

end Rhone.Computation.Binary64IntegerWord
