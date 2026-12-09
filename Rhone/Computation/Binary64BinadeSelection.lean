/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Init

/-! # Integer selection of the binary64 binade of a positive rational -/

@[expose] public section
namespace Rhone.Computation.Binary64BinadeSelection

def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def initialExponent (n d : Nat) : Int := (bitLength n : Int) - (bitLength d : Int)

def gePow2 (n d : Nat) (e : Int) : Bool :=
  if 0 ≤ e then decide (d <<< e.toNat ≤ n)
  else decide (d ≤ n <<< (-e).toNat)

def exponent (n d : Nat) : Int :=
  let e := initialExponent n d
  if gePow2 n d e then e else e - 1

end Rhone.Computation.Binary64BinadeSelection
