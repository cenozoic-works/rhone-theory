/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init

/-! # Positional limb arithmetic model -/

@[expose] public section
namespace Rhone.Computation.BallLimbs

def mac (base a b current carry : Nat) : Nat × Nat :=
  let total := a*b+current+carry
  (total%base,total/base)

def value (base : Nat) : List Nat → Nat
  | [] => 0
  | digit::rest => digit+base*value base rest

def row (base a : Nat) : List Nat → List Nat → Nat → Option (List Nat)
  | [],[],carry => some [carry]
  | b::bs,current::rest,carry =>
      let state := mac base a b current carry
      (row base a bs rest state.2).map (fun result => state.1::result)
  | _,_,_ => none

end Rhone.Computation.BallLimbs
