/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.Basic
public import Rhone.Computation.Ball.Export

/-! # Executable logarithm enclosure -/

@[expose] public section
namespace Rhone.Computation.BallLog

def argument (y : Rat) : Rat := (y-1)/(y+1)

def terms (z : Rat) : Nat → Rat × Rat
  | 0 => (0,z)
  | n+1 => let state := terms z n
           (state.1+2*state.2/(2*n+1 : Nat),state.2*z*z)

def lower (y : Rat) (n : Nat) : Rat :=
  let state := terms (argument y) n
  state.1-3*BallExport.absRat state.2

def upper (y : Rat) (n : Nat) : Rat :=
  let state := terms (argument y) n
  state.1+3*BallExport.absRat state.2

def encloseReduced (y : Rat) (n : Nat) (e : Int) : Option Ball.Dyadic :=
  if 1/2 ≤ y ∧ y ≤ 2 ∧ 0 < n then
    some (Ball.roundBounds (lower y n) (upper y n) e)
  else none

def enclosePoint (x : Rat) (k : Int) (n : Nat) (e : Int) : Option Ball.Dyadic :=
  if 0 < x then
    (encloseReduced (x/Ball.unit k) n e).bind (fun normalized =>
      (encloseReduced 2 n e).map (fun ln2 =>
        Ball.add normalized (Ball.mul ⟨k,0,0⟩ ln2 e) e))
  else none

def encloseEndpoints (lo hi : Rat) (kl kh : Int) (n : Nat) (e : Int) : Option Ball.Dyadic :=
  (enclosePoint lo kl n e).bind (fun left =>
    (enclosePoint hi kh n e).map (fun right =>
      Ball.roundBounds left.lower right.upper e))

def encloseBall (input : Ball.Dyadic) (kl kh : Int) (n : Nat) (e : Int) : Option Ball.Dyadic :=
  encloseEndpoints input.lower input.upper kl kh n e

def encloseLog1p (input : Ball.Dyadic) (kl kh : Int) (n : Nat) (e : Int) : Option Ball.Dyadic :=
  encloseEndpoints (input.lower+1) (input.upper+1) kl kh n e

end Rhone.Computation.BallLog
