/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-! # Kernel-verified arbitrary-precision dyadic ball arithmetic -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

section LibraryCopies

attribute [-instance] NPow.toPow Rat.instInf Rat.instSup
attribute [default_instance 10001] instPowNat

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Basic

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

end Rhone.Computation.Ball

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Export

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

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Exp

namespace Rhone.Computation.BallExp
open Rhone.Computation.Ball

def terms (z : Rat) : Nat → Rat × Rat
  | 0 => (0,1)
  | n+1 => let state := terms z n
           (state.1+state.2, state.2*z/(n+1 : Nat))

def lower (z : Rat) (n : Nat) : Rat := (terms z n).1

def upper (z : Rat) (n : Nat) : Rat := (terms z n).1+2*(terms z n).2

def enclose (z : Rat) (n : Nat) (exponent : Int) : Option Ball.Dyadic :=
  if 0 ≤ z ∧ z ≤ 1/2 ∧ 0 < n then
    some (roundBounds (lower z n) (upper z n) exponent)
  else none

def squareChain (ball : Ball.Dyadic) : List Int → Ball.Dyadic
  | [] => ball
  | e::rest => squareChain (mul ball ball e) rest

def enclosePositive (x : Rat) (n : Nat) (e : Int) (steps : List Int) : Option Ball.Dyadic :=
  (enclose (x/(2^steps.length : Nat)) n e).map (fun ball => squareChain ball steps)

def enclosePoint (x : Rat) (n : Nat) (e : Int) (steps : List Int) : Option Ball.Dyadic :=
  if 0 ≤ x then enclosePositive x n e steps
  else (enclosePositive (-x) n e steps).bind (fun ball => reciprocal ball e)

def encloseBall (input : Ball.Dyadic) (n : Nat) (e : Int) (steps : List Int) : Option Ball.Dyadic :=
  (enclosePoint input.lower n e steps).bind (fun left =>
    (enclosePoint input.upper n e steps).map (fun right =>
      roundBounds left.lower right.upper e))

end Rhone.Computation.BallExp

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Log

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

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Sqrt

namespace Rhone.Computation.BallSqrt

def sqrtLowerInt (q : Rat) (e : Int) : Int :=
  let u := Ball.unit e
  let s := (q / (u * u)).floor
  (Nat.sqrt s.toNat : Int)

def sqrtUpperInt (q : Rat) (e : Int) : Int :=
  let u := Ball.unit e
  let s := -(-(q / (u * u))).floor
  if s ≤ 0 then 0 else ((Nat.sqrt (s.toNat - 1) + 1 : Nat) : Int)

def sqrt (e : Int) (b : Ball.Dyadic) : Option Ball.Dyadic :=
  if 0 ≤ b.lower then
    some (Ball.encloseIntegers (sqrtLowerInt b.lower e) (sqrtUpperInt b.upper e) e)
  else none

end Rhone.Computation.BallSqrt

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Pow

namespace Rhone.Computation.BallPow

def minSafeExponent : Int := -16384

def maxSafeExponent : Int := 16384

def checkExponentBound (e : Int) : Bool :=
  decide (minSafeExponent ≤ e ∧ e ≤ maxSafeExponent)

def checkBallExponent (b : Ball.Dyadic) : Bool :=
  checkExponentBound b.exponent

def oneBall : Ball.Dyadic := ⟨1, 0, 0⟩

def powNatAux (acc base : Ball.Dyadic) (n : Nat) (e : Int) : Ball.Dyadic :=
  match n with
  | 0 => acc
  | n + 1 =>
    let m := n + 1
    let acc' := if m % 2 = 1 then Ball.mul acc base e else acc
    powNatAux acc' (Ball.mul base base e) (m / 2) e
termination_by n
decreasing_by change (n + 1) / 2 < n + 1; omega

def powNat (b : Ball.Dyadic) (n : Nat) (e : Int) : Ball.Dyadic :=
  powNatAux oneBall b n e

def powInt (b : Ball.Dyadic) (z : Int) (e : Int) : Option Ball.Dyadic :=
  if 0 ≤ z then some (powNat b z.toNat e)
  else (Ball.reciprocal b e).map (fun r => powNat r (-z).toNat e)

def powIntSafe (b : Ball.Dyadic) (z : Int) (e : Int) : Option Ball.Dyadic :=
  if checkExponentBound e && checkBallExponent b then powInt b z e else none

end Rhone.Computation.BallPow

clear_aux_proof_cache
set_main_module Rhone.Computation.Ball.Fixed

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

end LibraryCopies

attribute [default_instance 10002] NPow.toPow

clear_aux_proof_cache
set_main_module Palomar.DyadicBallArithmetic.Challenge

namespace Rhone.Computation.Ball

theorem roundBounds_contains_real {lo hi : Rat} {x : Real} (e : Int)
    (hx : (lo : Real) ≤ x ∧ x ≤ (hi : Real)) :
    ((roundBounds lo hi e).lower : Real) ≤ x ∧
      x ≤ ((roundBounds lo hi e).upper : Real) := by
  sorry

theorem add_contains_real {a b : Dyadic} {x y : Real} (e : Int)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((add a b e).lower : Real) ≤ x+y ∧ x+y ≤ ((add a b e).upper : Real) := by
  sorry

theorem sub_contains_real {a b : Dyadic} {x y : Real} (e : Int)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((sub a b e).lower : Real) ≤ x-y ∧ x-y ≤ ((sub a b e).upper : Real) := by
  sorry

theorem mul_contains_real {a b : Dyadic} {x y : Real} (e : Int)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    ((mul a b e).lower : Real) ≤ x*y ∧ x*y ≤ ((mul a b e).upper : Real) := by
  sorry

theorem reciprocal_contains_real {b result : Dyadic} {y : Real} (e : Int)
    (h : reciprocal b e = some result)
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ 1/y ∧ 1/y ≤ (result.upper : Real) := by
  sorry

theorem div_contains_real {a b result : Dyadic} {x y : Real} (e : Int)
    (h : div a b e = some result)
    (hx : (a.lower : Real) ≤ x ∧ x ≤ (a.upper : Real))
    (hy : (b.lower : Real) ≤ y ∧ y ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x/y ∧ x/y ≤ (result.upper : Real) := by
  sorry

end Rhone.Computation.Ball

namespace Rhone.Computation.BallExp
open Rhone.Computation.Ball

theorem encloseBall_sound {input result : Ball.Dyadic} {n : Nat} {e : Int}
    {steps : List Int} {x : Real} (success : encloseBall input n e steps = some result)
    (hx : (input.lower : Real) ≤ x ∧ x ≤ (input.upper : Real)) :
    (result.lower : Real) ≤ Real.exp x ∧ Real.exp x ≤ (result.upper : Real) := by
  sorry

end Rhone.Computation.BallExp

namespace Rhone.Computation.BallLog

theorem encloseBall_sound {input result : Ball.Dyadic} {kl kh : Int} {n : Nat} {e : Int}
    {x : Real} (success : encloseBall input kl kh n e = some result)
    (hx : (input.lower : Real) ≤ x ∧ x ≤ (input.upper : Real)) :
    (result.lower : Real) ≤ Real.log x ∧ Real.log x ≤ (result.upper : Real) := by
  sorry

theorem encloseLog1p_sound {input result : Ball.Dyadic} {kl kh : Int} {n : Nat} {e : Int}
    {x : Real} (success : encloseLog1p input kl kh n e = some result)
    (hx : (input.lower : Real) ≤ x ∧ x ≤ (input.upper : Real)) :
    (result.lower : Real) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ (result.upper : Real) := by
  sorry

end Rhone.Computation.BallLog

namespace Rhone.Computation.BallSqrt
open Rhone.Computation.Ball

theorem mem_sqrt {e : Int} {b r : Ball.Dyadic} {x : Real}
    (h : sqrt e b = some r)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (r.lower : Real) ≤ Real.sqrt x ∧ Real.sqrt x ≤ (r.upper : Real) := by
  sorry

end Rhone.Computation.BallSqrt

namespace Rhone.Computation.BallPow

theorem mem_powIntSafe {b result : Ball.Dyadic} {x : Real} {z e : Int}
    (h : powIntSafe b z e = some result)
    (hx : (b.lower : Real) ≤ x ∧ x ≤ (b.upper : Real)) :
    (result.lower : Real) ≤ x ^ z ∧ x ^ z ≤ (result.upper : Real) := by
  sorry

end Rhone.Computation.BallPow

namespace Rhone.Computation.BallFixed

theorem encloseExp_sound {z : Rat} {bits n : Nat} {e : Int} {result : Ball.Dyadic}
    (success : encloseExp z bits n e = some result) :
    (result.lower : Real) ≤ Real.exp z ∧ Real.exp z ≤ (result.upper : Real) := by
  sorry

theorem encloseLog_sound {y : Rat} {bits n : Nat} {e : Int} {result : Ball.Dyadic}
    (success : encloseLog y bits n e = some result) :
    (result.lower : Real) ≤ Real.log y ∧ Real.log y ≤ (result.upper : Real) := by
  sorry

end Rhone.Computation.BallFixed

namespace Rhone.Computation.BallLimbs

end Rhone.Computation.BallLimbs

namespace Rhone.Computation.BallExport
open Rhone.Computation.Ball

theorem checkRelative_sound {ball : Ball.Dyadic} {word : Nat} {x : Real}
    (accepted : checkRelative ball word = true)
    (hx : (ball.lower : Real) ≤ x ∧ x ≤ (ball.upper : Real)) :
    ∃ value : Rat, decode word = some value ∧
      |(value : Real)-x| ≤ (2 : Real)^(-53 : Int) * |x| := by
  sorry

end Rhone.Computation.BallExport
