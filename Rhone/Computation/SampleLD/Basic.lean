/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init

/-! # Exact paired-dosage sample correlation -/

@[expose] public section
namespace Rhone.Computation.SampleLD

structure CrossProducts where
  called : Nat
  sum_x : Nat
  sum_y : Nat
  square_x : Nat
  square_y : Nat
  product : Nat
  deriving DecidableEq, Repr

inductive Undefined where
  | insufficientPairs
  | monomorphic
  deriving DecidableEq, Repr

inductive Result where
  | value (r2 : Rat)
  | undefined (reason : Undefined)
  deriving DecidableEq, Repr

def selected (xs ys : Array (Option Nat)) : List (Nat × Nat) :=
  (xs.toList.zip ys.toList).filterMap fun pair =>
    match pair.1, pair.2 with
    | some a, some b => some (a, b)
    | _, _ => none

def addPair (s : CrossProducts) (pair : Nat × Nat) : CrossProducts :=
  ⟨s.called + 1, s.sum_x + pair.1, s.sum_y + pair.2,
    s.square_x + pair.1 * pair.1, s.square_y + pair.2 * pair.2,
    s.product + pair.1 * pair.2⟩

def ofPairs (pairs : List (Nat × Nat)) : CrossProducts :=
  pairs.foldl addPair ⟨0, 0, 0, 0, 0, 0⟩

def covariance (s : CrossProducts) : Int :=
  (s.called : Int) * (s.product : Int) - (s.sum_x : Int) * (s.sum_y : Int)

def variationX (s : CrossProducts) : Int :=
  (s.called : Int) * (s.square_x : Int) - (s.sum_x : Int) * (s.sum_x : Int)

def variationY (s : CrossProducts) : Int :=
  (s.called : Int) * (s.square_y : Int) - (s.sum_y : Int) * (s.sum_y : Int)

def evaluate (s : CrossProducts) : Result :=
  if s.called < 2 then .undefined .insufficientPairs
  else if variationX s = 0 ∨ variationY s = 0 then .undefined .monomorphic
  else .value (((covariance s * covariance s : Int) : Rat) /
    ((variationX s * variationY s : Int) : Rat))

end Rhone.Computation.SampleLD
