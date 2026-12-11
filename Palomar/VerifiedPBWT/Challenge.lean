/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Init

/-! # Verified binary PBWT prefix updates, divergence refinement, and state validity -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

set_main_module Rhone.Computation.Pbwt.Basic

namespace Rhone.Computation.Pbwt

def lexLe : List Bool → List Bool → Bool
  | [],_ => true
  | _::_,[] => false
  | a::rest,b::tail => if a == b then lexLe rest tail else !a && b

def reversePrefix (allele : Nat → Nat → Bool) (sample : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => allele sample k::reversePrefix allele sample k

def updateOrder (bit : Nat → Bool) (order : List Nat) : List Nat :=
  order.filter (fun sample => !bit sample) ++ order.filter bit

def orders (allele : Nat → Nat → Bool) (initial : List Nat) : Nat → List Nat
  | 0 => initial
  | k+1 => updateOrder (fun sample => allele sample k) (orders allele initial k)

structure Entry where
  sample : Nat
  start : Nat
  deriving DecidableEq, Repr

def scan (bit : Nat → Bool) : List Entry → Nat → Nat → List Entry × List Entry
  | [],_,_ => ([],[])
  | entry::rest,p,q =>
      let nextP := max p entry.start
      let nextQ := max q entry.start
      if bit entry.sample then
        let next := scan bit rest nextP 0
        (next.1,{entry with start := nextQ}::next.2)
      else
        let next := scan bit rest 0 nextQ
        ({entry with start := nextP}::next.1,next.2)

def update (bit : Nat → Bool) (k : Nat) (rows : List Entry) : List Entry :=
  let next := scan bit rows (k+1) (k+1)
  next.1++next.2

def matchStart (allele : Nat → Nat → Bool) (first second : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if allele first k == allele second k then matchStart allele first second k
    else k+1

def rowStart (allele : Nat → Nat → Bool) (k : Nat) (previous : Option Nat)
    (sample : Nat) : Nat :=
  match previous with
  | none => k
  | some first => matchStart allele first sample k

def annotate (allele : Nat → Nat → Bool) (k : Nat) : Option Nat → List Nat → List Entry
  | _,[] => []
  | previous,sample::rest =>
      ⟨sample,rowStart allele k previous sample⟩::annotate allele k (some sample) rest

def states (allele : Nat → Nat → Bool) (initial : List Nat) : Nat → List Entry
  | 0 => initial.map (fun sample => ⟨sample,0⟩)
  | k+1 => update (fun sample => allele sample k) k (states allele initial k)

def ValidState (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat)
    (rows : List Entry) : Prop :=
  (rows.map Entry.sample).Perm initial ∧
  (rows.map Entry.sample).Pairwise
    (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k)) ∧
  rows = annotate allele k none (rows.map Entry.sample)

end Rhone.Computation.Pbwt

set_main_module Palomar.VerifiedPBWT.Challenge

clear_aux_proof_cache

namespace Rhone.Computation.Pbwt

/-- Source: durbin2014_pbwt, Section 2.1, Algorithm 1. -/
theorem orders_perm (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    (orders allele initial k).Perm initial := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1, Algorithm 1. -/
theorem orders_sorted (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    (orders allele initial k).Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k)) := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1. -/
theorem matchStart_suffix (allele : Nat → Nat → Bool) (first second k : Nat) :
    ∀ j, matchStart allele first second k ≤ j → j < k →
      allele first j = allele second j := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1. -/
theorem matchStart_previous_mismatch (allele : Nat → Nat → Bool)
    (first second k : Nat) (h : 0 < matchStart allele first second k) :
    allele first (matchStart allele first second k-1) ≠
      allele second (matchStart allele first second k-1) := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1. -/
theorem matchStart_between (allele : Nat → Nat → Bool) (first middle last k : Nat)
    (hab : lexLe (reversePrefix allele first k) (reversePrefix allele middle k))
    (hbc : lexLe (reversePrefix allele middle k) (reversePrefix allele last k)) :
    matchStart allele first last k =
      max (matchStart allele first middle k) (matchStart allele middle last k) := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1, Algorithm 2. -/
theorem update_refines (allele : Nat → Nat → Bool) (k : Nat) (order : List Nat)
    (hsorted : order.Pairwise
      (fun a b => lexLe (reversePrefix allele a k) (reversePrefix allele b k))) :
    update (fun sample => allele sample k) k (annotate allele k none order) =
      annotate allele (k+1) none (updateOrder (fun sample => allele sample k) order) := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1, Algorithms 1 and 2. -/
theorem states_refines (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    states allele initial k = annotate allele k none (orders allele initial k) := by
  sorry

/-- Source: durbin2014_pbwt, Section 2.1, Algorithms 1 and 2. -/
theorem states_valid (allele : Nat → Nat → Bool) (initial : List Nat) (k : Nat) :
    ValidState allele initial k (states allele initial k) := by
  sorry

end Rhone.Computation.Pbwt
