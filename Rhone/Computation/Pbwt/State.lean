/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Pbwt.Basic

/-! # Independent PBWT state checker -/

@[expose] public section
namespace Rhone.Computation.PbwtState
open Pbwt

def natLe (a b : Nat) : Bool := decide (a ≤ b)

def permutation (sampleCount : Nat) (order : List Nat) : Bool :=
  decide (order.mergeSort natLe = List.range sampleCount)

def ordered (allele : Nat → Nat → Bool) (k : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::rest => lexLe (reversePrefix allele a k) (reversePrefix allele b k) &&
      ordered allele k (b::rest)

def check (allele : Nat → Nat → Bool) (sampleCount k : Nat) (rows : List Entry) : Bool :=
  permutation sampleCount (rows.map Entry.sample) &&
  ordered allele k (rows.map Entry.sample) &&
  decide (rows = annotate allele k none (rows.map Entry.sample))

abbrev Panel := Array (Array Bool)

def allele (panel : Panel) (sample site : Nat) : Bool :=
  ((panel[sample]?).bind (fun row => row[site]?)).getD false

def panelCheck (panel : Panel) (k : Nat) (rows : List Entry) : Bool :=
  panel.toList.all (fun row => decide (k ≤ row.size)) && check (allele panel) panel.size k rows

def PanelValid (panel : Panel) (k : Nat) (rows : List Entry) : Prop :=
  (∀ row ∈ panel.toList, k ≤ row.size) ∧
    ValidState (allele panel) (List.range panel.size) k rows

end Rhone.Computation.PbwtState
