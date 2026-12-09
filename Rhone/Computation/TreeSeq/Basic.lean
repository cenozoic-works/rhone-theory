/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Init

/-! # Finite node and edge topology checker -/

@[expose] public section
namespace Rhone.Computation.TreeSeq

structure Edge where
  left : Rat
  right : Rat
  parent : Nat
  child : Nat
  deriving DecidableEq, Repr

structure Tables where
  sequenceLength : Rat
  nodeTimes : Array Rat
  edges : List Edge
  deriving Repr

def timeAt (table : Tables) (node : Nat) : Rat := table.nodeTimes[node]?.getD 0

def LocalValid (table : Tables) (edge : Edge) : Prop :=
  0 ≤ edge.left ∧ edge.left < edge.right ∧ edge.right ≤ table.sequenceLength ∧
  edge.parent < table.nodeTimes.size ∧ edge.child < table.nodeTimes.size ∧
  timeAt table edge.child < timeAt table edge.parent

instance (table : Tables) (edge : Edge) : Decidable (LocalValid table edge) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def Before (a b : Edge) : Prop :=
  a.child < b.child ∨ (a.child = b.child ∧ a.left < a.right ∧
    a.right ≤ b.left ∧ b.left < b.right)

instance (a b : Edge) : Decidable (Before a b) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _ ∧ _)))

def edgeLe (a b : Edge) : Bool :=
  decide (a.child < b.child ∨ (a.child = b.child ∧ a.left ≤ b.left))

def separated : List Edge → Bool
  | [] => true
  | [_] => true
  | a::b::rest => decide (Before a b) && separated (b::rest)

def check (table : Tables) : Bool :=
  decide (0 < table.sequenceLength) &&
  table.edges.all (fun edge => decide (LocalValid table edge)) &&
  separated (table.edges.mergeSort edgeLe)

def Apart (a b : Edge) : Prop :=
  a.child ≠ b.child ∨ a.right ≤ b.left ∨ b.right ≤ a.left

def Valid (table : Tables) : Prop :=
  0 < table.sequenceLength ∧
  (∀ edge ∈ table.edges, LocalValid table edge) ∧ table.edges.Pairwise Apart

end Rhone.Computation.TreeSeq
