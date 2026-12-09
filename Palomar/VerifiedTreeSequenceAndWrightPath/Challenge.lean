/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Relation
public import Mathlib.Tactic
public import Mathlib.Tactic.FinCases

/-! # Verified tree-sequence topology, Wright path sums, and partition combinatorics -/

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

set_main_module Rhone.Computation.TreeSeq.Basic
clear_aux_proof_cache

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

set_main_module Rhone.Computation.TreeSeq.Proof
clear_aux_proof_cache

namespace Rhone.Computation.TreeSeq

def ActiveParent (table : Tables) (position : Real) (child parent : Nat) : Prop :=
  ∃ edge ∈ table.edges, edge.child = child ∧ edge.parent = parent ∧
    (edge.left : Real) ≤ position ∧ position < (edge.right : Real)

end Rhone.Computation.TreeSeq

set_main_module Rhone.Computation.Kinship
clear_aux_proof_cache

namespace Rhone.Computation.Kinship

abbrev Ped := List (Option (Nat × Nat))

def parents (ped : Ped) (i : Nat) : Option (Nat × Nat) := (ped[i]?).getD none

def kinshipF (ped : Ped) : Nat → Nat → Nat → Rat
  | 0, _, _ => 0
  | f + 1, i, j =>
    if i = j then
      match parents ped i with
      | none => 1 / 2
      | some (a, b) => (1 + kinshipF ped f a b) / 2
    else if i < j then
      match parents ped j with
      | none => 0
      | some (a, b) => (kinshipF ped f i a + kinshipF ped f i b) / 2
    else
      match parents ped i with
      | none => 0
      | some (a, b) => (kinshipF ped f a j + kinshipF ped f b j) / 2

def kinship (ped : Ped) (i j : Nat) : Rat := kinshipF ped (i + j + 1) i j

def inbreeding (ped : Ped) (i : Nat) : Rat :=
  match parents ped i with
  | none => 0
  | some (a, b) => kinship ped a b

end Rhone.Computation.Kinship

set_main_module Rhone.Computation.WrightPath
clear_aux_proof_cache

namespace Rhone.Computation.WrightPath
open Kinship

def sumBy {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + sumBy f xs

def parentAt (ped : Ped) (i : Nat) (s : Fin 2) : Option Nat :=
  (parents ped i).map fun p => if s = 0 then p.1 else p.2

def branch (ped : Ped) (rest : Nat → List (List (Fin 2))) (i : Nat) (s : Fin 2) :
    List (List (Fin 2)) :=
  match parentAt ped i s with
  | none => []
  | some p => (rest p).map (List.cons s)

def chainsF (ped : Ped) : Nat → Nat → Nat → List (List (Fin 2))
  | 0, _, _ => []
  | f + 1, i, a =>
    (if i = a then [[]] else []) ++
      (branch ped (fun p => chainsF ped f p a) i 0 ++ branch ped (fun p => chainsF ped f p a) i 1)

def chains (ped : Ped) (i a : Nat) : List (List (Fin 2)) := chainsF ped (i + 1) i a

def visited (ped : Ped) (i : Nat) : List (Fin 2) → List Nat
  | [] => [i]
  | s :: l =>
    i :: (match parentAt ped i s with
      | none => []
      | some p => visited ped p l)

def pathSum (ped : Ped) (n i j : Nat) : Rat :=
  sumBy (fun a => sumBy (fun c₁ => sumBy (fun c₂ =>
    if (visited ped i c₁).all (fun x => !(visited ped j c₂).contains x || x == a) then
      (1 / 2 : Rat) ^ (c₁.length + c₂.length + 1) * (1 + inbreeding ped a)
    else 0) (chains ped j a)) (chains ped i a)) (List.range n)

end Rhone.Computation.WrightPath

set_main_module Rhone.Combinatorics.Pedigree
clear_aux_proof_cache

namespace Rhone.Combinatorics

structure Pedigree (n : ℕ) where
  parents : Fin n → Option (Fin n × Fin n)
  parents_lt : ∀ i p, parents i = some p → p.1 < i ∧ p.2 < i

namespace Pedigree

variable {n : ℕ} (P : Pedigree n)

def parent (i : Fin n) (s : Fin 2) : Option (Fin n) :=
  (P.parents i).map fun p => if s = 0 then p.1 else p.2

def follow : Fin n → List (Fin 2) → Option (Fin n)
  | i, [] => some i
  | i, s :: l => (P.parent i s).bind fun p => follow p l

def visited : Fin n → List (Fin 2) → Finset (Fin n)
  | i, [] => {i}
  | i, s :: l =>
    insert i (match P.parent i s with
      | none => ∅
      | some p => visited p l)

end Pedigree

end Rhone.Combinatorics

set_main_module Rhone.Computation.KinshipProof
clear_aux_proof_cache

namespace Rhone.Computation.Kinship
open Rhone.Combinatorics

def pedList {n : Nat} (P : Pedigree n) : Ped :=
  List.ofFn fun i => (P.parents i).map fun p => (p.1.val, p.2.val)

end Rhone.Computation.Kinship

set_main_module Palomar.VerifiedTreeSequenceAndWrightPath.Challenge
clear_aux_proof_cache

section TreeSeq

namespace Rhone.Computation.TreeSeq

theorem check_sound {table : Tables} (h : check table = true) : Valid table := by
  sorry

theorem check_complete {table : Tables} (h : Valid table) : check table = true := by
  sorry

theorem check_iff (table : Tables) : check table = true ↔ Valid table := by
  sorry

theorem active_parent_indices_time {table : Tables} {position : Real} {child parent : Nat}
    (hcheck : check table = true) (hparent : ActiveParent table position child parent) :
    child < table.nodeTimes.size ∧ parent < table.nodeTimes.size ∧
      timeAt table child < timeAt table parent := by
  sorry

theorem active_parent_unique {table : Tables} {position : Real} {child p q : Nat}
    (hcheck : check table = true) (hp : ActiveParent table position child p)
    (hq : ActiveParent table position child q) : p = q := by
  sorry

theorem active_path_time {table : Tables} {position : Real} {child ancestor : Nat}
    (hcheck : check table = true)
    (hpath : Relation.TransGen (ActiveParent table position) child ancestor) :
    timeAt table child < timeAt table ancestor := by
  sorry

theorem active_acyclic {table : Tables} (hcheck : check table = true)
    (position : Real) (node : Nat) :
    ¬Relation.TransGen (ActiveParent table position) node node := by
  sorry

end Rhone.Computation.TreeSeq

end TreeSeq

section PedigreeCombinatorics

namespace Rhone.Combinatorics

namespace Pedigree

variable {n : ℕ} (P : Pedigree n)

theorem parent_lt {i p : Fin n} {s : Fin 2} (h : P.parent i s = some p) : p < i := by
  sorry

theorem follow_le {i a : Fin n} {l : List (Fin 2)} (h : P.follow i l = some a) : a ≤ i := by
  sorry

theorem follow_eq_self_iff (i : Fin n) (l : List (Fin 2)) :
    P.follow i l = some i ↔ l = [] := by
  sorry

theorem visited_le {i v : Fin n} {l : List (Fin 2)} (h : v ∈ P.visited i l) : v ≤ i := by
  sorry

end Pedigree

end Rhone.Combinatorics

end PedigreeCombinatorics

section WrightPath

namespace Rhone.Computation.WrightPath
open Kinship Rhone.Combinatorics

theorem parentAt_eq {n : Nat} (P : Pedigree n) (i : Fin n) (s : Fin 2) :
    parentAt (pedList P) i.val s = (P.parent i s).map Fin.val := by
  sorry

theorem mem_branch {n : Nat} (P : Pedigree n) (i : Fin n) (s : Fin 2)
    (rest : Nat → List (List (Fin 2))) (R : Fin n → Finset (List (Fin 2)))
    (hR : ∀ q : Fin n, q < i → ∀ c, c ∈ rest q.val ↔ c ∈ R q) (t : Fin 2) (l : List (Fin 2)) :
    t :: l ∈ branch (pedList P) rest i.val s ↔ t = s ∧ ∃ q, P.parent i s = some q ∧ l ∈ R q := by
  sorry

theorem chainsF_nodup (ped : Ped) (f i a : Nat) : (chainsF ped f i a).Nodup := by
  sorry

theorem mem_visited {n : Nat} (P : Pedigree n) (c : List (Fin 2)) :
    ∀ (i : Fin n) (y : Nat), y ∈ visited (pedList P) i.val c ↔
      ∃ x : Fin n, x.val = y ∧ x ∈ P.visited i c := by
  sorry

theorem visited_test_iff {n : Nat} (P : Pedigree n) (i j a : Fin n) (c₁ c₂ : List (Fin 2)) :
    ((visited (pedList P) i.val c₁).all
        (fun x => !(visited (pedList P) j.val c₂).contains x || x == a.val) = true) ↔
      P.visited i c₁ ∩ P.visited j c₂ ⊆ {a} := by
  sorry

theorem pathSum_eq_kinship {n : Nat} (P : Pedigree n) (i j : Fin n) :
    pathSum (pedList P) n i.val j.val = kinship (pedList P) i.val j.val := by
  sorry

end Rhone.Computation.WrightPath

end WrightPath
