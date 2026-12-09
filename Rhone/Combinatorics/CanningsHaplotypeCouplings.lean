/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init

/-! # Coupled parental maps of three-copy Cannings populations -/

@[expose] public section

namespace Rhone.Combinatorics.CanningsHaplotypeCouplings

/-- A labelled brood records a parent for each of three children. -/
structure Brood where
  first : Fin 3
  second : Fin 3
  third : Fin 3
deriving DecidableEq

/-- Read the parental label of a given physical child. -/
def Brood.parent (brood : Brood) (child : Fin 3) : Fin 3 :=
  match child with
  | 0 => brood.first
  | 1 => brood.second
  | 2 => brood.third

def labels : List (Fin 3) := [0, 1, 2]

def broods : List Brood :=
  labels.flatMap fun a => labels.flatMap fun b => labels.map fun c => ⟨a, b, c⟩

/-- There are three constant maps, eighteen maps using two labels, and six bijections.
Their respective total probabilities are 117/1024, 873/1024, and 34/1024. -/
def broodWeight (a : Brood) : Nat :=
  if a.first == a.second && a.first == a.third then 234
  else if a.first == a.second || a.first == a.third || a.second == a.third then 291
  else 34

inductive Coupling where
  | childSwap
  | parentRotation
deriving DecidableEq

/-- Push a map forward by simultaneously cycling all parental labels. -/
def rotate (k : Fin 3) (a : Brood) : Brood :=
  ⟨a.first+k, a.second+k, a.third+k⟩

/-- Conditional on the first-locus brood, the second-locus ticket mass is 384.
Child-swap tickets exchange a uniform child pair. Parent-rotation tickets apply a
nonidentity cycle with probability 77/192, equally divided between both directions. -/
def secondBroods (model : Coupling) (a : Brood) : List (Brood × Nat) :=
  match model with
  | .childSwap =>
    [(⟨a.second,a.first,a.third⟩,128), (⟨a.third,a.second,a.first⟩,128),
     (⟨a.first,a.third,a.second⟩,128)]
  | .parentRotation => [(a,230), (rotate 1 a,77), (rotate 2 a,77)]

/-- Ticket count of an event on the two full parental maps in one brood. -/
def tickets (model : Coupling) (event : Brood → Brood → Bool) : Nat :=
  (broods.map fun a => broodWeight a *
    ((secondBroods model a).map fun (b,w) => if event a b then w else 0).sum).sum

/-- Ticket denominator for a full parental event. -/
def total : Nat := 6144 * 384

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem normalized (model : Coupling) : tickets model (fun _ _ => true) = total := by
  cases model <;> decide

/-- The entire second-locus parent map has the very same distribution
as the first-locus map under either coupling. -/
theorem second_marginal :
    ∀ model ∈ [Coupling.childSwap, .parentRotation], ∀ a ∈ broods,
      tickets model (fun _ b => b == a) = broodWeight a * 384 := by
  decide

/-- For *every* child the two models give the same joint distribution of its two
labelled parents, including the distribution over each ordered unequal pair. -/
theorem same_child_law :
    ∀ i x y : Fin 3, ∀ model ∈ [Coupling.childSwap, .parentRotation],
      tickets model (fun a b => a.parent i == x && b.parent i == y) =
        (if x == y then total * 115 / 576 else total * 77 / 1152) := by
  decide

/-- Two distinct sampled children can share *both* locus parents with different
probabilities even though the full single-locus and focal-child laws agree. -/
def bothParentsAgree (i j : Fin 3) (a b : Brood) : Bool :=
  a.parent i == a.parent j && b.parent i == b.parent j

theorem coupled_pair_agreement :
    ∀ i j : Fin 3, i ≠ j →
      tickets .childSwap (bothParentsAgree i j) * 512 = total * 107 ∧
      tickets .parentRotation (bothParentsAgree i j) * 128 = total * 51 := by
  decide

end Rhone.Combinatorics.CanningsHaplotypeCouplings
