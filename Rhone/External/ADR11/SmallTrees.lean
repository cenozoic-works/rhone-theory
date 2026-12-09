/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/SmallTrees.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.treeOfClusters <- ADR11.treeOfClusters, Rhone.ADR11.hierarchyOf <-
    ADR11.hierarchyOf, Rhone.ADR11.clusters3 <- ADR11.clusters3, Rhone.ADR11.rootedTree3 <-
    ADR11.rootedTree3, Rhone.ADR11.balanced4 <- ADR11.balanced4, Rhone.ADR11.caterpillar4 <-
    ADR11.caterpillar4, Rhone.ADR11.balanced5 <- ADR11.balanced5, Rhone.ADR11.caterpillar5 <-
    ADR11.caterpillar5, Rhone.ADR11.pseudocaterpillar5 <- ADR11.pseudocaterpillar5,
    Rhone.ADR11.polytomy5 <- ADR11.polytomy5, Rhone.ADR11.T5 <- ADR11.T5, Rhone.ADR11.u <-
    ADR11.u, Rhone.ADR11.uVec <- ADR11.uVec, Rhone.ADR11.SpeciesTree.ofLengths <-
    ADR11.SpeciesTree.ofLengths
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Basic

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:32 ADR11.treeOfClusters”. -/
def treeOfClusters (C : Finset (Finset X)) : Finset (Finset X) :=
  unroot (insert univ (C ∪ univ.image fun x => {x}))

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:37 ADR11.hierarchyOf”. -/
def hierarchyOf (C : Finset (Finset X)) : Finset (Finset X) :=
  insert univ (C ∪ univ.image fun x => {x})

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:43 ADR11.clusters3”. -/
def clusters3 : Finset (Finset (Fin 3)) := hierarchyOf {{0, 1}}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:46 ADR11.rootedTree3”. -/
def rootedTree3 (A : Finset (Fin 3)) : Finset (Finset (Fin 3)) := hierarchyOf {A}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:51 ADR11.balanced4”. -/
def balanced4 : Finset (Finset (Fin 4)) := hierarchyOf {{0, 1}, {2, 3}}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:54 ADR11.caterpillar4”. -/
def caterpillar4 : Finset (Finset (Fin 4)) := hierarchyOf {{0, 1}, {0, 1, 2}}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:59 ADR11.balanced5”. -/
def balanced5 : Finset (Finset (Fin 5)) := hierarchyOf {{0, 1}, {0, 1, 2}, {3, 4}}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:62 ADR11.caterpillar5”. -/
def caterpillar5 : Finset (Finset (Fin 5)) := hierarchyOf {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:65 ADR11.pseudocaterpillar5”. -/
def pseudocaterpillar5 : Finset (Finset (Fin 5)) := hierarchyOf {{0, 1}, {3, 4}, {0, 1, 3, 4}}

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:71 ADR11.polytomy5”. -/
def polytomy5 : ℕ → Finset (Finset (Fin 5))
  | 1 => hierarchyOf ∅
  | 2 => hierarchyOf {{3, 4}}
  | 3 => hierarchyOf {{0, 1, 2, 3}}
  | 4 => hierarchyOf {{0, 1, 2}}
  | 5 => hierarchyOf {{0, 1}, {3, 4}}
  | 6 => hierarchyOf {{0, 1}, {0, 1, 2}}
  | 7 => hierarchyOf {{0, 1}, {0, 1, 3, 4}}
  | 8 => hierarchyOf {{0, 1, 2}, {3, 4}}
  | 9 => hierarchyOf {{0, 1, 2}, {0, 1, 2, 3}}
  | _ => ∅

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:85 ADR11.T5”. -/
def T5 : ℕ → Finset (Finset (Fin 5))
  | 1 => treeOfClusters {{0, 1}, {0, 1, 2}}
  | 2 => treeOfClusters {{0, 1}, {0, 1, 3}}
  | 3 => treeOfClusters {{0, 1}, {0, 1, 4}}
  | 4 => treeOfClusters {{0, 2}, {0, 1, 2}}
  | 5 => treeOfClusters {{0, 2}, {0, 2, 3}}
  | 6 => treeOfClusters {{0, 2}, {0, 2, 4}}
  | 7 => treeOfClusters {{0, 3}, {0, 1, 3}}
  | 8 => treeOfClusters {{0, 3}, {0, 2, 3}}
  | 9 => treeOfClusters {{0, 3}, {0, 3, 4}}
  | 10 => treeOfClusters {{0, 4}, {0, 1, 4}}
  | 11 => treeOfClusters {{0, 4}, {0, 2, 4}}
  | 12 => treeOfClusters {{0, 4}, {0, 3, 4}}
  | 13 => treeOfClusters {{1, 2}, {0, 1, 2}}
  | 14 => treeOfClusters {{1, 3}, {0, 1, 3}}
  | 15 => treeOfClusters {{1, 4}, {0, 1, 4}}
  | _ => ∅

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:105 ADR11.u”. -/
noncomputable def u (σ : SpeciesTree (Fin 5)) (i : ℕ) : ℝ :=
  σ.unrootedDist id (T5 i)

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:109 ADR11.uVec”. -/
noncomputable def uVec (σ : SpeciesTree (Fin 5)) : Fin 15 → ℝ :=
  fun i => u σ (i.val + 1)

/-- Source: vu_le2026_adr11, “ADR11/SmallTrees.lean:116 ADR11.SpeciesTree.ofLengths”. -/
noncomputable def SpeciesTree.ofLengths (H : Finset (Finset X)) (len : Finset X → ℝ)
    (h₁ : univ ∈ H) (h₂ : ∀ x : X, {x} ∈ H) (h₃ : ∀ A ∈ H, A.Nonempty)
    (h₄ : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (h₅ : ∀ A ∈ H, A ≠ univ → 2 ≤ #A → 0 < len A) : SpeciesTree X where
  clusters := H
  univ_mem := h₁
  singleton_mem := h₂
  nonempty_of_mem := h₃
  laminar := h₄
  length A := if #A ≤ 1 then 1 else len A
  length_pos A hA hne := by
    split_ifs with h
    · exact one_pos
    · exact h₅ A hA hne (by omega)

end Rhone.ADR11
