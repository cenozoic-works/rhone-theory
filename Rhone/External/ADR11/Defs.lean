/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Defs.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.roots <- ADR11.roots,
    Rhone.ADR11.kingmanGenerator <- ADR11.kingmanGenerator,
    Rhone.ADR11.kingmanTransition <- ADR11.kingmanTransition,
    Rhone.ADR11.kingmanAbsorption <- ADR11.kingmanAbsorption,
    Rhone.ADR11.childClusters <- ADR11.childClusters,
    Rhone.ADR11.sampledForest <- ADR11.sampledForest,
    Rhone.ADR11.populationKernel <- ADR11.populationKernel,
    Rhone.ADR11.forestDist <- ADR11.forestDist, Rhone.ADR11.SpeciesTree <- ADR11.SpeciesTree,
    Rhone.ADR11.unroot <- ADR11.unroot,
    Rhone.ADR11.SpeciesTree.IsBinary <- ADR11.SpeciesTree.IsBinary,
    Rhone.ADR11.SpeciesTree.rootedDist <- ADR11.SpeciesTree.rootedDist,
    Rhone.ADR11.SpeciesTree.unrootedDist <- ADR11.SpeciesTree.unrootedDist,
    Rhone.ADR11.SpeciesTree.unrootedLength <- ADR11.SpeciesTree.unrootedLength,
    Rhone.ADR11.SpeciesTree.SameUnrootedMetricTree <- ADR11.SpeciesTree.SameUnrootedMetricTree,
    Rhone.ADR11.SpeciesTree.SameRootedMetricTree <- ADR11.SpeciesTree.SameRootedMetricTree
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled; finite combinatorial part merged back
    into this file
-/
module

public import Mathlib

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:49 ADR11.roots”. -/
def roots (F : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun A => ∀ B ∈ F, A ⊆ B → B = A

end Kingman

section MultispeciesCoalescent

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:78 ADR11.childClusters”. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:83 ADR11.sampledForest”. -/
def sampledForest (s : L → X) (A : Finset X) : Finset (Finset L) :=
  (univ.filter fun l => s l ∈ A).image fun l => {l}

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:109 ADR11.SpeciesTree”. -/
structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:123 ADR11.unroot”. -/
def unroot (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

namespace SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:130 ADR11.SpeciesTree.IsBinary”. -/
def IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ #A → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:146 ADR11.SpeciesTree.unrootedLength”. -/
noncomputable def unrootedLength (σ : SpeciesTree X) (A : Finset X) : ℝ :=
  ∑ C ∈ σ.clusters with C ≠ univ ∧ (C = A ∨ C = Aᶜ), σ.length C

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:151 ADR11.SpeciesTree.SameUnrootedMetricTree”. -/
def SameUnrootedMetricTree (σ σ' : SpeciesTree X) : Prop :=
  unroot σ.clusters = unroot σ'.clusters ∧
    ∀ A ∈ unroot σ.clusters, 2 ≤ #A → 2 ≤ #Aᶜ → σ.unrootedLength A = σ'.unrootedLength A

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:157 ADR11.SpeciesTree.SameRootedMetricTree”. -/
def SameRootedMetricTree (σ σ' : SpeciesTree X) : Prop :=
  σ.clusters = σ'.clusters ∧ ∀ A ∈ σ.clusters, 2 ≤ #A → A ≠ univ → σ.length A = σ'.length A

end SpeciesTree

end MultispeciesCoalescent

end Rhone.ADR11

namespace Rhone.ADR11

open Finset

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:55 ADR11.kingmanGenerator”. -/
noncomputable def kingmanGenerator : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G =>
    if G = F then -((#(roots F)).choose 2 : ℝ)
    else if ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ G = insert (A ∪ B) F then 1 else 0

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:62 ADR11.kingmanTransition”. -/
noncomputable def kingmanTransition (t : ℝ) : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  NormedSpace.exp (t • kingmanGenerator)

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:67 ADR11.kingmanAbsorption”. -/
noncomputable def kingmanAbsorption : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G => Filter.limUnder Filter.atTop fun t : ℝ => kingmanTransition t F G

end Kingman

section MultispeciesCoalescent

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:88 ADR11.populationKernel”. -/
noncomputable def populationKernel (len : Finset X → ℝ) (A : Finset X) :
    Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  if A = univ then kingmanAbsorption else kingmanTransition (len A)

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:97 ADR11.forestDist”. -/
noncomputable def forestDist (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (A : Finset X) (G : Finset (Finset L)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset L),
    (∏ B : childClusters H A, forestDist H len s B (f B)) *
      populationKernel len A (univ.sup f ∪ sampledForest s A) G
termination_by #A
decreasing_by exact card_lt_card (mem_filter.1 B.2).2.1

namespace SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:135 ADR11.SpeciesTree.rootedDist”. -/
noncomputable def rootedDist (σ : SpeciesTree X) (s : L → X) (G : Finset (Finset L)) : ℝ :=
  forestDist σ.clusters σ.length s univ G

/-- Source: vu_le2026_adr11, “ADR11/Defs.lean:141 ADR11.SpeciesTree.unrootedDist”. -/
noncomputable def unrootedDist (σ : SpeciesTree X) (s : L → X) (T : Finset (Finset L)) : ℝ :=
  ∑ G, if unroot G = T then σ.rootedDist s G else 0

end SpeciesTree

end MultispeciesCoalescent

end Rhone.ADR11
