/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Basic.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.restrictClusters <- ADR11.restrictClusters,
    Rhone.ADR11.restrictSplits <- ADR11.restrictSplits,
    Rhone.ADR11.SpeciesTree.restrict_univ_mem <- ADR11.SpeciesTree.restrict_univ_mem,
    Rhone.ADR11.SpeciesTree.restrict_singleton_mem <- ADR11.SpeciesTree.restrict_singleton_mem,
    Rhone.ADR11.SpeciesTree.restrict_nonempty_of_mem <- ADR11.SpeciesTree.restrict_nonempty_of_mem,
    Rhone.ADR11.SpeciesTree.restrict_laminar <- ADR11.SpeciesTree.restrict_laminar,
    Rhone.ADR11.SpeciesTree.restrictLength <- ADR11.SpeciesTree.restrictLength,
    Rhone.ADR11.SpeciesTree.restrictLength_pos <- ADR11.SpeciesTree.restrictLength_pos,
    Rhone.ADR11.SpeciesTree.restrict <- ADR11.SpeciesTree.restrict,
    Rhone.ADR11.SpeciesTree.rootedTripleProb <- ADR11.SpeciesTree.rootedTripleProb,
    Rhone.ADR11.singletonForest <- ADR11.singletonForest,
    Rhone.ADR11.coalescenceProb <- ADR11.coalescenceProb
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled; finite combinatorial part merged back
    into this file
-/
module

public import Rhone.External.ADR11.Defs

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:31 ADR11.restrictClusters”. -/
def restrictClusters (S : Finset X) (H : Finset (Finset X)) : Finset (Finset S) :=
  (H.filter fun A => (A ∩ S).Nonempty).image fun A => A.subtype (· ∈ S)

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:36 ADR11.restrictSplits”. -/
def restrictSplits (S : Finset X) (T : Finset (Finset X)) : Finset (Finset S) :=
  (T.filter fun A => (A ∩ S).Nonempty ∧ (Aᶜ ∩ S).Nonempty).image fun A => A.subtype (· ∈ S)

namespace SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:41 ADR11.SpeciesTree.restrict_univ_mem”. -/
theorem restrict_univ_mem (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    (univ : Finset S) ∈ restrictClusters S σ.clusters := by
  unfold restrictClusters
  rw [mem_image]
  refine ⟨univ, mem_filter.2 ⟨σ.univ_mem, by simpa using hS⟩, ?_⟩
  simp

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:48 ADR11.SpeciesTree.restrict_singleton_mem”. -/
theorem restrict_singleton_mem (σ : SpeciesTree X) (S : Finset X) (x : S) :
    {x} ∈ restrictClusters S σ.clusters := by
  unfold restrictClusters
  rw [mem_image]
  refine ⟨{x.1}, mem_filter.2 ⟨σ.singleton_mem x.1, ⟨x.1, by simp [x.2]⟩⟩, ?_⟩
  ext ⟨y, hy⟩
  rw [mem_subtype, mem_singleton, mem_singleton, Subtype.ext_iff]

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:56 ADR11.SpeciesTree.restrict_nonempty_of_mem”. -/
theorem restrict_nonempty_of_mem (σ : SpeciesTree X) (S : Finset X) :
    ∀ C ∈ restrictClusters S σ.clusters, C.Nonempty := by
  intro C hC
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
  obtain ⟨y, hy⟩ := (mem_filter.1 hA).2
  rw [mem_inter] at hy
  exact ⟨⟨y, hy.2⟩, by simp [hy.1]⟩

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:64 ADR11.SpeciesTree.restrict_laminar”. -/
theorem restrict_laminar (σ : SpeciesTree X) (S : Finset X) :
    ∀ C ∈ restrictClusters S σ.clusters, ∀ D ∈ restrictClusters S σ.clusters,
      C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  intro C hC D hD
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hD
  rcases σ.laminar A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 with h | h | h
  · exact Or.inl (subtype_mono h)
  · exact Or.inr (Or.inl (subtype_mono h))
  · refine Or.inr (Or.inr ?_)
    rw [Finset.disjoint_left] at h ⊢
    intro a ha hb
    exact h (mem_subtype.1 ha) (mem_subtype.1 hb)

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:80 ADR11.SpeciesTree.restrictLength”. -/
noncomputable def restrictLength (σ : SpeciesTree X) (S : Finset X) (C : Finset S) : ℝ :=
  ∑ A ∈ σ.clusters with A ≠ univ ∧ A.subtype (· ∈ S) = C, σ.length A

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:83 ADR11.SpeciesTree.restrictLength_pos”. -/
theorem restrictLength_pos (σ : SpeciesTree X) (S : Finset X) :
    ∀ C ∈ restrictClusters S σ.clusters, C ≠ univ → 0 < σ.restrictLength S C := by
  intro C hC hCu
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
  have hA' := (mem_filter.1 hA).1
  have hAu : A ≠ univ := by
    rintro rfl
    exact hCu (subtype_univ _)
  unfold restrictLength
  apply Finset.sum_pos
  · intro B hB
    rw [mem_filter] at hB
    exact σ.length_pos B hB.1 hB.2.1
  · exact ⟨A, mem_filter.2 ⟨hA', hAu, rfl⟩⟩

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:99 ADR11.SpeciesTree.restrict”. -/
noncomputable def restrict (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    SpeciesTree S where
  clusters := restrictClusters S σ.clusters
  univ_mem := σ.restrict_univ_mem S hS
  singleton_mem := σ.restrict_singleton_mem S
  nonempty_of_mem := σ.restrict_nonempty_of_mem S
  laminar := σ.restrict_laminar S
  length := σ.restrictLength S
  length_pos := σ.restrictLength_pos S

end SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:117 ADR11.singletonForest”. -/
def singletonForest (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.image fun l => {l}

end Rhone.ADR11

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:111 ADR11.SpeciesTree.rootedTripleProb”. -/
noncomputable def rootedTripleProb (σ : SpeciesTree X) (a b c : X) : ℝ :=
  ∑ G, if ∃ C ∈ G, a ∈ C ∧ b ∈ C ∧ c ∉ C then σ.rootedDist id G else 0

end SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Basic.lean:123 ADR11.coalescenceProb”. -/
noncomputable def coalescenceProb (i j : ℕ) (t : ℝ) : ℝ :=
  ∑ G : Finset (Finset (Fin i)), if #(roots G) = j then kingmanTransition t (singletonForest i) G
    else 0

end Rhone.ADR11
