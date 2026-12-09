/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/Lemma5.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_identifiability_lemma5_lemma5_exists_iff <-
    ADR11.lemma5_exists_iff, Rhone.ADR11.port_identifiability_lemma5_lemma5_trace <-
    ADR11.lemma5_trace, Rhone.ADR11.port_identifiability_lemma5_lemma5_restrictForest_subtype <-
    ADR11.lemma5_restrictForest_subtype,
    Rhone.ADR11.port_identifiability_lemma5_lemma5_restrictUnrooted_subtype <-
    ADR11.lemma5_restrictUnrooted_subtype, Rhone.ADR11.lemma5 <- ADR11.lemma5,
    Rhone.ADR11.lemma5_rooted <- ADR11.lemma5_rooted, Rhone.ADR11.unrootedDist_restrict_eq <-
    ADR11.unrootedDist_restrict_eq
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private theorem helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.Basic
public import Rhone.External.ADR11.MSC.Marginal

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:32 ADR11.lemma5_exists_iff”. -/
theorem port_identifiability_lemma5_lemma5_exists_iff (S A : Finset X) :
    (∃ l : S, (Function.Embedding.subtype (· ∈ S)) l ∈ A) ↔ (A ∩ S).Nonempty := by
  simp only [Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, mem_inter.2 ⟨hl, l.2⟩⟩
  · rintro ⟨x, hx⟩
    rw [mem_inter] at hx
    exact ⟨⟨x, hx.2⟩, hx.1⟩

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:43 ADR11.lemma5_trace”. -/
theorem port_identifiability_lemma5_lemma5_trace (S A : Finset X) :
    (univ.filter fun l : S => (Function.Embedding.subtype (· ∈ S)) l ∈ A) =
      A.subtype (· ∈ S) := by
  ext l
  rw [mem_filter, mem_subtype, Function.Embedding.coe_subtype]
  exact and_iff_right (mem_univ l)

omit [Fintype X] in
/--
Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:52 ADR11.lemma5_restrictForest_subtype”.
-/
theorem port_identifiability_lemma5_lemma5_restrictForest_subtype (S : Finset X) (G : Finset
    (Finset X)) :
    restrictForest (Function.Embedding.subtype (· ∈ S)) G = restrictClusters S G := by
  unfold restrictForest restrictClusters
  rw [filter_congr fun A _ => port_identifiability_lemma5_lemma5_exists_iff S A]
  exact image_congr fun A _ => port_identifiability_lemma5_lemma5_trace S A

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:59
ADR11.lemma5_restrictUnrooted_subtype”. -/
theorem port_identifiability_lemma5_lemma5_restrictUnrooted_subtype (S : Finset X) (T : Finset
    (Finset X)) :
    restrictUnrooted (Function.Embedding.subtype (· ∈ S)) T = restrictSplits S T := by
  unfold restrictUnrooted restrictSplits
  have h : ∀ A : Finset X, (∃ l : S, (Function.Embedding.subtype (· ∈ S)) l ∉ A) ↔
      (Aᶜ ∩ S).Nonempty := by
    intro A
    rw [← port_identifiability_lemma5_lemma5_exists_iff S Aᶜ]
    simp only [mem_compl]
  rw [filter_congr fun A _ => and_congr (port_identifiability_lemma5_lemma5_exists_iff S A) (h A)]
  exact image_congr fun A _ => port_identifiability_lemma5_lemma5_trace S A

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:72 ADR11.lemma5”. -/
theorem lemma5 (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) (T' : Finset (Finset S)) :
    (σ.restrict S hS).unrootedDist id T' =
      ∑ T, if restrictSplits S T = T' then σ.unrootedDist id T else 0 := by
  have h1 : (σ.restrict S hS).unrootedDist id T' =
      σ.unrootedDist (id ∘ Function.Embedding.subtype (· ∈ S)) T' := by
    unfold SpeciesTree.unrootedDist
    simp_rw [σ.rootedDist_restrict S hS id]
    rfl
  rw [h1, σ.unrootedDist_comp_embedding id (Function.Embedding.subtype (· ∈ S)) T']
  simp_rw [port_identifiability_lemma5_lemma5_restrictUnrooted_subtype]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:84 ADR11.lemma5_rooted”. -/
theorem lemma5_rooted (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty)
    (G' : Finset (Finset S)) :
    (σ.restrict S hS).rootedDist id G' =
      ∑ G, if restrictClusters S G = G' then σ.rootedDist id G else 0 := by
  rw [σ.rootedDist_restrict S hS id G']
  have h := σ.rootedDist_comp_embedding id (Function.Embedding.subtype (· ∈ S)) G'
  simp_rw [port_identifiability_lemma5_lemma5_restrictForest_subtype] at h
  exact h

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Lemma5.lean:95 ADR11.unrootedDist_restrict_eq”.
-/
theorem unrootedDist_restrict_eq {σ σ' : SpeciesTree X}
    (h : σ.unrootedDist id = σ'.unrootedDist id) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).unrootedDist id = (σ'.restrict S hS).unrootedDist id := by
  funext T'
  rw [lemma5, lemma5, h]

end Rhone.ADR11
