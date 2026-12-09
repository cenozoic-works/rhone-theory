/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Trees/Hierarchy.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations:
    Rhone.ADR11.IsHierarchy.subset_or_subset_of_mem <- ADR11.IsHierarchy.subset_or_subset_of_mem,
    Rhone.ADR11.IsHierarchy.subset_or_subset_of_not_disjoint <- ADR11.IsHierarchy.subset_or_subset_of_not_disjoint,
    Rhone.ADR11.IsHierarchy.port_trees_hierarchy_hier_sup_mem <- ADR11.IsHierarchy.hier_sup_mem,
    Rhone.ADR11.IsHierarchy.port_trees_hierarchy_hier_inf_mem <- ADR11.IsHierarchy.hier_inf_mem,
    Rhone.ADR11.lca <- ADR11.lca, Rhone.ADR11.subset_lca <- ADR11.subset_lca,
    Rhone.ADR11.lca_subset <- ADR11.lca_subset, Rhone.ADR11.lca_subset_iff <- ADR11.lca_subset_iff,
    Rhone.ADR11.lca_mono <- ADR11.lca_mono, Rhone.ADR11.lca_of_mem <- ADR11.lca_of_mem,
    Rhone.ADR11.IsHierarchy.lca_mem <- ADR11.IsHierarchy.lca_mem,
    Rhone.ADR11.IsHierarchy.lca_eq_iff <- ADR11.IsHierarchy.lca_eq_iff,
    Rhone.ADR11.IsHierarchy.subset_of_mem_childClusters <- ADR11.IsHierarchy.subset_of_mem_childClusters,
    Rhone.ADR11.IsHierarchy.exists_mem_childClusters_of_ne <- ADR11.IsHierarchy.exists_mem_childClusters_of_ne,
    Rhone.ADR11.IsHierarchy.existsUnique_mem_childClusters <- ADR11.IsHierarchy.existsUnique_mem_childClusters,
    Rhone.ADR11.IsHierarchy.exists_mem_childClusters_superset <- ADR11.IsHierarchy.exists_mem_childClusters_superset,
    Rhone.ADR11.IsHierarchy.lca_pair_eq_of_mem_childClusters <- ADR11.IsHierarchy.lca_pair_eq_of_mem_childClusters,
    Rhone.ADR11.parentCluster <- ADR11.parentCluster,
    Rhone.ADR11.parentCluster_subset <- ADR11.parentCluster_subset,
    Rhone.ADR11.IsHierarchy.port_trees_hierarchy_hier_parentCluster_aux <- ADR11.IsHierarchy.hier_parentCluster_aux,
    Rhone.ADR11.IsHierarchy.parentCluster_mem <- ADR11.IsHierarchy.parentCluster_mem,
    Rhone.ADR11.IsHierarchy.ssubset_parentCluster <- ADR11.IsHierarchy.ssubset_parentCluster,
    Rhone.ADR11.IsHierarchy.mem_childClusters_parentCluster <- ADR11.IsHierarchy.mem_childClusters_parentCluster,
    Rhone.ADR11.IsHierarchy.parentCluster_eq_of_mem_childClusters <- ADR11.IsHierarchy.parentCluster_eq_of_mem_childClusters,
    Rhone.ADR11.IsHierarchy.existsUnique_parent <- ADR11.IsHierarchy.existsUnique_parent,
    Rhone.ADR11.SpeciesTree.restrict_clusters <- ADR11.SpeciesTree.restrict_clusters,
    Rhone.ADR11.SpeciesTree.restrict_length <- ADR11.SpeciesTree.restrict_length,
    Rhone.ADR11.mem_restrictClusters <- ADR11.mem_restrictClusters,
    Rhone.ADR11.mem_restrictSplits <- ADR11.mem_restrictSplits,
    Rhone.ADR11.subtype_nonempty_iff <- ADR11.subtype_nonempty_iff,
    Rhone.ADR11.subtype_compl <- ADR11.subtype_compl,
    Rhone.ADR11.subtype_ne_univ_iff <- ADR11.subtype_ne_univ_iff,
    Rhone.ADR11.map_subtype_eq_inter <- ADR11.map_subtype_eq_inter,
    Rhone.ADR11.subtype_mem_restrictClusters <- ADR11.subtype_mem_restrictClusters,
    Rhone.ADR11.subtype_lca_eq <- ADR11.subtype_lca_eq,
    Rhone.ADR11.IsHierarchy.mem_restrictClusters_iff <- ADR11.IsHierarchy.mem_restrictClusters_iff,
    Rhone.ADR11.SpeciesTree.restrictLength_subtype_eq <- ADR11.SpeciesTree.restrictLength_subtype_eq,
    Rhone.ADR11.mem_unroot <- ADR11.mem_unroot,
    Rhone.ADR11.compl_mem_unroot <- ADR11.compl_mem_unroot,
    Rhone.ADR11.port_trees_hierarchy_hier_compat_symm <- ADR11.hier_compat_symm,
    Rhone.ADR11.port_trees_hierarchy_hier_compat_compl <- ADR11.hier_compat_compl,
    Rhone.ADR11.IsHierarchy.compatible_of_mem_unroot <- ADR11.IsHierarchy.compatible_of_mem_unroot,
    Rhone.ADR11.IsHierarchy.mem_of_triples <- ADR11.IsHierarchy.mem_of_triples,
    Rhone.ADR11.SpeciesTree.mem_clusters_of_triples <- ADR11.SpeciesTree.mem_clusters_of_triples,
    Rhone.ADR11.SpeciesTree.restrict_isBinary <- ADR11.SpeciesTree.restrict_isBinary,
    Rhone.ADR11.SpeciesTree.SameRootedMetricTree.refl <- ADR11.SpeciesTree.SameRootedMetricTree.refl,
    Rhone.ADR11.SpeciesTree.SameRootedMetricTree.symm <- ADR11.SpeciesTree.SameRootedMetricTree.symm,
    Rhone.ADR11.SpeciesTree.SameRootedMetricTree.trans <- ADR11.SpeciesTree.SameRootedMetricTree.trans,
    Rhone.ADR11.SpeciesTree.SameUnrootedMetricTree.refl <- ADR11.SpeciesTree.SameUnrootedMetricTree.refl,
    Rhone.ADR11.SpeciesTree.SameUnrootedMetricTree.symm <- ADR11.SpeciesTree.SameUnrootedMetricTree.symm,
    Rhone.ADR11.SpeciesTree.SameUnrootedMetricTree.trans <- ADR11.SpeciesTree.SameUnrootedMetricTree.trans,
    Rhone.ADR11.SpeciesTree.port_trees_hierarchy_hier_mem_unroot_of_card_le_three <- ADR11.SpeciesTree.hier_mem_unroot_of_card_le_three,
    Rhone.ADR11.SpeciesTree.sameUnrootedMetricTree_of_card_le_three <- ADR11.SpeciesTree.sameUnrootedMetricTree_of_card_le_three,
    Rhone.ADR11.SpeciesTree.restrict_unroot <- ADR11.SpeciesTree.restrict_unroot,
    Rhone.ADR11.SpeciesTree.restrict_unrootedLength <- ADR11.SpeciesTree.restrict_unrootedLength,
    Rhone.ADR11.SpeciesTree.unrootedLength_compl <- ADR11.SpeciesTree.unrootedLength_compl,
    Rhone.ADR11.SpeciesTree.restrict_unrootedLength_eq_of_unique <- ADR11.SpeciesTree.restrict_unrootedLength_eq_of_unique
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled; private theorem helpers exposed with
    source-module prefixes; finite combinatorial part merged back into this file
-/
module

public import Rhone.External.ADR11.MSC.Basic

/-! # ADR11 finite tree and path combinatorics -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace IsHierarchy

variable {H : Finset (Finset X)}

omit [DecidableEq X] in
/--
Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:64 ADR11.IsHierarchy.subset_or_subset_of_mem”.
-/
theorem subset_or_subset_of_mem (hH : IsHierarchy H) {A B : Finset X} (hA : A ∈ H) (hB : B ∈ H)
    {x : X} (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B ∨ B ⊆ A := by
  rcases hH.2.2.2 A hA B hB with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hxB (disjoint_left.1 h hxA)

omit [DecidableEq X] in
/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:73
ADR11.IsHierarchy.subset_or_subset_of_not_disjoint”. -/
theorem subset_or_subset_of_not_disjoint (hH : IsHierarchy H) {A B : Finset X} (hA : A ∈ H)
    (hB : B ∈ H) (hAB : ¬ Disjoint A B) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.1 hAB
  exact hH.subset_or_subset_of_mem hA hB hxA hxB

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:80 ADR11.IsHierarchy.hier_sup_mem”. -/
theorem port_trees_hierarchy_hier_sup_mem (hH : IsHierarchy H) (x : X) (p : Finset X → Prop) :
    ∀ C ∈ {C | C ∈ H ∧ x ∈ C ∧ p C}, ∀ D ∈ {C | C ∈ H ∧ x ∈ C ∧ p C},
      C ⊔ D ∈ {C | C ∈ H ∧ x ∈ C ∧ p C} := by
  rintro C hC D hD
  rcases hH.subset_or_subset_of_mem hC.1 hD.1 hC.2.1 hD.2.1 with h | h
  · rwa [sup_eq_right.2 h]
  · rwa [sup_eq_left.2 h]

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:90 ADR11.IsHierarchy.hier_inf_mem”. -/
theorem port_trees_hierarchy_hier_inf_mem (hH : IsHierarchy H) (x : X) (p : Finset X → Prop) :
    ∀ C ∈ {C | C ∈ H ∧ x ∈ C ∧ p C}, ∀ D ∈ {C | C ∈ H ∧ x ∈ C ∧ p C},
      C ⊓ D ∈ {C | C ∈ H ∧ x ∈ C ∧ p C} := by
  rintro C hC D hD
  rcases hH.subset_or_subset_of_mem hC.1 hD.1 hC.2.1 hD.2.1 with h | h
  · rwa [inf_eq_left.2 h]
  · rwa [inf_eq_right.2 h]

end IsHierarchy

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:105 ADR11.lca”. -/
def lca (H : Finset (Finset X)) (T : Finset X) : Finset X :=
  (H.filter (T ⊆ ·)).inf id

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:109 ADR11.subset_lca”. -/
theorem subset_lca (H : Finset (Finset X)) (T : Finset X) : T ⊆ lca H T :=
  Finset.le_inf fun _ hC => (mem_filter.1 hC).2

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:113 ADR11.lca_subset”. -/
theorem lca_subset {H : Finset (Finset X)} {T C : Finset X} (hC : C ∈ H) (hTC : T ⊆ C) :
    lca H T ⊆ C :=
  Finset.inf_le (f := id) (mem_filter.2 ⟨hC, hTC⟩)

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:118 ADR11.lca_subset_iff”. -/
theorem lca_subset_iff {H : Finset (Finset X)} {T C : Finset X} (hC : C ∈ H) :
    lca H T ⊆ C ↔ T ⊆ C :=
  ⟨fun h => (subset_lca H T).trans h, lca_subset hC⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:123 ADR11.lca_mono”. -/
theorem lca_mono (H : Finset (Finset X)) {T T' : Finset X} (h : T ⊆ T') : lca H T ⊆ lca H T' :=
  Finset.le_inf fun _ hC => lca_subset (mem_filter.1 hC).1 (h.trans (mem_filter.1 hC).2)

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:127 ADR11.lca_of_mem”. -/
theorem lca_of_mem {H : Finset (Finset X)} {A : Finset X} (hA : A ∈ H) : lca H A = A :=
  Subset.antisymm (lca_subset hA Subset.rfl) (subset_lca H A)

namespace IsHierarchy

variable {H : Finset (Finset X)}

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:135 ADR11.IsHierarchy.lca_mem”. -/
theorem lca_mem (hH : IsHierarchy H) {T : Finset X} (hT : T.Nonempty) : lca H T ∈ H := by
  obtain ⟨t, ht⟩ := hT
  have := Finset.inf_mem {C | C ∈ H ∧ t ∈ C ∧ T ⊆ C} ⟨hH.1, mem_univ t, subset_univ T⟩
    (port_trees_hierarchy_hier_inf_mem hH t (T ⊆ ·)) (H.filter (T ⊆ ·)) id
    (fun C hC => ⟨(mem_filter.1 hC).1, (mem_filter.1 hC).2 ht, (mem_filter.1 hC).2⟩)
  exact this.1

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:143 ADR11.IsHierarchy.lca_eq_iff”. -/
theorem lca_eq_iff (hH : IsHierarchy H) {T C : Finset X} (hT : T.Nonempty) :
    lca H T = C ↔ C ∈ H ∧ T ⊆ C ∧ ∀ D ∈ H, T ⊆ D → C ⊆ D := by
  constructor
  · rintro rfl
    exact ⟨hH.lca_mem hT, subset_lca H T, fun D hD hTD => lca_subset hD hTD⟩
  · rintro ⟨hC, hTC, hmin⟩
    exact Subset.antisymm (lca_subset hC hTC) (hmin _ (hH.lca_mem hT) (subset_lca H T))

end IsHierarchy

namespace IsHierarchy

variable {H : Finset (Finset X)}

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:160
ADR11.IsHierarchy.subset_of_mem_childClusters”. -/
theorem subset_of_mem_childClusters (hH : IsHierarchy H) {A B C : Finset X}
    (hB : B ∈ childClusters H A) (hC : C ∈ H) (hCA : C ⊂ A) (hBC : ¬ Disjoint B C) : C ⊆ B := by
  rw [mem_childClusters] at hB
  rcases hH.subset_or_subset_of_not_disjoint hB.1 hC hBC with h | h
  · by_contra hCB
    exact hB.2.2 C hC (ssubset_of_subset_not_subset h hCB) hCA
  · exact h

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:170
ADR11.IsHierarchy.exists_mem_childClusters_of_ne”. -/
theorem exists_mem_childClusters_of_ne (hH : IsHierarchy H) {A : Finset X} {x : X} (hx : x ∈ A)
    (hAx : A ≠ {x}) : ∃ B ∈ childClusters H A, x ∈ B := by
  set F := H.filter (fun C => x ∈ C ∧ C ⊂ A)
  have hF : F.Nonempty := ⟨{x}, mem_filter.2 ⟨hH.2.1 x, mem_singleton_self x,
    ssubset_of_subset_not_subset (singleton_subset_iff.2 hx)
      (fun h => hAx (Subset.antisymm h (singleton_subset_iff.2 hx)))⟩⟩
  have hmem : F.sup' hF id ∈ {C | C ∈ H ∧ x ∈ C ∧ C ⊂ A} :=
    Finset.sup'_mem _ (port_trees_hierarchy_hier_sup_mem hH x (· ⊂ A)) F hF id (fun C hC =>
      mem_filter.1 hC)
  refine ⟨F.sup' hF id, mem_childClusters.2 ⟨hmem.1, hmem.2.2, fun C hC hBC hCA => ?_⟩,
    hmem.2.1⟩
  have : C ⊆ F.sup' hF id :=
    Finset.le_sup' id (mem_filter.2 ⟨hC, hBC.subset hmem.2.1, hCA⟩)
  exact not_subset_of_ssubset hBC this

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:186
ADR11.IsHierarchy.existsUnique_mem_childClusters”. -/
theorem existsUnique_mem_childClusters (hH : IsHierarchy H) {A : Finset X} (hA : 2 ≤ #A)
    {x : X} (hx : x ∈ A) : ∃! B, B ∈ childClusters H A ∧ x ∈ B := by
  obtain ⟨B, hB, hxB⟩ := hH.exists_mem_childClusters hA hx
  refine ⟨B, ⟨hB, hxB⟩, fun C ⟨hC, hxC⟩ => ?_⟩
  by_contra hCB
  exact disjoint_left.1 (hH.disjoint_of_mem_childClusters hC hB hCB) hxC hxB

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:194
ADR11.IsHierarchy.exists_mem_childClusters_superset”. -/
theorem exists_mem_childClusters_superset (hH : IsHierarchy H) {A B : Finset X} (hB : B ∈ H)
    (hBA : B ⊂ A) : ∃ C ∈ childClusters H A, B ⊆ C := by
  obtain ⟨b, hb⟩ := hH.2.2.1 B hB
  have hAb : A ≠ {b} := by
    rintro rfl
    exact not_subset_of_ssubset hBA (singleton_subset_iff.2 hb)
  obtain ⟨C, hC, hbC⟩ := hH.exists_mem_childClusters_of_ne (hBA.subset hb) hAb
  exact ⟨C, hC, hH.subset_of_mem_childClusters hC hB hBA (not_disjoint_iff.2 ⟨b, hbC, hb⟩)⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:204
ADR11.IsHierarchy.lca_pair_eq_of_mem_childClusters”. -/
theorem lca_pair_eq_of_mem_childClusters (hH : IsHierarchy H) {A B₁ B₂ : Finset X} (hA : A ∈ H)
    (hB₁ : B₁ ∈ childClusters H A) (hB₂ : B₂ ∈ childClusters H A) (hne : B₁ ≠ B₂) {a₁ a₂ : X}
    (ha₁ : a₁ ∈ B₁) (ha₂ : a₂ ∈ B₂) : lca H {a₁, a₂} = A := by
  have hA₁ : a₁ ∈ A := (mem_childClusters.1 hB₁).2.1.subset ha₁
  have hA₂ : a₂ ∈ A := (mem_childClusters.1 hB₂).2.1.subset ha₂
  refine (hH.lca_eq_iff (insert_nonempty a₁ {a₂})).2 ⟨hA, ?_, fun D hD hsub => ?_⟩
  · rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨hA₁, hA₂⟩
  · rw [insert_subset_iff, singleton_subset_iff] at hsub
    rcases hH.subset_or_subset_of_mem hD hA hsub.1 hA₁ with h | h
    · by_contra hDA
      have hD' : D ⊂ A := ssubset_of_subset_not_subset h fun h' => hDA h'
      have h₁ := hH.subset_of_mem_childClusters hB₁ hD hD'
        (not_disjoint_iff.2 ⟨a₁, ha₁, hsub.1⟩)
      exact disjoint_left.1 (hH.disjoint_of_mem_childClusters hB₁ hB₂ hne) (h₁ hsub.2) ha₂
    · exact h

end IsHierarchy

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:227 ADR11.parentCluster”. -/
def parentCluster (H : Finset (Finset X)) (A : Finset X) : Finset X :=
  (H.filter (A ⊂ ·)).inf id

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:231 ADR11.parentCluster_subset”. -/
theorem parentCluster_subset {H : Finset (Finset X)} {A C : Finset X} (hC : C ∈ H)
    (hAC : A ⊂ C) : parentCluster H A ⊆ C :=
  Finset.inf_le (f := id) (mem_filter.2 ⟨hC, hAC⟩)

namespace IsHierarchy

variable {H : Finset (Finset X)}

/--
Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:239 ADR11.IsHierarchy.hier_parentCluster_aux”.
-/
theorem port_trees_hierarchy_hier_parentCluster_aux (hH : IsHierarchy H) {A : Finset X} (hA : A ∈ H)
    (hAu : A ≠ univ) : parentCluster H A ∈ H ∧ A ⊂ parentCluster H A := by
  obtain ⟨a, ha⟩ := hH.2.2.1 A hA
  have := Finset.inf_mem {C | C ∈ H ∧ a ∈ C ∧ A ⊂ C} ⟨hH.1, mem_univ a, ssubset_univ_iff.2 hAu⟩
    (port_trees_hierarchy_hier_inf_mem hH a (A ⊂ ·)) (H.filter (A ⊂ ·)) id
    (fun C hC => ⟨(mem_filter.1 hC).1, (mem_filter.1 hC).2.subset ha, (mem_filter.1 hC).2⟩)
  exact ⟨this.1, this.2.2⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:248 ADR11.IsHierarchy.parentCluster_mem”.
-/
theorem parentCluster_mem (hH : IsHierarchy H) {A : Finset X} (hA : A ∈ H) (hAu : A ≠ univ) :
    parentCluster H A ∈ H :=
  (port_trees_hierarchy_hier_parentCluster_aux hH hA hAu).1

/--
Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:253 ADR11.IsHierarchy.ssubset_parentCluster”.
-/
theorem ssubset_parentCluster (hH : IsHierarchy H) {A : Finset X} (hA : A ∈ H)
    (hAu : A ≠ univ) : A ⊂ parentCluster H A :=
  (port_trees_hierarchy_hier_parentCluster_aux hH hA hAu).2

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:258
ADR11.IsHierarchy.mem_childClusters_parentCluster”. -/
theorem mem_childClusters_parentCluster (hH : IsHierarchy H) {A : Finset X} (hA : A ∈ H)
    (hAu : A ≠ univ) : A ∈ childClusters H (parentCluster H A) :=
  mem_childClusters.2 ⟨hA, hH.ssubset_parentCluster hA hAu,
    fun _ hC hAC hCP => not_subset_of_ssubset hCP (parentCluster_subset hC hAC)⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:264
ADR11.IsHierarchy.parentCluster_eq_of_mem_childClusters”. -/
theorem parentCluster_eq_of_mem_childClusters (hH : IsHierarchy H) {A P : Finset X}
    (hP : P ∈ H) (h : A ∈ childClusters H P) : parentCluster H A = P := by
  obtain ⟨hA, hAP, hmax⟩ := mem_childClusters.1 h
  have hAu : A ≠ univ := fun e => not_subset_of_ssubset hAP (e ▸ subset_univ P)
  have hPm := hH.parentCluster_mem hA hAu
  have hAPm := hH.ssubset_parentCluster hA hAu
  obtain ⟨a, ha⟩ := hH.2.2.1 A hA
  apply Subset.antisymm (parentCluster_subset hP hAP)
  rcases hH.subset_or_subset_of_mem hP hPm (hAP.subset ha) (hAPm.subset ha) with h1 | h1
  · exact h1
  · by_contra h2
    exact hmax _ hPm hAPm (ssubset_of_subset_not_subset h1 h2)

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:278 ADR11.IsHierarchy.existsUnique_parent”.
-/
theorem existsUnique_parent (hH : IsHierarchy H) {A : Finset X} (hA : A ∈ H) (hAu : A ≠ univ) :
    ∃! P, P ∈ H ∧ A ∈ childClusters H P :=
  ⟨parentCluster H A, ⟨hH.parentCluster_mem hA hAu, hH.mem_childClusters_parentCluster hA hAu⟩,
    fun _ ⟨hP, h⟩ => (hH.parentCluster_eq_of_mem_childClusters hP h).symm⟩

end IsHierarchy

namespace SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:290 ADR11.SpeciesTree.restrict_clusters”.
-/
@[simp] theorem restrict_clusters (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).clusters = restrictClusters S σ.clusters := rfl

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:294 ADR11.SpeciesTree.restrict_length”. -/
@[simp] theorem restrict_length (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    (σ.restrict S hS).length = σ.restrictLength S := rfl

end SpeciesTree

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:301 ADR11.mem_restrictClusters”. -/
theorem mem_restrictClusters {S : Finset X} {H : Finset (Finset X)} {C : Finset S} :
    C ∈ restrictClusters S H ↔ ∃ A ∈ H, (A ∩ S).Nonempty ∧ A.subtype (· ∈ S) = C := by
  unfold restrictClusters
  rw [mem_image]
  simp only [mem_filter, and_assoc]

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:309 ADR11.mem_restrictSplits”. -/
theorem mem_restrictSplits {S : Finset X} {T : Finset (Finset X)} {C : Finset S} :
    C ∈ restrictSplits S T ↔
      ∃ A ∈ T, (A ∩ S).Nonempty ∧ (Aᶜ ∩ S).Nonempty ∧ A.subtype (· ∈ S) = C := by
  unfold restrictSplits
  rw [mem_image]
  simp only [mem_filter, and_assoc]

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:318 ADR11.subtype_nonempty_iff”. -/
theorem subtype_nonempty_iff {S A : Finset X} :
    (A.subtype (· ∈ S)).Nonempty ↔ (A ∩ S).Nonempty := by
  constructor
  · rintro ⟨⟨x, hxS⟩, hx⟩
    exact ⟨x, mem_inter.2 ⟨mem_subtype.1 hx, hxS⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, (mem_inter.1 hx).2⟩, mem_subtype.2 (mem_inter.1 hx).1⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:327 ADR11.subtype_compl”. -/
theorem subtype_compl {S : Finset X} (A : Finset X) :
    Aᶜ.subtype (· ∈ S) = (A.subtype (· ∈ S))ᶜ := by
  ext x
  simp [mem_subtype, mem_compl]

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:333 ADR11.subtype_ne_univ_iff”. -/
theorem subtype_ne_univ_iff {S A : Finset X} :
    A.subtype (· ∈ S) ≠ univ ↔ (Aᶜ ∩ S).Nonempty := by
  rw [← subtype_nonempty_iff, subtype_compl, Ne, ← compl_eq_empty_iff,
    ← not_nonempty_iff_eq_empty, not_not]

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:340 ADR11.map_subtype_eq_inter”. -/
theorem map_subtype_eq_inter (S A : Finset X) :
    (A.subtype (· ∈ S)).map (Function.Embedding.subtype _) = A ∩ S := by
  rw [subtype_map, filter_mem_eq_inter]

omit [Fintype X] in
/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:346 ADR11.subtype_mem_restrictClusters”. -/
theorem subtype_mem_restrictClusters {S : Finset X} {H : Finset (Finset X)} {A : Finset X}
    (hA : A ∈ H) (hAS : (A ∩ S).Nonempty) : A.subtype (· ∈ S) ∈ restrictClusters S H :=
  mem_restrictClusters.2 ⟨A, hA, hAS, rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:351 ADR11.subtype_lca_eq”. -/
theorem subtype_lca_eq {S : Finset X} {H : Finset (Finset X)} {C : Finset S}
    (hC : C ∈ restrictClusters S H) :
    (lca H (C.map (Function.Embedding.subtype _))).subtype (· ∈ S) = C := by
  obtain ⟨A, hA, -, rfl⟩ := mem_restrictClusters.1 hC
  apply Subset.antisymm
  · intro x hx
    rw [mem_subtype] at hx ⊢
    apply lca_subset hA _ hx
    rw [map_subtype_eq_inter]
    exact inter_subset_left
  · intro x hx
    rw [mem_subtype]
    apply subset_lca
    exact mem_map_of_mem _ hx

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:368
ADR11.IsHierarchy.mem_restrictClusters_iff”. -/
theorem IsHierarchy.mem_restrictClusters_iff {H : Finset (Finset X)} (hH : IsHierarchy H)
    {S : Finset X} {C : Finset S} :
    C ∈ restrictClusters S H ↔
      C.Nonempty ∧ (lca H (C.map (Function.Embedding.subtype _))).subtype (· ∈ S) = C := by
  constructor
  · intro hC
    obtain ⟨A, hA, hAS, rfl⟩ := mem_restrictClusters.1 hC
    exact ⟨subtype_nonempty_iff.2 hAS, subtype_lca_eq hC⟩
  · rintro ⟨hne, h⟩
    rw [← h]
    refine subtype_mem_restrictClusters (hH.lca_mem hne.map) ?_
    rw [← subtype_nonempty_iff, h]
    exact hne

namespace SpeciesTree

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:386
ADR11.SpeciesTree.restrictLength_subtype_eq”. -/
theorem restrictLength_subtype_eq (σ : SpeciesTree X) {S A : Finset X} (hA : A ∈ σ.clusters)
    (hAu : A ≠ univ)
    (h : ∀ B ∈ σ.clusters, B.subtype (· ∈ S) = A.subtype (· ∈ S) → B = A) :
    σ.restrictLength S (A.subtype (· ∈ S)) = σ.length A := by
  unfold restrictLength
  rw [Finset.sum_eq_single_of_mem A (mem_filter.2 ⟨hA, hAu, rfl⟩)]
  intro B hB hBA
  exact absurd (h B (mem_filter.1 hB).1 (mem_filter.1 hB).2.2) hBA

end SpeciesTree

section Unroot

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:405 ADR11.mem_unroot”. -/
theorem mem_unroot {G : Finset (Finset L)} {A : Finset L} :
    A ∈ unroot G ↔ (A ∈ G ∧ A ≠ univ) ∨ (Aᶜ ∈ G ∧ Aᶜ ≠ univ) := by
  unfold unroot
  simp only [mem_union, mem_erase, mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨B, ⟨hB1, hB2⟩, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨by rwa [compl_compl], by rwa [compl_compl]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨Aᶜ, ⟨h2, h1⟩, compl_compl A⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:418 ADR11.compl_mem_unroot”. -/
theorem compl_mem_unroot {G : Finset (Finset L)} {A : Finset L} :
    Aᶜ ∈ unroot G ↔ A ∈ unroot G := by
  rw [mem_unroot, mem_unroot, compl_compl, or_comm]

end Unroot

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:425 ADR11.hier_compat_symm”. -/
theorem port_trees_hierarchy_hier_compat_symm {A B : Finset X}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    B ⊆ A ∨ A ⊆ B ∨ Disjoint B A ∨ B ∪ A = univ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (union_comm A B ▸ h)))

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:435 ADR11.hier_compat_compl”. -/
theorem port_trees_hierarchy_hier_compat_compl {A B : Finset X}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    Aᶜ ⊆ B ∨ B ⊆ Aᶜ ∨ Disjoint Aᶜ B ∨ Aᶜ ∪ B = univ := by
  rcases h with h | h | h | h
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    by_cases hx : x ∈ A
    · exact mem_union_right _ (h hx)
    · exact mem_union_left _ (mem_compl.2 hx)
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hxA hxB => mem_compl.1 hxA (h hxB))))
  · exact Or.inr (Or.inl fun x hxB => mem_compl.2 fun hxA => disjoint_left.1 h hxA hxB)
  · refine Or.inl fun x hx => ?_
    have : x ∈ A ∪ B := h ▸ mem_univ x
    exact (mem_union.1 this).resolve_left (mem_compl.1 hx)

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:451
ADR11.IsHierarchy.compatible_of_mem_unroot”. -/
theorem IsHierarchy.compatible_of_mem_unroot {H : Finset (Finset X)} (hH : IsHierarchy H)
    {A B : Finset X} (hA : A ∈ unroot H) (hB : B ∈ unroot H) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ := by
  have base : ∀ P ∈ H, ∀ Q ∈ H, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q ∨ P ∪ Q = univ :=
    fun P hP Q hQ => by
      rcases hH.2.2.2 P hP Q hQ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  have right : ∀ A B : Finset X, (A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) →
      A ⊆ Bᶜ ∨ Bᶜ ⊆ A ∨ Disjoint A Bᶜ ∨ A ∪ Bᶜ = univ :=
    fun A B h => port_trees_hierarchy_hier_compat_symm (port_trees_hierarchy_hier_compat_compl
      (port_trees_hierarchy_hier_compat_symm h))
  rcases mem_unroot.1 hA with ⟨hA', -⟩ | ⟨hA', -⟩ <;>
    rcases mem_unroot.1 hB with ⟨hB', -⟩ | ⟨hB', -⟩
  · exact base A hA' B hB'
  · simpa only [compl_compl] using right A Bᶜ (base A hA' Bᶜ hB')
  · simpa only [compl_compl] using port_trees_hierarchy_hier_compat_compl (base Aᶜ hA' B hB')
  · simpa only [compl_compl] using right _ _ (port_trees_hierarchy_hier_compat_compl (base Aᶜ hA'
    Bᶜ hB'))

set_option linter.unusedDecidableInType false in
/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:474 ADR11.IsHierarchy.mem_of_triples”. -/
theorem IsHierarchy.mem_of_triples {H : Finset (Finset X)} (hH : IsHierarchy H) {A : Finset X}
    (hA : A.Nonempty) (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∉ A, ∃ C ∈ H, a ∈ C ∧ a' ∈ C ∧ b ∉ C) :
    A ∈ H := by
  obtain ⟨a, ha⟩ := hA
  suffices hsub : lca H A ⊆ A by
    rw [← Subset.antisymm hsub (subset_lca _ A)]
    exact hH.lca_mem ⟨a, ha⟩
  intro b hbL
  by_contra hbA
  set F := H.filter (fun C => a ∈ C ∧ b ∉ C)
  obtain ⟨C₀, hC₀, haC₀, -, hbC₀⟩ := h a ha a ha b hbA
  have hF : F.Nonempty := ⟨C₀, mem_filter.2 ⟨hC₀, haC₀, hbC₀⟩⟩
  have hU : F.sup' hF id ∈ {C | C ∈ H ∧ a ∈ C ∧ b ∉ C} :=
    Finset.sup'_mem _ (IsHierarchy.port_trees_hierarchy_hier_sup_mem hH a (b ∉ ·)) F hF id
      (fun C hC => mem_filter.1 hC)
  have hAU : A ⊆ F.sup' hF id := fun a' ha' => by
    obtain ⟨C, hC, haC, ha'C, hbC⟩ := h a ha a' ha' b hbA
    exact Finset.le_sup' id (mem_filter.2 ⟨hC, haC, hbC⟩) ha'C
  exact hU.2.2 (lca_subset hU.1 hAU hbL)

namespace SpeciesTree

/--
Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:499 ADR11.SpeciesTree.mem_clusters_of_triples”.
-/
theorem mem_clusters_of_triples (σ : SpeciesTree X) {A : Finset X} (hA : A.Nonempty)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∉ A, ∃ C ∈ σ.clusters, a ∈ C ∧ a' ∈ C ∧ b ∉ C) :
    A ∈ σ.clusters :=
  σ.isHierarchy.mem_of_triples hA h

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:507 ADR11.SpeciesTree.restrict_isBinary”.
-/
theorem restrict_isBinary {σ : SpeciesTree X} (hσ : σ.IsBinary) (S : Finset X)
    (hS : S.Nonempty) : (σ.restrict S hS).IsBinary := by
  intro C hC hC2
  rw [restrict_clusters] at hC ⊢
  have hH := σ.isHierarchy
  set T := C.map (Function.Embedding.subtype (· ∈ S))
  have hTC : #T = #C := card_map _
  have hT : T.Nonempty := card_pos.1 (by omega)
  have hTS : T ⊆ S := fun x hx => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  have hL : lca σ.clusters T ∈ σ.clusters := hH.lca_mem hT
  have hLC : (lca σ.clusters T).subtype (· ∈ S) = C := subtype_lca_eq hC
  have hL2 : 2 ≤ #(lca σ.clusters T) := by
    have := card_le_card (subset_lca σ.clusters T)
    omega
  obtain ⟨B, hB, D, hD, hBD, hBDL⟩ := hσ _ hL hL2
  have hnot : ∀ E ∈ σ.clusters, E ⊆ lca σ.clusters T → E ≠ lca σ.clusters T → ¬ T ⊆ E :=
    fun E hE hEL hne hTE => hne (Subset.antisymm hEL (lca_subset hE hTE))
  have hBne : B ≠ lca σ.clusters T := by
    intro e
    obtain ⟨d, hd⟩ := σ.nonempty_of_mem D hD
    exact disjoint_left.1 hBD (e ▸ hBDL ▸ mem_union_right B hd) hd
  have hDne : D ≠ lca σ.clusters T := by
    intro e
    obtain ⟨b, hb⟩ := σ.nonempty_of_mem B hB
    exact disjoint_left.1 hBD hb (e ▸ hBDL ▸ mem_union_left D hb)
  have hBS : (B ∩ S).Nonempty := by
    obtain ⟨t, htT, htD⟩ := not_subset.1 (hnot D hD (hBDL ▸ subset_union_right) hDne)
    have htL : t ∈ B ∪ D := hBDL ▸ subset_lca _ T htT
    exact ⟨t, mem_inter.2 ⟨(mem_union.1 htL).resolve_right htD, hTS htT⟩⟩
  have hDS : (D ∩ S).Nonempty := by
    obtain ⟨t, htT, htB⟩ := not_subset.1 (hnot B hB (hBDL ▸ subset_union_left) hBne)
    have htL : t ∈ B ∪ D := hBDL ▸ subset_lca _ T htT
    exact ⟨t, mem_inter.2 ⟨(mem_union.1 htL).resolve_left htB, hTS htT⟩⟩
  refine ⟨B.subtype (· ∈ S), subtype_mem_restrictClusters hB hBS,
    D.subtype (· ∈ S), subtype_mem_restrictClusters hD hDS, ?_, ?_⟩
  · exact disjoint_left.2 fun x hxB hxD =>
      disjoint_left.1 hBD (mem_subtype.1 hxB) (mem_subtype.1 hxD)
  · rw [← hLC, ← hBDL]
    ext x
    simp only [mem_union, mem_subtype]

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:554
ADR11.SpeciesTree.SameRootedMetricTree.refl”. -/
theorem SameRootedMetricTree.refl (σ : SpeciesTree X) : σ.SameRootedMetricTree σ :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:557
ADR11.SpeciesTree.SameRootedMetricTree.symm”. -/
theorem SameRootedMetricTree.symm {σ σ' : SpeciesTree X} (h : σ.SameRootedMetricTree σ') :
    σ'.SameRootedMetricTree σ :=
  ⟨h.1.symm, fun A hA h2 hu => (h.2 A (h.1 ▸ hA) h2 hu).symm⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:561
ADR11.SpeciesTree.SameRootedMetricTree.trans”. -/
theorem SameRootedMetricTree.trans {σ σ' σ'' : SpeciesTree X} (h : σ.SameRootedMetricTree σ')
    (h' : σ'.SameRootedMetricTree σ'') : σ.SameRootedMetricTree σ'' :=
  ⟨h.1.trans h'.1, fun A hA h2 hu => (h.2 A hA h2 hu).trans (h'.2 A (h.1 ▸ hA) h2 hu)⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:565
ADR11.SpeciesTree.SameUnrootedMetricTree.refl”. -/
theorem SameUnrootedMetricTree.refl (σ : SpeciesTree X) : σ.SameUnrootedMetricTree σ :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:568
ADR11.SpeciesTree.SameUnrootedMetricTree.symm”. -/
theorem SameUnrootedMetricTree.symm {σ σ' : SpeciesTree X} (h : σ.SameUnrootedMetricTree σ') :
    σ'.SameUnrootedMetricTree σ :=
  ⟨h.1.symm, fun A hA h2 h2' => (h.2 A (h.1 ▸ hA) h2 h2').symm⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:572
ADR11.SpeciesTree.SameUnrootedMetricTree.trans”. -/
theorem SameUnrootedMetricTree.trans {σ σ' σ'' : SpeciesTree X}
    (h : σ.SameUnrootedMetricTree σ') (h' : σ'.SameUnrootedMetricTree σ'') :
    σ.SameUnrootedMetricTree σ'' :=
  ⟨h.1.trans h'.1, fun A hA h2 h2' => (h.2 A hA h2 h2').trans (h'.2 A (h.1 ▸ hA) h2 h2')⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:578
ADR11.SpeciesTree.hier_mem_unroot_of_card_le_three”. -/
theorem port_trees_hierarchy_hier_mem_unroot_of_card_le_three (hX : Fintype.card X ≤ 3) (σ :
    SpeciesTree X)
    (A : Finset X) : A ∈ unroot σ.clusters ↔ A.Nonempty ∧ A ≠ univ := by
  rw [mem_unroot]
  constructor
  · rintro (⟨hA, hAu⟩ | ⟨hA, hAu⟩)
    · exact ⟨σ.nonempty_of_mem A hA, hAu⟩
    · refine ⟨(compl_ne_univ_iff_nonempty A).1 hAu, ?_⟩
      rintro rfl
      exact (σ.nonempty_of_mem _ hA).ne_empty compl_univ
  · rintro ⟨hne, hAu⟩
    have h1 : 1 ≤ #A := card_pos.2 hne
    have hc : #A + #Aᶜ = Fintype.card X := card_add_card_compl A
    have h2 : 1 ≤ #Aᶜ := card_pos.2 (by
      obtain ⟨x, hx⟩ := (not_forall.1 fun h => hAu (eq_univ_iff_forall.2 h))
      exact ⟨x, mem_compl.2 hx⟩)
    by_cases hA1 : #A = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hA1
      exact Or.inl ⟨σ.singleton_mem x, hAu⟩
    · obtain ⟨x, hx⟩ := card_eq_one.1 (show #Aᶜ = 1 by omega)
      exact Or.inr ⟨hx ▸ σ.singleton_mem x, (compl_ne_univ_iff_nonempty A).2 hne⟩

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:600
ADR11.SpeciesTree.sameUnrootedMetricTree_of_card_le_three”. -/
theorem sameUnrootedMetricTree_of_card_le_three (hX : Fintype.card X ≤ 3)
    (σ σ' : SpeciesTree X) : σ.SameUnrootedMetricTree σ' := by
  refine ⟨?_, fun A _ h1 h2 => ?_⟩
  · ext A
    rw [port_trees_hierarchy_hier_mem_unroot_of_card_le_three hX σ,
      port_trees_hierarchy_hier_mem_unroot_of_card_le_three hX σ']
  · have := card_add_card_compl A
    omega

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:611 ADR11.SpeciesTree.restrict_unroot”. -/
theorem restrict_unroot (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) :
    unroot (σ.restrict S hS).clusters = restrictSplits S (unroot σ.clusters) := by
  ext C
  rw [mem_unroot, restrict_clusters, mem_restrictSplits]
  constructor
  · rintro (⟨hC, hCu⟩ | ⟨hC, hCu⟩)
    · obtain ⟨A, hA, hAS, rfl⟩ := mem_restrictClusters.1 hC
      refine ⟨A, mem_unroot.2 (Or.inl ⟨hA, ?_⟩), hAS, subtype_ne_univ_iff.1 hCu, rfl⟩
      rintro rfl
      exact hCu (subtype_univ _)
    · obtain ⟨A, hA, hAS, hAC⟩ := mem_restrictClusters.1 hC
      have hAu : A ≠ univ := by
        rintro rfl
        exact hCu (hAC ▸ subtype_univ _)
      refine ⟨Aᶜ, compl_mem_unroot.2 (mem_unroot.2 (Or.inl ⟨hA, hAu⟩)),
        subtype_ne_univ_iff.1 (hAC ▸ hCu), by rwa [compl_compl], ?_⟩
      rw [subtype_compl, hAC, compl_compl]
  · rintro ⟨A, hA, hAS, hAcS, rfl⟩
    rcases mem_unroot.1 hA with ⟨hA', -⟩ | ⟨hA', -⟩
    · exact Or.inl ⟨subtype_mem_restrictClusters hA' hAS, subtype_ne_univ_iff.2 hAcS⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← subtype_compl]
        exact subtype_mem_restrictClusters hA' hAcS
      · rw [← subtype_compl]
        exact subtype_ne_univ_iff.2 (by rwa [compl_compl])

/--
Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:639 ADR11.SpeciesTree.restrict_unrootedLength”.
-/
theorem restrict_unrootedLength (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty)
    (C : Finset S) (hC₁ : 2 ≤ #C)
    (hC₂ : 2 ≤ #Cᶜ) :
    (σ.restrict S hS).unrootedLength C =
      (1 / 2 : ℝ) * ∑ A ∈ unroot σ.clusters with A.subtype (· ∈ S) = C ∨ A.subtype (· ∈ S) = Cᶜ,
        σ.unrootedLength A := by
  have : Nonempty X := ⟨hS.choose⟩
  have hCne : C.Nonempty := card_pos.1 (by omega)
  have hCcne : Cᶜ.Nonempty := card_pos.1 (by omega)
  have hCu : C ≠ univ := fun e => by
    rw [e, compl_univ] at hCcne
    exact not_nonempty_empty hCcne
  have hCcu : Cᶜ ≠ univ := (compl_ne_univ_iff_nonempty C).2 hCne
  set p : Finset X → Prop := fun A => A.subtype (· ∈ S) = C ∨ A.subtype (· ∈ S) = Cᶜ with hp
  have hpc : ∀ A, p Aᶜ ↔ p A := by
    intro A
    simp only [hp, subtype_compl, compl_inj_iff]
    rw [compl_eq_comm, eq_comm (a := Cᶜ)]
    exact or_comm
  set M := ∑ A ∈ σ.clusters with A ≠ univ ∧ p A, σ.length A with hM
  have hL : (σ.restrict S hS).unrootedLength C = M := by
    unfold unrootedLength
    rw [restrict_clusters, restrict_length, hM]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A => A.subtype (· ∈ S))
      (t := (restrictClusters S σ.clusters).filter (fun D => D ≠ univ ∧ (D = C ∨ D = Cᶜ)))]
    · apply Finset.sum_congr rfl
      intro D hD
      unfold restrictLength
      rw [filter_filter]
      refine Finset.sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
      have hD' := (mem_filter.1 hD).2.2
      constructor
      · rintro ⟨⟨h2, -⟩, h3⟩
        exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        have hpA : p A := by
          change A.subtype (· ∈ S) = C ∨ A.subtype (· ∈ S) = Cᶜ
          rw [h3]
          exact hD'
        exact ⟨⟨h2, hpA⟩, h3⟩
    · intro A hA
      obtain ⟨hA1, -, hA3⟩ := mem_filter.1 hA
      refine mem_filter.2 ⟨mem_restrictClusters.2 ⟨A, hA1, ?_, rfl⟩, ?_, hA3⟩
      · rw [← subtype_nonempty_iff]
        rcases hA3 with h | h <;> rw [h] <;> assumption
      · rcases hA3 with h | h <;> rw [h] <;> assumption
  set f : Finset X → ℝ := fun B => if B ∈ σ.clusters ∧ B ≠ univ then σ.length B else 0 with hf
  have key1 : ∀ A, σ.unrootedLength A = f A + f Aᶜ := by
    intro A
    unfold unrootedLength
    rw [show σ.clusters.filter (fun B => B ≠ univ ∧ (B = A ∨ B = Aᶜ)) =
        ({A, Aᶜ} : Finset (Finset X)).filter (fun B => B ∈ σ.clusters ∧ B ≠ univ) by
      ext B
      simp only [mem_filter, mem_insert, mem_singleton]
      tauto]
    rw [sum_filter, sum_pair ne_compl_self]
  have hT : ∀ A ∈ (unroot σ.clusters).filter p, Aᶜ ∈ (unroot σ.clusters).filter p := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    exact mem_filter.2 ⟨compl_mem_unroot.2 hA1, (hpc A).2 hA2⟩
  have key2 : ∑ A ∈ (unroot σ.clusters).filter p, f Aᶜ =
      ∑ A ∈ (unroot σ.clusters).filter p, f A :=
    Finset.sum_nbij' compl compl hT hT (fun A _ => compl_compl A) (fun A _ => compl_compl A)
      (fun _ _ => rfl)
  have key3 : ∑ A ∈ (unroot σ.clusters).filter p, f A = M := by
    simp only [hf, hM]
    rw [← sum_filter, filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_filter]
    constructor
    · rintro ⟨-, hpA, hA, hAu⟩
      exact ⟨hA, hAu, hpA⟩
    · rintro ⟨hA, hAu, hpA⟩
      exact ⟨mem_unroot.2 (Or.inl ⟨hA, hAu⟩), hpA, hA, hAu⟩
  have hR : ∑ A ∈ unroot σ.clusters with p A, σ.unrootedLength A = 2 * M := by
    rw [Finset.sum_congr rfl fun A _ => key1 A, sum_add_distrib, key2, key3]
    ring
  rw [hL, hR]
  ring

/--
Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:725 ADR11.SpeciesTree.unrootedLength_compl”. -/
theorem unrootedLength_compl (σ : SpeciesTree X) (A : Finset X) :
    σ.unrootedLength Aᶜ = σ.unrootedLength A := by
  unfold unrootedLength
  refine Finset.sum_congr (filter_congr fun B _ => ?_) fun _ _ => rfl
  rw [compl_compl, or_comm]

/-- Source: vu_le2026_adr11, “ADR11/Trees/Hierarchy.lean:733
ADR11.SpeciesTree.restrict_unrootedLength_eq_of_unique”. -/
theorem restrict_unrootedLength_eq_of_unique (σ : SpeciesTree X) (S : Finset X)
    (hS : S.Nonempty) {A : Finset X} (hA : A ∈ unroot σ.clusters) {C : Finset S}
    (hAC : A.subtype (· ∈ S) = C) (hC₁ : 2 ≤ #C) (hC₂ : 2 ≤ #Cᶜ)
    (huniq : ∀ B ∈ unroot σ.clusters,
      B.subtype (· ∈ S) = C ∨ B.subtype (· ∈ S) = Cᶜ → B = A ∨ B = Aᶜ) :
    (σ.restrict S hS).unrootedLength C = σ.unrootedLength A := by
  have : Nonempty X := ⟨hS.choose⟩
  have hCu : C ≠ univ := fun e => by
    have hCcne : Cᶜ.Nonempty := card_pos.1 (by omega)
    rw [e, compl_univ] at hCcne
    exact not_nonempty_empty hCcne
  have hCmem : C ∈ unroot (σ.restrict S hS).clusters := by
    rw [restrict_unroot, mem_restrictSplits]
    refine ⟨A, hA, ?_, subtype_ne_univ_iff.1 (hAC ▸ hCu), hAC⟩
    rw [← subtype_nonempty_iff, hAC]
    exact card_pos.1 (by omega)
  rw [restrict_unrootedLength σ S hS C hC₁ hC₂]
  have hset : (unroot σ.clusters).filter
      (fun B => B.subtype (· ∈ S) = C ∨ B.subtype (· ∈ S) = Cᶜ) = {A, Aᶜ} := by
    ext B
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hB, hBC⟩
      exact huniq B hB hBC
    · rintro (rfl | rfl)
      · exact ⟨hA, Or.inl hAC⟩
      · exact ⟨compl_mem_unroot.2 hA, Or.inr (by rw [subtype_compl, hAC])⟩
  rw [hset, sum_pair ne_compl_self, unrootedLength_compl]
  ring

end SpeciesTree

end Rhone.ADR11
