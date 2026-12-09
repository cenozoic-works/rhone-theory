/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/FourTaxaAnalysis.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_map_compl <-
    ADR11.four_map_compl,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_relabelFamily_singleton <-
    ADR11.four_relabelFamily_singleton,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_relabelFamily_treeOfClusters <-
    ADR11.four_relabelFamily_treeOfClusters,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_dist_relabel <-
    ADR11.four_dist_relabel,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_mem_unroot_relabel <-
    ADR11.four_mem_unroot_relabel,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_U4_one_card_two <-
    ADR11.four_U4_one_card_two,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_U4_zero_card_two <-
    ADR11.four_U4_zero_card_two, Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_mem_U4_one
    <- ADR11.four_mem_U4_one, Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_compl_01 <-
    ADR11.four_compl_01, Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_compl_23 <-
    ADR11.four_compl_23, Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_treeOfClusters_23
    <- ADR11.four_treeOfClusters_23,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_treeOfClusters_cases <-
    ADR11.four_treeOfClusters_cases,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_treeOfClusters_cases' <-
    ADR11.four_treeOfClusters_cases',
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum <-
    ADR11.four_unrootedLength_eq_sum,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_not_isBinary_of_clusters <-
    ADR11.four_not_isBinary_of_clusters,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_unrootedDist_U4_one <-
    ADR11.four_unrootedDist_U4_one, Rhone.ADR11.four_unrootedLength_pos <-
    ADR11.four_unrootedLength_pos, Rhone.ADR11.four_unrootedDist_eq_zero <-
    ADR11.four_unrootedDist_eq_zero, Rhone.ADR11.four_unrootedDist_ext <-
    ADR11.four_unrootedDist_ext, Rhone.ADR11.four_unrootedDist_of_mem_of_U4 <-
    ADR11.four_unrootedDist_of_mem_of_U4, Rhone.ADR11.four_unrootedDist_of_ne_of_U4 <-
    ADR11.four_unrootedDist_of_ne_of_U4, Rhone.ADR11.four_unrootedDist_of_star_of_U4 <-
    ADR11.four_unrootedDist_of_star_of_U4, Rhone.ADR11.four_unrootedDist_of_mem <-
    ADR11.four_unrootedDist_of_mem, Rhone.ADR11.four_unrootedDist_of_ne_of_isBinary <-
    ADR11.four_unrootedDist_of_ne_of_isBinary,
    Rhone.ADR11.port_identifiability_fourtaxaanalysis_four_exists_split_of_isBinary <-
    ADR11.four_exists_split_of_isBinary,
    Rhone.ADR11.four_unrootedDist_eq_of_sameUnrootedMetricTree <-
    ADR11.four_unrootedDist_eq_of_sameUnrootedMetricTree, Rhone.ADR11.four_recovery <-
    ADR11.four_recovery
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private theorem helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.Rootings.Statements
public import Rhone.External.ADR11.Trees.Classify
public import Rhone.External.ADR11.Trees.Hierarchy

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:42 ADR11.four_map_compl”.
-/
lemma port_identifiability_fourtaxaanalysis_four_map_compl {Y : Type*} [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y)
    (A : Finset X) : (A.map e.toEmbedding)ᶜ = Aᶜ.map e.toEmbedding := by
  ext y
  simp [Finset.mem_map_equiv]

omit [Fintype X] [DecidableEq X] in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:48
ADR11.four_relabelFamily_singleton”. -/
lemma port_identifiability_fourtaxaanalysis_four_relabelFamily_singleton {Y : Type*} [DecidableEq
    Y] (e : X ≃ Y)
    (A : Finset X) : relabelFamily e {A} = {A.map e.toEmbedding} :=
  image_singleton _ _

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:53
ADR11.four_relabelFamily_treeOfClusters”. -/
lemma port_identifiability_fourtaxaanalysis_four_relabelFamily_treeOfClusters {Y : Type*} [Fintype
    Y] [DecidableEq Y]
    (e : X ≃ Y) (C : Finset (Finset X)) :
    relabelFamily e (treeOfClusters C) = treeOfClusters (relabelFamily e C) := by
  unfold treeOfClusters
  rw [← unroot_relabelFamily]
  congr 1
  unfold relabelFamily
  rw [image_insert, image_union, image_image, Finset.map_univ_equiv]
  congr 2
  ext D
  simp only [mem_image, mem_univ, true_and, Function.comp_apply, Finset.map_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.symm y, by simp⟩

/--
Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:72 ADR11.four_dist_relabel”.
-/
lemma port_identifiability_fourtaxaanalysis_four_dist_relabel (e : Fin 4 ≃ X) (σ : SpeciesTree X)
    (B : Finset X) :
    σ.unrootedDist id (treeOfClusters {B}) =
      (σ.relabel e.symm).unrootedDist id (treeOfClusters {B.map e.symm.toEmbedding}) := by
  rw [← SpeciesTree.unrootedDist_relabel σ e.symm (treeOfClusters {B}),
    port_identifiability_fourtaxaanalysis_four_relabelFamily_treeOfClusters,
      port_identifiability_fourtaxaanalysis_four_relabelFamily_singleton]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:78
ADR11.four_mem_unroot_relabel”. -/
lemma port_identifiability_fourtaxaanalysis_four_mem_unroot_relabel (e : Fin 4 ≃ X) (σ :
    SpeciesTree X) (B : Finset X) :
    B ∈ unroot σ.clusters ↔ B.map e.symm.toEmbedding ∈ unroot (σ.relabel e.symm).clusters := by
  rw [SpeciesTree.relabel_clusters, unroot_relabelFamily, map_mem_relabelFamily]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:84
ADR11.four_U4_one_card_two”. -/
lemma port_identifiability_fourtaxaanalysis_four_U4_one_card_two :
    ∀ B : Finset (Fin 4), B ∈ U4 1 → #B = 2 → B = {0, 1} ∨ B = {2, 3} := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:88
ADR11.four_U4_zero_card_two”. -/
lemma port_identifiability_fourtaxaanalysis_four_U4_zero_card_two : ∀ B : Finset (Fin 4), B ∈ U4 0
    → #B ≠ 2 := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:91 ADR11.four_mem_U4_one”.
-/
lemma port_identifiability_fourtaxaanalysis_four_mem_U4_one : ({0, 1} : Finset (Fin 4)) ∈ U4 1 := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:94 ADR11.four_compl_01”.
-/
lemma port_identifiability_fourtaxaanalysis_four_compl_01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} :=
    by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:97 ADR11.four_compl_23”.
-/
lemma port_identifiability_fourtaxaanalysis_four_compl_23 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} :=
    by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:100
ADR11.four_treeOfClusters_23”. -/
lemma port_identifiability_fourtaxaanalysis_four_treeOfClusters_23 :
    treeOfClusters {({2, 3} : Finset (Fin 4))} = treeOfClusters {{0, 1}} := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:105
ADR11.four_treeOfClusters_cases”. -/
lemma port_identifiability_fourtaxaanalysis_four_treeOfClusters_cases : ∀ B : Finset (Fin 4), #B =
    2 →
    treeOfClusters {B} = treeOfClusters {{0, 1}} ∨ treeOfClusters {B} = treeOfClusters {{0, 2}} ∨
      treeOfClusters {B} = treeOfClusters {{0, 3}} := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:110
ADR11.four_treeOfClusters_cases'”. -/
lemma port_identifiability_fourtaxaanalysis_four_treeOfClusters_cases' : ∀ B : Finset (Fin 4), #B
    = 2 → B ≠ {0, 1} →
    B ≠ {2, 3} →
      treeOfClusters {B} = treeOfClusters {{0, 2}} ∨
        treeOfClusters {B} = treeOfClusters {{0, 3}} := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:117
ADR11.four_unrootedLength_eq_sum”. -/
lemma port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum (τ : SpeciesTree X) (A :
    Finset X)
    {S : Finset (Finset X)}
    (hS : τ.clusters.filter (fun C => C ≠ univ ∧ (C = A ∨ C = Aᶜ)) = S) :
    τ.unrootedLength A = ∑ C ∈ S, τ.length C := by
  unfold SpeciesTree.unrootedLength
  rw [hS]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:125
ADR11.four_not_isBinary_of_clusters”. -/
lemma port_identifiability_fourtaxaanalysis_four_not_isBinary_of_clusters {τ : SpeciesTree (Fin 4)}
    {H : Finset (Finset (Fin 4))} (hc : τ.clusters = H)
    (hH : ¬ ∀ A ∈ H, 2 ≤ #A → ∃ B ∈ H, ∃ C ∈ H, Disjoint B C ∧ B ∪ C = A) : ¬ τ.IsBinary := by
  intro hb
  refine hH fun A hA h2 => ?_
  rw [← hc] at hA ⊢
  exact hb A hA h2

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:136
ADR11.four_unrootedDist_U4_one”. -/
lemma port_identifiability_fourtaxaanalysis_four_unrootedDist_U4_one (τ : SpeciesTree (Fin 4)) (hτ
    : τ.IsBinary)
    (h : unroot τ.clusters = U4 1) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-τ.unrootedLength {0, 1}) ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * exp (-τ.unrootedLength {0, 1}) ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * exp (-τ.unrootedLength {0, 1}) := by
  have hm := mem_rootings4 τ 1 (by decide) h
  simp only [rootings4, mem_insert, mem_singleton] at hm
  rcases hm with hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨h1, h2, h3⟩ := rootingDist4_1_0 τ hc
    rw [port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum τ {0, 1} (S := {{0, 1}})
      (by rw [hc]; decide), sum_singleton]
    exact ⟨by rw [h1]; ring, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := rootingDist4_1_1 τ hc
    rw [port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum τ {0, 1} (S := {{0, 1}})
      (by rw [hc]; decide), sum_singleton]
    exact ⟨by rw [h1]; ring, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := rootingDist4_1_2 τ hc
    rw [port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum τ {0, 1} (S := {{2, 3}})
      (by rw [hc]; decide), sum_singleton]
    exact ⟨by rw [h1]; ring, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := rootingDist4_1_3 τ hc
    rw [port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum τ {0, 1} (S := {{2, 3}})
      (by rw [hc]; decide), sum_singleton]
    exact ⟨by rw [h1]; ring, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := rootingDist4_1_4 τ hc
    rw [port_identifiability_fourtaxaanalysis_four_unrootedLength_eq_sum τ {0, 1} (S := {{0, 1},
      {2, 3}}) (by rw [hc]; decide),
      sum_pair (by decide), neg_add, exp_add]
    exact ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring⟩
  · exact absurd hτ (port_identifiability_fourtaxaanalysis_four_not_isBinary_of_clusters hc (by
    decide))
  · exact absurd hτ (port_identifiability_fourtaxaanalysis_four_not_isBinary_of_clusters hc (by
    decide))

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:167
ADR11.four_unrootedLength_pos”. -/
theorem four_unrootedLength_pos (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) : 0 < σ.unrootedLength A := by
  unfold SpeciesTree.unrootedLength
  refine Finset.sum_pos (fun C hC => ?_) ?_
  · rw [mem_filter] at hC
    exact σ.length_pos C hC.1 hC.2.1
  · rcases mem_unroot.1 hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A, mem_filter.2 ⟨h1, h2, Or.inl rfl⟩⟩
    · exact ⟨Aᶜ, mem_filter.2 ⟨h1, h2, Or.inr rfl⟩⟩

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:179
ADR11.four_unrootedDist_eq_zero”. -/
theorem four_unrootedDist_eq_zero (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    (T : Finset (Finset X)) (hT : ∀ B : Finset X, #B = 2 → T ≠ treeOfClusters {B}) :
    σ.unrootedDist id T = 0 := by
  let e : Fin 4 ≃ X := (Fintype.equivFinOfCardEq hX).symm
  have key : ∀ C : Finset (Fin 4), #C = 2 → relabelFamily e.symm T ≠ treeOfClusters {C} := by
    intro C hC hTC
    refine hT (C.map e.toEmbedding) (by rw [card_map, hC]) ?_
    have := congrArg (relabelFamily e.symm.symm) hTC
    rwa [relabelFamily_symm,
      port_identifiability_fourtaxaanalysis_four_relabelFamily_treeOfClusters,
      port_identifiability_fourtaxaanalysis_four_relabelFamily_singleton,
      Equiv.symm_symm] at this
  rw [← SpeciesTree.unrootedDist_relabel σ e.symm T]
  exact unrootedDist_eq_zero_four _ _ ⟨key _ (by decide), key _ (by decide), key _ (by decide)⟩

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:194
ADR11.four_unrootedDist_ext”. -/
theorem four_unrootedDist_ext (hX : Fintype.card X = 4) {σ σ' : SpeciesTree X}
    (h : ∀ B : Finset X, #B = 2 →
      σ.unrootedDist id (treeOfClusters {B}) = σ'.unrootedDist id (treeOfClusters {B})) :
    σ.unrootedDist id = σ'.unrootedDist id := by
  funext T
  by_cases hT : ∃ B : Finset X, #B = 2 ∧ T = treeOfClusters {B}
  · obtain ⟨B, hB, rfl⟩ := hT
    exact h B hB
  · push Not at hT
    rw [four_unrootedDist_eq_zero hX σ T hT, four_unrootedDist_eq_zero hX σ' T hT]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:210
ADR11.four_unrootedDist_of_mem_of_U4”. -/
theorem four_unrootedDist_of_mem_of_U4 (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    {A : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2)
    (core : ∀ e : Fin 4 ≃ X, unroot (σ.relabel e.symm).clusters = U4 1 →
      (σ.relabel e.symm).unrootedDist id (treeOfClusters {{0, 1}}) =
        1 - 2 / 3 * exp (-(σ.relabel e.symm).unrootedLength {0, 1})) :
    σ.unrootedDist id (treeOfClusters {A}) = 1 - 2 / 3 * exp (-σ.unrootedLength A) := by
  obtain ⟨e, k, hk, he⟩ := exists_equiv_unroot_eq_U4 hX σ
  have hA' : A.map e.symm.toEmbedding ∈ U4 k := by
    rw [← he]
    exact (port_identifiability_fourtaxaanalysis_four_mem_unroot_relabel e σ A).1 hA
  have hA'2 : #(A.map e.symm.toEmbedding) = 2 := by rw [card_map, hA2]
  rw [port_identifiability_fourtaxaanalysis_four_dist_relabel e σ A, ←
    SpeciesTree.unrootedLength_relabel σ e.symm A]
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact absurd hA'2 (port_identifiability_fourtaxaanalysis_four_U4_zero_card_two _ hA')
  · have h1 := core e he
    rcases port_identifiability_fourtaxaanalysis_four_U4_one_card_two _ hA' hA'2 with h01 | h23
    · rw [h01, h1]
    · rw [h23, port_identifiability_fourtaxaanalysis_four_treeOfClusters_23, h1, ←
      port_identifiability_fourtaxaanalysis_four_compl_01, SpeciesTree.unrootedLength_compl]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:232
ADR11.four_unrootedDist_of_ne_of_U4”. -/
theorem four_unrootedDist_of_ne_of_U4 (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    {A B : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) (hB2 : #B = 2) (hBA : B ≠ A)
    (hBA' : B ≠ Aᶜ)
    (core : ∀ e : Fin 4 ≃ X, unroot (σ.relabel e.symm).clusters = U4 1 →
      (σ.relabel e.symm).unrootedDist id (treeOfClusters {{0, 2}}) =
          1 / 3 * exp (-(σ.relabel e.symm).unrootedLength {0, 1}) ∧
        (σ.relabel e.symm).unrootedDist id (treeOfClusters {{0, 3}}) =
          1 / 3 * exp (-(σ.relabel e.symm).unrootedLength {0, 1})) :
    σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 * exp (-σ.unrootedLength A) := by
  obtain ⟨e, k, hk, he⟩ := exists_equiv_unroot_eq_U4 hX σ
  have hA' : A.map e.symm.toEmbedding ∈ U4 k := by
    rw [← he]
    exact (port_identifiability_fourtaxaanalysis_four_mem_unroot_relabel e σ A).1 hA
  have hA'2 : #(A.map e.symm.toEmbedding) = 2 := by rw [card_map, hA2]
  have hB'2 : #(B.map e.symm.toEmbedding) = 2 := by rw [card_map, hB2]
  have hB'A : B.map e.symm.toEmbedding ≠ A.map e.symm.toEmbedding :=
    fun h => hBA (Finset.map_injective _ h)
  have hB'A' : B.map e.symm.toEmbedding ≠ (A.map e.symm.toEmbedding)ᶜ := by
    rw [port_identifiability_fourtaxaanalysis_four_map_compl]
    exact fun h => hBA' (Finset.map_injective _ h)
  rw [port_identifiability_fourtaxaanalysis_four_dist_relabel e σ B, ←
    SpeciesTree.unrootedLength_relabel σ e.symm A]
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact absurd hA'2 (port_identifiability_fourtaxaanalysis_four_U4_zero_card_two _ hA')
  · obtain ⟨h2, h3⟩ := core e he
    have hcases : (σ.relabel e.symm).unrootedLength (A.map e.symm.toEmbedding) =
        (σ.relabel e.symm).unrootedLength {0, 1} ∧
        B.map e.symm.toEmbedding ≠ {0, 1} ∧ B.map e.symm.toEmbedding ≠ {2, 3} := by
      rcases port_identifiability_fourtaxaanalysis_four_U4_one_card_two _ hA' hA'2 with h01 | h23
      · rw [h01, port_identifiability_fourtaxaanalysis_four_compl_01] at hB'A'
        rw [h01] at hB'A
        exact ⟨by rw [h01], hB'A, hB'A'⟩
      · rw [h23, port_identifiability_fourtaxaanalysis_four_compl_23] at hB'A'
        rw [h23] at hB'A
        exact ⟨by rw [h23, ← port_identifiability_fourtaxaanalysis_four_compl_01,
          SpeciesTree.unrootedLength_compl], hB'A', hB'A⟩
    rw [hcases.1]
    rcases port_identifiability_fourtaxaanalysis_four_treeOfClusters_cases' _ hB'2 hcases.2.1
      hcases.2.2 with h | h
    · rw [h, h2]
    · rw [h, h3]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:274
ADR11.four_unrootedDist_of_star_of_U4”. -/
theorem four_unrootedDist_of_star_of_U4 (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    (hσ : ∀ A ∈ unroot σ.clusters, #A ≠ 2) {B : Finset X} (hB2 : #B = 2)
    (core : ∀ e : Fin 4 ≃ X, unroot (σ.relabel e.symm).clusters = U4 0 →
      (σ.relabel e.symm).unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
        (σ.relabel e.symm).unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
        (σ.relabel e.symm).unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3) :
    σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 := by
  obtain ⟨e, k, hk, he⟩ := exists_equiv_unroot_eq_U4 hX σ
  rw [port_identifiability_fourtaxaanalysis_four_dist_relabel e σ B]
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := core e he
    rcases port_identifiability_fourtaxaanalysis_four_treeOfClusters_cases (B.map
      e.symm.toEmbedding) (by rw [card_map, hB2])
      with h | h | h
    · rw [h, h1]
    · rw [h, h2]
    · rw [h, h3]
  · exfalso
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ relabelFamily e.symm (unroot σ.clusters) := by
      rw [← unroot_relabelFamily, ← SpeciesTree.relabel_clusters, he]
      exact port_identifiability_fourtaxaanalysis_four_mem_U4_one
    rw [mem_relabelFamily] at h01
    exact hσ _ h01 (by rw [card_map]; decide)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:302
ADR11.four_unrootedDist_of_mem”. -/
theorem four_unrootedDist_of_mem (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) {A : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    σ.unrootedDist id (treeOfClusters {A}) = 1 - 2 / 3 * exp (-σ.unrootedLength A) :=
  four_unrootedDist_of_mem_of_U4 hX σ hA hA2 fun e he =>
    (port_identifiability_fourtaxaanalysis_four_unrootedDist_U4_one _
      ((SpeciesTree.isBinary_relabel_iff σ e.symm).2 hσ) he).1

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:310
ADR11.four_unrootedDist_of_ne_of_isBinary”. -/
theorem four_unrootedDist_of_ne_of_isBinary (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) {A B : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2)
    (hB2 : #B = 2) (hBA : B ≠ A) (hBA' : B ≠ Aᶜ) :
    σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 * exp (-σ.unrootedLength A) :=
  four_unrootedDist_of_ne_of_U4 hX σ hA hA2 hB2 hBA hBA' fun e he =>
    (port_identifiability_fourtaxaanalysis_four_unrootedDist_U4_one _
      ((SpeciesTree.isBinary_relabel_iff σ e.symm).2 hσ) he).2

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:319
ADR11.four_exists_split_of_isBinary”. -/
lemma port_identifiability_fourtaxaanalysis_four_exists_split_of_isBinary (hX : Fintype.card X =
    4) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) : ∃ A ∈ unroot σ.clusters, #A = 2 := by
  obtain ⟨e, k, hk, he⟩ := exists_equiv_unroot_eq_U4 hX σ
  have hb := (SpeciesTree.isBinary_relabel_iff σ e.symm).2 hσ
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exfalso
    have hm := mem_rootings4 _ 0 (by decide) he
    simp only [rootings4, mem_insert, mem_singleton] at hm
    rcases hm with hc | hc | hc | hc | hc <;> exact
      port_identifiability_fourtaxaanalysis_four_not_isBinary_of_clusters hc (by decide) hb
  · refine ⟨({0, 1} : Finset (Fin 4)).map e.toEmbedding, ?_, by rw [card_map]; decide⟩
    rw [port_identifiability_fourtaxaanalysis_four_mem_unroot_relabel e σ, Finset.map_map,
      Function.Embedding.equiv_toEmbedding_trans_symm_toEmbedding,
      Finset.map_refl, he]
    exact port_identifiability_fourtaxaanalysis_four_mem_U4_one

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:337
ADR11.four_unrootedDist_eq_of_sameUnrootedMetricTree”. -/
theorem four_unrootedDist_eq_of_sameUnrootedMetricTree (hX : Fintype.card X = 4)
    {σ σ' : SpeciesTree X} (hσ : σ.IsBinary) (hσ' : σ'.IsBinary)
    (h : σ.SameUnrootedMetricTree σ') : σ.unrootedDist id = σ'.unrootedDist id := by
  obtain ⟨hU, hL⟩ := h
  have hcard : ∀ A : Finset X, #Aᶜ = 4 - #A := fun A => by rw [card_compl, hX]
  have hlen : ∀ A ∈ unroot σ.clusters, #A = 2 → σ.unrootedLength A = σ'.unrootedLength A :=
    fun A hA hA2 => hL A hA (by omega) (by
      rw [hcard]
      omega)
  obtain ⟨A, hA, hA2⟩ := port_identifiability_fourtaxaanalysis_four_exists_split_of_isBinary hX σ hσ
  refine four_unrootedDist_ext hX fun B hB2 => ?_
  by_cases hB : B ∈ unroot σ.clusters
  · rw [four_unrootedDist_of_mem hX σ hσ hB hB2,
      four_unrootedDist_of_mem hX σ' hσ' (hU ▸ hB) hB2, hlen B hB hB2]
  · have hne1 : B ≠ A := fun e => hB (e ▸ hA)
    have hne2 : B ≠ Aᶜ := fun e => hB (e ▸ compl_mem_unroot.2 hA)
    rw [four_unrootedDist_of_ne_of_isBinary hX σ hσ hA hA2 hB2 hne1 hne2,
      four_unrootedDist_of_ne_of_isBinary hX σ' hσ' (hU ▸ hA) hA2 hB2 hne1 hne2, hlen A hA hA2]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FourTaxaAnalysis.lean:358 ADR11.four_recovery”.
-/
theorem four_recovery (hX : Fintype.card X = 4) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    {A : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    (∀ B : Finset X, #B = 2 → B ≠ A → B ≠ Aᶜ →
        σ.unrootedDist id (treeOfClusters {B}) < σ.unrootedDist id (treeOfClusters {A})) ∧
      σ.unrootedLength A = -log (3 / 2 * (1 - σ.unrootedDist id (treeOfClusters {A}))) := by
  have h1 := four_unrootedDist_of_mem hX σ hσ hA hA2
  have hlt : exp (-σ.unrootedLength A) < 1 :=
    exp_lt_one_iff.2 (neg_lt_zero.2 (four_unrootedLength_pos σ hA))
  refine ⟨fun B hB2 hBA hBA' => ?_, ?_⟩
  · rw [four_unrootedDist_of_ne_of_isBinary hX σ hσ hA hA2 hB2 hBA hBA', h1]
    linarith
  · rw [h1, show 3 / 2 * (1 - (1 - 2 / 3 * exp (-σ.unrootedLength A))) =
      exp (-σ.unrootedLength A) by ring, log_exp, neg_neg]

end Rhone.ADR11
