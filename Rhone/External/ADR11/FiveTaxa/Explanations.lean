/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FiveTaxa/Explanations.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.ex_unrootedOutcome_relabelFamily <-
    ADR11.ex_unrootedOutcome_relabelFamily, Rhone.ADR11.ex_unrootedOutcome_eq_zero <-
    ADR11.ex_unrootedOutcome_eq_zero, Rhone.ADR11.ex_exists_of_enteringDist_ne_zero <-
    ADR11.ex_exists_of_enteringDist_ne_zero, Rhone.ADR11.ex_T5_cherry_subset <-
    ADR11.ex_T5_cherry_subset, Rhone.ADR11.ex_T5_noSide <- ADR11.ex_T5_noSide,
    Rhone.ADR11.ex_unrootedDist_eq_of_symmetry <- ADR11.ex_unrootedDist_eq_of_symmetry,
    Rhone.ADR11.ex_u_eq_of_perm <- ADR11.ex_u_eq_of_perm, Rhone.ADR11.ex_unrootedDist_aboveRoot <-
    ADR11.ex_unrootedDist_aboveRoot, Rhone.ADR11.ex_u_aboveRoot <- ADR11.ex_u_aboveRoot,
    Rhone.ADR11.ex_u_eq_aboveRoot <- ADR11.ex_u_eq_aboveRoot, Rhone.ADR11.ex_unrootedDist_nearRoot
    <- ADR11.ex_unrootedDist_nearRoot, Rhone.ADR11.ex_unrootedDist_eq_nearRoot <-
    ADR11.ex_unrootedDist_eq_nearRoot, Rhone.ADR11.ex_u_eq_nearRoot <- ADR11.ex_u_eq_nearRoot,
    Rhone.ADR11.ex_lemma5_T5 <- ADR11.ex_lemma5_T5
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.FiveTaxa.Lemma4
public import Rhone.External.ADR11.Model
public import Rhone.External.ADR11.Identifiability.Lemma5
public import Rhone.External.ADR11.Identifiability.FourTaxaAnalysis
public import Rhone.External.ADR11.Computation.FiveTaxa

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:62
ADR11.ex_unrootedOutcome_relabelFamily”. -/
theorem ex_unrootedOutcome_relabelFamily {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M]
    [DecidableEq M] (e : L ≃ M) (F T : Finset (Finset L)) :
    unrootedOutcome (relabelFamily e F) (relabelFamily e T) = unrootedOutcome F T := by
  unfold unrootedOutcome
  rw [← (relabelFamilyEquiv e).sum_comp]
  refine sum_congr rfl fun G _ => ?_
  rw [relabelFamilyEquiv_apply, unroot_relabelFamily, kingmanAbsorption_relabelFamily]
  exact if_congr (relabelFamily_injective e).eq_iff rfl rfl

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:73 ADR11.ex_unrootedOutcome_eq_zero”.
-/
theorem ex_unrootedOutcome_eq_zero {L : Type*} [Fintype L] [DecidableEq L]
    {F T : Finset (Finset L)} (hF : IsForest F) {C : Finset L} (hC : C ∈ F) (hCu : C ≠ univ)
    (hCT : C ∉ T) : unrootedOutcome F T = 0 := by
  unfold unrootedOutcome
  refine sum_eq_zero fun G _ => ?_
  split_ifs with hG
  · by_contra hne
    have hK : populationKernel (X := L) (fun _ => (0 : ℝ)) univ F G ≠ 0 := by
      rwa [populationKernel, ite_eq_left rfl]
    obtain ⟨-, hFG, -⟩ := populationKernel_support hF hK
    exact hCT (hG ▸ absorb_mem_unroot.2 (Or.inl ⟨hFG hC, hCu⟩))
  · rfl

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:89
ADR11.ex_exists_of_enteringDist_ne_zero”. -/
theorem ex_exists_of_enteringDist_ne_zero {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) {A : Finset X} {F : Finset (Finset X)}
    (hF : enteringDist H len id A F ≠ 0) (hne : F ≠ sampledForest id A) :
    ∃ C ∈ F, 2 ≤ #C ∧ ∃ B ∈ H, B ⊂ A ∧ C ⊆ B := by
  obtain ⟨hFf, hSF, -⟩ := enteringDist_support hH len id hF
  obtain ⟨C, hCF, hCS⟩ : ∃ C ∈ F, C ∉ sampledForest id A := by
    by_contra h
    push Not at h
    exact hne (Subset.antisymm h hSF)
  unfold enteringDist at hF
  obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hF
  split_ifs at hf with hfF
  swap
  · exact absurd rfl hf
  have hCF' := hCF
  rw [← hfF] at hCF'
  rcases mem_union.1 hCF' with hC | hC
  · obtain ⟨B, -, hCB⟩ := mem_sup.1 hC
    have hB := mem_childClusters.1 B.2
    obtain ⟨-, -, hlin⟩ :=
      forestDist_support hH len id hB.1 (prod_ne_zero_iff.1 hf B (mem_univ _))
    have hCsub : C ⊆ (B : Finset X) := by
      intro x hx
      have hx' : x ∈ lineages (f B) := mem_lineages.2 ⟨C, hCB, hx⟩
      rw [hlin, mem_filter] at hx'
      exact hx'.2
    refine ⟨C, hCF, ?_, B, hB.1, hB.2.1, hCsub⟩
    obtain ⟨x, hx⟩ := hFf.1 C hCF
    by_contra h2
    have hC1 : C = {x} :=
      eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => card_le_one.1 (by omega) y hy x hx⟩
    apply hCS
    rw [hC1, singleton_mem_sampledForest]
    exact hB.2.1.subset (hCsub hx)
  · exact absurd hC hCS

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:129 ADR11.ex_T5_cherry_subset”. -/
theorem ex_T5_cherry_subset :
    ∀ i ∈ Icc 1 15, ∀ A ∈ T5 i, 2 ≤ #A → ∃ P ∈ T5 i, #P = 2 ∧ P ⊆ A := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:136 ADR11.ex_T5_noSide”. -/
theorem ex_T5_noSide {i : ℕ} (hi : i ∈ Icc 1 15) {B : Finset (Fin 5)}
    (h : ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B) : ∀ A ∈ T5 i, A ⊆ B → #A ≤ 1 := by
  intro A hA hAB
  by_contra h2
  obtain ⟨P, hP, hP2, hPA⟩ := ex_T5_cherry_subset i hi A hA (by omega)
  exact h P hP hP2 (hPA.trans hAB)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:148
ADR11.ex_unrootedDist_eq_of_symmetry”. -/
theorem ex_unrootedDist_eq_of_symmetry (σ : SpeciesTree X) (π : Equiv.Perm X)
    (hπ : (σ.relabel π).SameRootedMetricTree σ) (T : Finset (Finset X)) :
    σ.unrootedDist id (relabelFamily π T) = σ.unrootedDist id T := by
  rw [← σ.unrootedDist_relabel π T]
  unfold SpeciesTree.unrootedDist
  rw [rootedDist_eq_of_sameRootedMetricTree hπ]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:158 ADR11.ex_u_eq_of_perm”. -/
theorem ex_u_eq_of_perm (σ : SpeciesTree (Fin 5)) {H : Finset (Finset (Fin 5))}
    (hσ : σ.clusters = H) (π : Equiv.Perm (Fin 5)) (hH : relabelFamily π H = H)
    (hfix : ∀ A ∈ H, 2 ≤ #A → A ≠ univ → A.map π.symm.toEmbedding = A) {i j : ℕ}
    (hij : relabelFamily π (T5 i) = T5 j) : u σ i = u σ j := by
  have hsym : (σ.relabel π).SameRootedMetricTree σ := by
    refine ⟨by rw [SpeciesTree.relabel_clusters, hσ, hH], fun A hA hA2 hAu => ?_⟩
    rw [SpeciesTree.relabel_clusters, hσ, hH] at hA
    rw [SpeciesTree.relabel_length, hfix A hA hA2 hAu]
  unfold u
  rw [← hij, ex_unrootedDist_eq_of_symmetry σ π hsym]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:176 ADR11.ex_unrootedDist_aboveRoot”.
-/
theorem ex_unrootedDist_aboveRoot (σ : SpeciesTree X) {T : Finset (Finset X)}
    (hT : ∀ B ∈ σ.clusters, B ≠ univ → ∀ A ∈ T, A ⊆ B → #A ≤ 1) :
    σ.unrootedDist id T = enteringDist σ.clusters σ.length id univ (sampledForest id univ) *
      unrootedOutcome (sampledForest id univ) T := by
  rw [σ.unrootedDist_eq_unrootedDistOf, unrootedDistOf_eq_sum_entering]
  refine Fintype.sum_eq_single _ fun F hF => ?_
  by_cases hE : enteringDist σ.clusters σ.length id univ F = 0
  · rw [hE, zero_mul]
  obtain ⟨C, hCF, hC2, B, hB, hBu, hCB⟩ :=
    ex_exists_of_enteringDist_ne_zero σ.isHierarchy σ.length hE hF
  have hFf := (enteringDist_support σ.isHierarchy σ.length id hE).1
  have hCu : C ≠ univ := by
    rintro rfl
    exact hBu.ne (univ_subset_iff.1 hCB)
  have hCT : C ∉ T := fun h => absurd (hT B hB hBu.ne C h hCB) (by omega)
  rw [ex_unrootedOutcome_eq_zero hFf hCF hCu hCT, mul_zero]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:198 ADR11.ex_u_aboveRoot”. -/
theorem ex_u_aboveRoot (σ : SpeciesTree (Fin 5)) {i : ℕ} (hi : i ∈ Icc 1 15)
    (hT : ∀ B ∈ σ.clusters, B ≠ univ → ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B) :
    u σ i = enteringDist σ.clusters σ.length id univ (singletonForest 5) * (1 / 15) := by
  have hS : sampledForest (id : Fin 5 → Fin 5) univ = singletonForest 5 := by
    rw [sampledForest_id]
    rfl
  rw [u, ex_unrootedDist_aboveRoot σ fun B hB hBu => ex_T5_noSide hi (hT B hB hBu), hS]
  congr 1
  exact lemma4 i hi

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:211 ADR11.ex_u_eq_aboveRoot”. -/
theorem ex_u_eq_aboveRoot (σ : SpeciesTree (Fin 5)) {i j : ℕ} (hi : i ∈ Icc 1 15)
    (hj : j ∈ Icc 1 15) (hTi : ∀ B ∈ σ.clusters, B ≠ univ → ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B)
    (hTj : ∀ B ∈ σ.clusters, B ≠ univ → ∀ P ∈ T5 j, #P = 2 → ¬ P ⊆ B) : u σ i = u σ j := by
  rw [ex_u_aboveRoot σ hi hTi, ex_u_aboveRoot σ hj hTj]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:225 ADR11.ex_unrootedDist_nearRoot”.
-/
theorem ex_unrootedDist_nearRoot (σ : SpeciesTree X) {N : Finset X} {o : X}
    (hch : childClusters σ.clusters univ = {N, {o}}) (hNo : N ≠ {o}) {T : Finset (Finset X)}
    (hT : ∀ B ∈ σ.clusters, B ⊂ N → ∀ A ∈ T, A ⊆ B → #A ≤ 1) :
    σ.unrootedDist id T = enteringDist σ.clusters σ.length id N (sampledForest id N) *
      ∑ F, kingmanTransition (σ.length N) (sampledForest id N) F *
        unrootedOutcome (F ∪ sampledForest id univ) T := by
  have hH := σ.isHierarchy
  have hNu : N ≠ univ := by
    have hN : N ∈ childClusters σ.clusters univ := by
      rw [hch]
      exact mem_insert_self _ _
    exact (mem_childClusters.1 hN).2.1.ne
  have hroot : ∀ G, forestDist σ.clusters σ.length id univ G =
      ∑ F, forestDist σ.clusters σ.length id N F *
        kingmanAbsorption (F ∪ sampledForest id univ) G := by
    intro G
    rw [forestDist_of_childClusters_eq_pair hch hNo]
    refine sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_eq_single {{o}} fun F₂ hF₂ => by
      rw [forestDist_id_singleton hH, ite_eq_right hF₂, mul_zero, zero_mul]]
    rw [forestDist_id_singleton hH, ite_eq_left rfl, mul_one, populationKernel, ite_eq_left rfl,
      union_assoc, union_eq_right.2 (singleton_subset_iff.2
        (singleton_mem_sampledForest.2 (mem_univ o)))]
  have hN : ∀ F, forestDist σ.clusters σ.length id N F =
      ∑ F', enteringDist σ.clusters σ.length id N F' * kingmanTransition (σ.length N) F' F := by
    intro F
    rw [forestDist_eq_sum_entering]
    simp only [populationKernel, ite_eq_right hNu]
  have hu : σ.unrootedDist id T = ∑ F, forestDist σ.clusters σ.length id N F *
      unrootedOutcome (F ∪ sampledForest id univ) T := by
    unfold SpeciesTree.unrootedDist SpeciesTree.rootedDist unrootedOutcome
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [hroot]
    split_ifs <;> simp
  have hzero : ∀ F' ≠ sampledForest id N, ∑ F, enteringDist σ.clusters σ.length id N F' *
      kingmanTransition (σ.length N) F' F * unrootedOutcome (F ∪ sampledForest id univ) T = 0 := by
    intro F' hF'
    by_cases hE : enteringDist σ.clusters σ.length id N F' = 0
    · simp [hE]
    obtain ⟨C, hCF, hC2, B, hB, hBN, hCB⟩ := ex_exists_of_enteringDist_ne_zero hH σ.length hE hF'
    have hF'f := (enteringDist_support hH σ.length id hE).1
    have hCu : C ≠ univ := by
      rintro rfl
      exact hNu (univ_subset_iff.1 (hCB.trans hBN.subset))
    have hCT : C ∉ T := fun h => absurd (hT B hB hBN C h hCB) (by omega)
    refine sum_eq_zero fun F _ => ?_
    by_cases hK : kingmanTransition (σ.length N) F' F = 0
    · rw [hK, mul_zero, zero_mul]
    obtain ⟨hFf, hF'F, -⟩ := kingmanTransition_support hF'f hK
    have hFS : IsForest (F ∪ sampledForest id univ) := hFf.union_image_singleton _
    rw [ex_unrootedOutcome_eq_zero hFS (mem_union_left _ (hF'F hCF)) hCu hCT, mul_zero]
  rw [hu]
  simp_rw [hN, sum_mul]
  rw [sum_comm, Fintype.sum_eq_single _ hzero, mul_sum]
  exact sum_congr rfl fun F _ => mul_assoc _ _ _

/--
Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:292 ADR11.ex_unrootedDist_eq_nearRoot”.
-/
theorem ex_unrootedDist_eq_nearRoot (σ : SpeciesTree X) {o : X}
    (hch : childClusters σ.clusters univ = {{o}ᶜ, {o}}) (π : Equiv.Perm X) (hπ : π o = o)
    {T T' : Finset (Finset X)} (hTT' : relabelFamily π T = T')
    (hT : ∀ B ∈ σ.clusters, B ⊂ {o}ᶜ → ∀ A ∈ T, A ⊆ B → #A ≤ 1)
    (hT' : ∀ B ∈ σ.clusters, B ⊂ {o}ᶜ → ∀ A ∈ T', A ⊆ B → #A ≤ 1) :
    σ.unrootedDist id T = σ.unrootedDist id T' := by
  have hNo : ({o}ᶜ : Finset X) ≠ {o} := fun h => by
    have h' : o ∈ ({o}ᶜ : Finset X) := by
      rw [h]
      exact mem_singleton_self o
    exact (mem_compl.1 h') (mem_singleton_self o)
  rw [ex_unrootedDist_nearRoot σ hch hNo hT, ex_unrootedDist_nearRoot σ hch hNo hT']
  congr 1
  have hmap : ({o}ᶜ : Finset X).map π.toEmbedding = {o}ᶜ := by
    ext x
    rw [mem_map_equiv, mem_compl, mem_compl, mem_singleton, mem_singleton, Equiv.symm_apply_eq, hπ]
  have hπN : relabelFamily π (sampledForest id ({o}ᶜ : Finset X)) = sampledForest id {o}ᶜ := by
    rw [← sampledForest_relabel π π (s := id) (s' := id) (fun _ => rfl), hmap]
  have hπS : relabelFamily π (sampledForest id (univ : Finset X)) = sampledForest id univ := by
    rw [← sampledForest_relabel π π (s := id) (s' := id) (fun _ => rfl), map_univ_equiv]
  refine Fintype.sum_equiv (relabelFamilyEquiv π) _ _ fun F => ?_
  rw [relabelFamilyEquiv_apply]
  congr 1
  · conv_rhs => rw [← hπN]
    exact (kingmanTransition_relabelFamily π _ _ _).symm
  · rw [← hTT', ← ex_unrootedOutcome_relabelFamily π (F ∪ sampledForest id univ) T,
      relabelFamily_union, hπS]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:326 ADR11.ex_u_eq_nearRoot”. -/
theorem ex_u_eq_nearRoot (σ : SpeciesTree (Fin 5)) {o : Fin 5}
    (hch : childClusters σ.clusters univ = {{o}ᶜ, {o}}) (π : Equiv.Perm (Fin 5)) (hπ : π o = o)
    {i j : ℕ} (hi : i ∈ Icc 1 15) (hj : j ∈ Icc 1 15) (hij : relabelFamily π (T5 i) = T5 j)
    (hTi : ∀ B ∈ σ.clusters, B ⊂ {o}ᶜ → ∀ P ∈ T5 i, #P = 2 → ¬ P ⊆ B)
    (hTj : ∀ B ∈ σ.clusters, B ⊂ {o}ᶜ → ∀ P ∈ T5 j, #P = 2 → ¬ P ⊆ B) : u σ i = u σ j :=
  ex_unrootedDist_eq_nearRoot σ hch π hπ hij (fun B hB hBN => ex_T5_noSide hi (hTi B hB hBN))
    fun B hB hBN => ex_T5_noSide hj (hTj B hB hBN)

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Explanations.lean:338 ADR11.ex_lemma5_T5”. -/
theorem ex_lemma5_T5 (σ : SpeciesTree (Fin 5)) (S : Finset (Fin 5)) (hS : S.Nonempty)
    (T' : Finset (Finset S)) :
    (σ.restrict S hS).unrootedDist id T' =
      ∑ i ∈ Icc 1 15, if restrictSplits S (T5 i) = T' then u σ i else 0 := by
  have hz : ∀ T ∈ (univ : Finset (Finset (Finset (Fin 5)))), T ∉ (Icc 1 15).image T5 →
      (if restrictSplits S T = T' then σ.unrootedDist id T else 0) = 0 := by
    intro T _ hT
    rw [unrootedDist_eq_zero_five σ T fun i hi h => hT (mem_image.2 ⟨i, hi, h.symm⟩), ite_self]
  rw [lemma5 σ S hS T', ← sum_subset (subset_univ ((Icc 1 15).image T5)) hz,
    sum_image fun i hi j hj h => Computation.T5_inj hi hj h]
  rfl

end Rhone.ADR11
