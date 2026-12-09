/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Computation/ThreeTaxa.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.Computation.tripleCode <- ADR11.Computation.tripleCode,
    Rhone.ADR11.Computation.decF_tripleCode_3 <- ADR11.Computation.decF_tripleCode_3,
    Rhone.ADR11.Computation.decF_tripleCode_5 <- ADR11.Computation.decF_tripleCode_5,
    Rhone.ADR11.Computation.decF_tripleCode_6 <- ADR11.Computation.decF_tripleCode_6,
    Rhone.ADR11.Computation.rootedTree3_ne_01_02 <- ADR11.Computation.rootedTree3_ne_01_02,
    Rhone.ADR11.Computation.rootedTree3_ne_01_12 <- ADR11.Computation.rootedTree3_ne_01_12,
    Rhone.ADR11.Computation.rootedTree3_ne_02_12 <- ADR11.Computation.rootedTree3_ne_02_12,
    Rhone.ADR11.Computation.rootedDist_eq_triples <- ADR11.Computation.rootedDist_eq_triples,
    Rhone.ADR11.Computation.rootedDist_three_01 <- ADR11.Computation.rootedDist_three_01,
    Rhone.ADR11.Computation.rootedDist_three_02 <- ADR11.Computation.rootedDist_three_02,
    Rhone.ADR11.Computation.rootedDist_three_12 <- ADR11.Computation.rootedDist_three_12,
    Rhone.ADR11.Computation.rootedDist_three_star <- ADR11.Computation.rootedDist_three_star,
    Rhone.ADR11.Computation.clusters_eq_of_isBinary_three <-
    ADR11.Computation.clusters_eq_of_isBinary_three
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Computation.Toolkit

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11.Computation

open Finset Real

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:25 ADR11.Computation.tripleCode”. -/
def tripleCode (a : ℕ) : List ℕ := [1, 2, 4, a, 7]

/--
Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:27 ADR11.Computation.decF_tripleCode_3”.
-/
theorem decF_tripleCode_3 : decF 3 (tripleCode 3) = rootedTree3 {0, 1} := by decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:29 ADR11.Computation.decF_tripleCode_5”.
-/
theorem decF_tripleCode_5 : decF 3 (tripleCode 5) = rootedTree3 {0, 2} := by decide +kernel

/--
Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:31 ADR11.Computation.decF_tripleCode_6”.
-/
theorem decF_tripleCode_6 : decF 3 (tripleCode 6) = rootedTree3 {1, 2} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:33
ADR11.Computation.rootedTree3_ne_01_02”. -/
theorem rootedTree3_ne_01_02 : rootedTree3 {0, 1} ≠ rootedTree3 {0, 2} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:35
ADR11.Computation.rootedTree3_ne_01_12”. -/
theorem rootedTree3_ne_01_12 : rootedTree3 {0, 1} ≠ rootedTree3 {1, 2} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:37
ADR11.Computation.rootedTree3_ne_02_12”. -/
theorem rootedTree3_ne_02_12 : rootedTree3 {0, 2} ≠ rootedTree3 {1, 2} := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:41
ADR11.Computation.rootedDist_eq_triples”. -/
theorem rootedDist_eq_triples (σ : SpeciesTree (Fin 3)) {H : Finset (Finset (Fin 3))}
    (hσ : σ.clusters = H) (T : PTree) (hwf : T.wfB 3 H = true) (htop : T.code = 7)
    {P₁ P₂ P₃ : List (ℚ × List (ℕ × ℕ))}
    (hc : certAllB 3 (T.rootedL 3 3 id)
      [(tripleCode 3, P₁), (tripleCode 5, P₂), (tripleCode 6, P₃)] = true)
    (G : Finset (Finset (Fin 3))) :
    σ.rootedDist id G =
      if G = rootedTree3 {0, 1} then evalPoly σ.length P₁
      else if G = rootedTree3 {0, 2} then evalPoly σ.length P₂
      else if G = rootedTree3 {1, 2} then evalPoly σ.length P₃ else 0 :=
  rootedDist_eq_ite3 σ hσ T hwf htop hc decF_tripleCode_3 decF_tripleCode_5 decF_tripleCode_6
    rootedTree3_ne_01_02 rootedTree3_ne_01_12 rootedTree3_ne_02_12 G

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:55
ADR11.Computation.rootedDist_three_01”. -/
theorem rootedDist_three_01 (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = hierarchyOf {{0, 1}})
    (G : Finset (Finset (Fin 3))) :
    σ.rootedDist id G =
      if G = rootedTree3 {0, 1} then 1 - 2 / 3 * exp (-σ.length {0, 1})
      else if G = rootedTree3 {0, 2} then 1 / 3 * exp (-σ.length {0, 1})
      else if G = rootedTree3 {1, 2} then 1 / 3 * exp (-σ.length {0, 1}) else 0 := by
  rw [rootedDist_eq_triples σ hσ (.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2])
    (by decide +kernel) rfl (P₁ := [(1, []), (-2 / 3, [(3, 1)])]) (P₂ := [(1 / 3, [(3, 1)])])
    (P₃ := [(1 / 3, [(3, 1)])]) (by decide +kernel)]
  have h : decC 3 3 = {0, 1} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:70
ADR11.Computation.rootedDist_three_02”. -/
theorem rootedDist_three_02 (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = hierarchyOf {{0, 2}})
    (G : Finset (Finset (Fin 3))) :
    σ.rootedDist id G =
      if G = rootedTree3 {0, 1} then 1 / 3 * exp (-σ.length {0, 2})
      else if G = rootedTree3 {0, 2} then 1 - 2 / 3 * exp (-σ.length {0, 2})
      else if G = rootedTree3 {1, 2} then 1 / 3 * exp (-σ.length {0, 2}) else 0 := by
  rw [rootedDist_eq_triples σ hσ (.node 7 [.node 5 [.leaf 0, .leaf 2], .leaf 1])
    (by decide +kernel) rfl (P₁ := [(1 / 3, [(5, 1)])]) (P₂ := [(1, []), (-2 / 3, [(5, 1)])])
    (P₃ := [(1 / 3, [(5, 1)])]) (by decide +kernel)]
  have h : decC 3 5 = {0, 2} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:85
ADR11.Computation.rootedDist_three_12”. -/
theorem rootedDist_three_12 (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = hierarchyOf {{1, 2}})
    (G : Finset (Finset (Fin 3))) :
    σ.rootedDist id G =
      if G = rootedTree3 {0, 1} then 1 / 3 * exp (-σ.length {1, 2})
      else if G = rootedTree3 {0, 2} then 1 / 3 * exp (-σ.length {1, 2})
      else if G = rootedTree3 {1, 2} then 1 - 2 / 3 * exp (-σ.length {1, 2}) else 0 := by
  rw [rootedDist_eq_triples σ hσ (.node 7 [.node 6 [.leaf 1, .leaf 2], .leaf 0])
    (by decide +kernel) rfl (P₁ := [(1 / 3, [(6, 1)])]) (P₂ := [(1 / 3, [(6, 1)])])
    (P₃ := [(1, []), (-2 / 3, [(6, 1)])]) (by decide +kernel)]
  have h : decC 3 6 = {1, 2} := by decide +kernel
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:100
ADR11.Computation.rootedDist_three_star”. -/
theorem rootedDist_three_star (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = hierarchyOf ∅)
    (G : Finset (Finset (Fin 3))) :
    σ.rootedDist id G =
      if G = rootedTree3 {0, 1} then 1 / 3 else if G = rootedTree3 {0, 2} then 1 / 3
      else if G = rootedTree3 {1, 2} then 1 / 3 else 0 := by
  rw [rootedDist_eq_triples σ hσ (.node 7 [.leaf 0, .leaf 1, .leaf 2])
    (by decide +kernel) rfl (P₁ := [(1 / 3, [])]) (P₂ := [(1 / 3, [])])
    (P₃ := [(1 / 3, [])]) (by decide +kernel)]
  simp only [evalPoly_cons, evalPoly_nil, monoVal_nil]
  push_cast
  split_ifs <;> ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/ThreeTaxa.lean:114
ADR11.Computation.clusters_eq_of_isBinary_three”. -/
theorem clusters_eq_of_isBinary_three (σ : SpeciesTree (Fin 3)) (hσ : σ.IsBinary) :
    σ.clusters = hierarchyOf {{0, 1}} ∨ σ.clusters = hierarchyOf {{0, 2}} ∨
      σ.clusters = hierarchyOf {{1, 2}} := by
  obtain ⟨B, hB, C, hC, hBC, hU⟩ := hσ univ σ.univ_mem (by decide +kernel)
  have key₁ : ∀ B C : Finset (Fin 3), B.Nonempty → C.Nonempty → Disjoint B C → B ∪ C = univ →
      #B = 2 ∨ #C = 2 := by decide +kernel
  obtain ⟨D, hD, hD2⟩ : ∃ D ∈ σ.clusters, #D = 2 := by
    rcases key₁ B C (σ.nonempty_of_mem B hB) (σ.nonempty_of_mem C hC) hBC hU with h | h
    exacts [⟨B, hB, h⟩, ⟨C, hC, h⟩]
  have key₂ : ∀ D A : Finset (Fin 3), #D = 2 → A.Nonempty → (A ⊆ D ∨ D ⊆ A ∨ Disjoint A D) →
      A ∈ hierarchyOf {D} := by decide +kernel
  have hH : σ.clusters = hierarchyOf {D} := by
    ext A
    constructor
    · intro hA
      exact key₂ D A hD2 (σ.nonempty_of_mem A hA) (σ.laminar A hA D hD)
    · intro hA
      simp only [hierarchyOf, mem_insert, mem_union, mem_singleton, mem_image, mem_univ,
        true_and] at hA
      rcases hA with rfl | rfl | ⟨x, rfl⟩
      · exact σ.univ_mem
      · exact hD
      · exact σ.singleton_mem x
  have key₃ : ∀ D : Finset (Fin 3), #D = 2 → D = {0, 1} ∨ D = {0, 2} ∨ D = {1, 2} := by
    decide +kernel
  rcases key₃ D hD2 with rfl | rfl | rfl
  exacts [Or.inl hH, Or.inr (Or.inl hH), Or.inr (Or.inr hH)]

end Rhone.ADR11.Computation
