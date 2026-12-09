/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FourTaxa.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.fourTaxa_card_shapes <- ADR11.fourTaxa_card_shapes,
    Rhone.ADR11.fourTaxa_balanced <- ADR11.fourTaxa_balanced, Rhone.ADR11.fourTaxa_caterpillar <-
    ADR11.fourTaxa_caterpillar, Rhone.ADR11.fourTaxa_sameDistribution <-
    ADR11.fourTaxa_sameDistribution
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.SmallTrees
public import Rhone.External.ADR11.Computation.FourTaxa
public import Rhone.External.ADR11.Introduction.Counts
public import Rhone.External.ADR11.Rootings.Support

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical in
/-- Source: vu_le2026_adr11, “ADR11/FourTaxa.lean:41 ADR11.fourTaxa_card_shapes”. -/
theorem fourTaxa_card_shapes :
    #{G : Finset (Finset (Fin 4)) | IsBinaryHierarchy G} = 15 ∧
    #{G : Finset (Finset (Fin 4)) | IsBinaryHierarchy G ∧
        ∃ A ∈ G, ∃ B ∈ G, #A = 2 ∧ #B = 2 ∧ A ≠ B} = 3 ∧
    #{G : Finset (Finset (Fin 4)) | IsBinaryHierarchy G ∧
        ∃ A ∈ G, ∃ B ∈ G, #A = 2 ∧ #B = 3 ∧ A ⊆ B} = 12 := by
  have hB : ∀ l ∈ root_binEnum 3 15, root_binHierB 4 l = true := by decide +kernel
  have hE : ∀ G : Finset (Finset (Fin 4)),
      IsBinaryHierarchy G ↔ G ∈ ((root_binEnum 3 15).map (Computation.decF 4)).toFinset := by
    intro G
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨hu, -, hne, hlam⟩, hbin⟩
      exact root_binEnum_complete_univ ⟨hu, fun A _ => subset_univ A, hne, hlam, hbin⟩
    · rintro ⟨l, hl, rfl⟩
      exact root_isBinHier_of_binHierB (hB l hl)
  refine ⟨?_, ?_, ?_⟩
  · rw [section1_card_rooted 4 (by norm_num)]
    rfl
  · calc #{G : Finset (Finset (Fin 4)) | IsBinaryHierarchy G ∧
            ∃ A ∈ G, ∃ B ∈ G, #A = 2 ∧ #B = 2 ∧ A ≠ B}
        = #(((root_binEnum 3 15).map (Computation.decF 4)).toFinset.filter
            fun G => ∃ A ∈ G, ∃ B ∈ G, #A = 2 ∧ #B = 2 ∧ A ≠ B) := by
          congr 1
          ext G
          simp only [mem_filter, mem_univ, true_and, hE]
      _ = 3 := by decide +kernel
  · calc #{G : Finset (Finset (Fin 4)) | IsBinaryHierarchy G ∧
            ∃ A ∈ G, ∃ B ∈ G, #A = 2 ∧ #B = 3 ∧ A ⊆ B}
        = #(((root_binEnum 3 15).map (Computation.decF 4)).toFinset.filter
            fun G => ∃ A ∈ G, ∃ B ∈ G, #A = 2 ∧ #B = 3 ∧ A ⊆ B) := by
          congr 1
          ext G
          simp only [mem_filter, mem_univ, true_and, hE]
      _ = 12 := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/FourTaxa.lean:80 ADR11.fourTaxa_balanced”. -/
theorem fourTaxa_balanced (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = balanced4) :
    σ.unrootedDist id (treeOfClusters {{0, 1}}) =
        1 - 2 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3})) ∧
    σ.unrootedDist id (treeOfClusters {{0, 2}}) =
        1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3})) ∧
    σ.unrootedDist id (treeOfClusters {{0, 3}}) =
        1 / 3 * exp (-(σ.length {0, 1} + σ.length {2, 3})) := by
  have h := Computation.unrootedDist_bal4 σ hσ
  refine ⟨?_, ?_, ?_⟩
  · rw [h, Computation.ite3_eq_first]
  · rw [h, Computation.ite3_eq_second _ _ _ _ Computation.quartet_ne_01_02]
  · rw [h, Computation.ite3_eq_third _ _ _ Computation.quartet_ne_01_03
      Computation.quartet_ne_02_03]

/-- Source: vu_le2026_adr11, “ADR11/FourTaxa.lean:96 ADR11.fourTaxa_caterpillar”. -/
theorem fourTaxa_caterpillar (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = caterpillar4) :
    σ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 - 2 / 3 * exp (-σ.length {0, 1}) ∧
    σ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * exp (-σ.length {0, 1}) ∧
    σ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * exp (-σ.length {0, 1}) := by
  have h := Computation.unrootedDist_cat4_0123 σ hσ
  refine ⟨?_, ?_, ?_⟩
  · rw [h, Computation.ite3_eq_first]
  · rw [h, Computation.ite3_eq_second _ _ _ _ Computation.quartet_ne_01_02]
  · rw [h, Computation.ite3_eq_third _ _ _ Computation.quartet_ne_01_03
      Computation.quartet_ne_02_03]

/-- Source: vu_le2026_adr11, “ADR11/FourTaxa.lean:111 ADR11.fourTaxa_sameDistribution”. -/
theorem fourTaxa_sameDistribution (σ₁ σ₂ σ₃ σ₄ σ₅ : SpeciesTree (Fin 4))
    (h₁ : σ₁.clusters = hierarchyOf {{0, 1}, {0, 1, 2}})
    (h₂ : σ₂.clusters = hierarchyOf {{0, 1}, {0, 1, 3}})
    (h₃ : σ₃.clusters = hierarchyOf {{2, 3}, {0, 2, 3}})
    (h₄ : σ₄.clusters = hierarchyOf {{2, 3}, {1, 2, 3}})
    (h₅ : σ₅.clusters = hierarchyOf {{0, 1}, {2, 3}})
    (hx₂ : σ₂.length {0, 1} = σ₁.length {0, 1}) (hx₃ : σ₃.length {2, 3} = σ₁.length {0, 1})
    (hx₄ : σ₄.length {2, 3} = σ₁.length {0, 1})
    (hx₅ : σ₅.length {0, 1} + σ₅.length {2, 3} = σ₁.length {0, 1}) :
    σ₂.unrootedDist id = σ₁.unrootedDist id ∧ σ₃.unrootedDist id = σ₁.unrootedDist id ∧
      σ₄.unrootedDist id = σ₁.unrootedDist id ∧ σ₅.unrootedDist id = σ₁.unrootedDist id := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext U
  · rw [Computation.unrootedDist_cat4_0132 σ₂ h₂ U, Computation.unrootedDist_cat4_0123 σ₁ h₁ U,
      hx₂]
  · rw [Computation.unrootedDist_cat4_2301 σ₃ h₃ U, Computation.unrootedDist_cat4_0123 σ₁ h₁ U,
      hx₃]
  · rw [Computation.unrootedDist_cat4_2310 σ₄ h₄ U, Computation.unrootedDist_cat4_0123 σ₁ h₁ U,
      hx₄]
  · rw [Computation.unrootedDist_bal4 σ₅ h₅ U, Computation.unrootedDist_cat4_0123 σ₁ h₁ U, hx₅]

end Rhone.ADR11
