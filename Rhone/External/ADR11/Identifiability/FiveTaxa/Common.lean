/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/FiveTaxa/Common.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.five_exp_bounds <- ADR11.five_exp_bounds,
    Rhone.ADR11.five_unrootedLength_mem <- ADR11.five_unrootedLength_mem,
    Rhone.ADR11.five_unrootedLength_compl_mem <- ADR11.five_unrootedLength_compl_mem,
    Rhone.ADR11.five_unrootedLength_both <- ADR11.five_unrootedLength_both,
    Rhone.ADR11.five_length_eq <- ADR11.five_length_eq, Rhone.ADR11.five_mem_of_mem_hierarchyOf <-
    ADR11.five_mem_of_mem_hierarchyOf, Rhone.ADR11.five_sameRootedMetricTree_of_lengths <-
    ADR11.five_sameRootedMetricTree_of_lengths
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Rootings.Statements
public import Rhone.External.ADR11.Trees.Classify

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:31 ADR11.five_exp_bounds”.
-/
theorem five_exp_bounds (τ : SpeciesTree X) {A : Finset X} (hA : A ∈ τ.clusters)
    (hAu : A ≠ univ) : 0 < exp (-τ.length A) ∧ exp (-τ.length A) < 1 :=
  ⟨exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (τ.length_pos A hA hAu))⟩

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:36
ADR11.five_unrootedLength_mem”. -/
theorem five_unrootedLength_mem (τ : SpeciesTree X) {S T : Finset X} (hST : Sᶜ = T)
    (hS : S ∈ τ.clusters) (hSu : S ≠ univ) (hT : T ∉ τ.clusters) :
    τ.unrootedLength S = τ.length S := by
  unfold SpeciesTree.unrootedLength
  rw [Finset.sum_eq_single_of_mem S (mem_filter.2 ⟨hS, hSu, Or.inl rfl⟩)]
  intro C hCf hCS
  obtain ⟨hC, -, hC'⟩ := mem_filter.1 hCf
  rcases hC' with rfl | rfl
  · exact absurd rfl hCS
  · exact absurd (hST ▸ hC) hT

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:48
ADR11.five_unrootedLength_compl_mem”. -/
theorem five_unrootedLength_compl_mem (τ : SpeciesTree X) {S T : Finset X} (hST : Sᶜ = T)
    (hT : T ∈ τ.clusters) (hTu : T ≠ univ) (hS : S ∉ τ.clusters) :
    τ.unrootedLength S = τ.length T := by
  unfold SpeciesTree.unrootedLength
  rw [Finset.sum_eq_single_of_mem T (mem_filter.2 ⟨hT, hTu, Or.inr hST.symm⟩)]
  intro C hCf hCT
  obtain ⟨hC, -, hC'⟩ := mem_filter.1 hCf
  rcases hC' with rfl | rfl
  · exact absurd hC hS
  · exact absurd hST hCT

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:61
ADR11.five_unrootedLength_both”. -/
theorem five_unrootedLength_both (τ : SpeciesTree X) {S T : Finset X} (hST : Sᶜ = T)
    (hS : S ∈ τ.clusters) (hSu : S ≠ univ) (hT : T ∈ τ.clusters) (hTu : T ≠ univ) :
    τ.unrootedLength S = τ.length S + τ.length T := by
  have hne : S ≠ T := by
    intro hST'
    obtain ⟨x, hx⟩ := τ.nonempty_of_mem S hS
    have hx' : x ∈ T := hST' ▸ hx
    rw [← hST, mem_compl] at hx'
    exact hx' hx
  unfold SpeciesTree.unrootedLength
  rw [← Finset.sum_pair hne]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [mem_filter, mem_insert, mem_singleton, hST]
  constructor
  · rintro ⟨-, -, hC⟩
    exact hC
  · rintro (rfl | rfl)
    · exact ⟨hS, hSu, Or.inl rfl⟩
    · exact ⟨hT, hTu, Or.inr rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:84 ADR11.five_length_eq”.
-/
theorem five_length_eq {x y A B v : ℝ} {n : ℕ} (hn : n ≠ 0) (hA : A ≠ 0)
    (hx : v = A * exp (-x) ^ n + B) (hy : v = A * exp (-y) ^ n + B) : x = y := by
  have h1 : exp (-x) ^ n = exp (-y) ^ n := mul_left_cancel₀ hA (by linarith)
  have h2 := Real.exp_injective ((pow_left_inj₀ (exp_pos _).le (exp_pos _).le hn).1 h1)
  linarith

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:91
ADR11.five_mem_of_mem_hierarchyOf”. -/
theorem five_mem_of_mem_hierarchyOf {C : Finset (Finset X)} {A : Finset X}
    (hA : A ∈ hierarchyOf C) (h2 : 2 ≤ #A) (hu : A ≠ univ) : A ∈ C := by
  unfold hierarchyOf at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact absurd rfl hu
  rcases mem_union.1 hA with hA | hA
  · exact hA
  obtain ⟨x, -, rfl⟩ := mem_image.1 hA
  simp at h2

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/FiveTaxa/Common.lean:103
ADR11.five_sameRootedMetricTree_of_lengths”. -/
theorem five_sameRootedMetricTree_of_lengths {τ τ' : SpeciesTree X} {C : Finset (Finset X)}
    (h : τ.clusters = hierarchyOf C) (h' : τ'.clusters = hierarchyOf C)
    (hl : ∀ A ∈ C, τ.length A = τ'.length A) : τ.SameRootedMetricTree τ' :=
  ⟨h.trans h'.symm, fun A hA h2 hu => hl A (five_mem_of_mem_hierarchyOf (h ▸ hA) h2 hu)⟩

end Rhone.ADR11
