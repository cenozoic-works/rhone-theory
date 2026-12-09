/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/Proposition8.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.proposition7 <- ADR11.proposition7, Rhone.ADR11.equation7 <-
    ADR11.equation7, Rhone.ADR11.equation8 <- ADR11.equation8, Rhone.ADR11.equation9 <-
    ADR11.equation9, Rhone.ADR11.p78_length_eq_of_not_root <- ADR11.p78_length_eq_of_not_root,
    Rhone.ADR11.p78_length_eq_of_sibling <- ADR11.p78_length_eq_of_sibling,
    Rhone.ADR11.proposition8 <- ADR11.proposition8
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Identifiability.Corollary6
public import Rhone.External.ADR11.Identifiability.FiveTaxa.Binary
public import Rhone.External.ADR11.Identifiability.FiveTaxa.Common

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:40 ADR11.proposition7”. -/
theorem proposition7 (hX : Fintype.card X = 5) (σ σ' : SpeciesTree X) (hσ : σ.IsBinary)
    (hσ' : σ'.IsBinary) (h : σ.unrootedDist id = σ'.unrootedDist id) :
    σ.clusters = σ'.clusters := by
  have hψ : unroot σ.clusters = unroot σ'.clusters := (corollary6 σ σ' hσ hσ' h).1
  obtain ⟨e, he⟩ := exists_equiv_unroot_eq_U5_two_of_isBinary hX σ hσ
  have he' : unroot (σ'.relabel e.symm).clusters = U5 2 := by
    rw [SpeciesTree.relabel_clusters, unroot_relabelFamily, ← hψ, ← unroot_relabelFamily]
    exact he
  have hR := mem_binaryRootings5 _ ((σ.isBinary_relabel_iff e.symm).2 hσ) he
  have hR' := mem_binaryRootings5 _ ((σ'.isBinary_relabel_iff e.symm).2 hσ') he'
  have hd := (SpeciesTree.unrootedDist_relabel_eq_iff σ σ' e.symm).2 h
  refine relabelFamily_injective e.symm ?_
  change (σ.relabel e.symm).clusters = (σ'.relabel e.symm).clusters
  generalize σ.relabel e.symm = τ at hR hd ⊢
  generalize σ'.relabel e.symm = τ' at hR' hd ⊢
  have hL := cls_leastClass_congr hd
  have hS := cls_secondClass_congr hd
  rcases p78_shapes hR with hc | hb | hp <;> rcases p78_shapes hR' with hc' | hb' | hp'
  · exact p78_caterpillar_eq hc hc' hS (cls_u_congr hd)
  · exact absurd (p78_card_caterpillar hc).2 (by rw [hS, (p78_card_balanced hb').2]; decide)
  · exact absurd (p78_card_caterpillar hc).1 (by rw [hL, p78_card_pseudocaterpillar hp']; decide)
  · exact absurd (p78_card_balanced hb).2 (by rw [hS, (p78_card_caterpillar hc').2]; decide)
  · exact p78_balanced_eq hb hb' hL
  · exact absurd (p78_card_balanced hb).1 (by rw [hL, p78_card_pseudocaterpillar hp']; decide)
  · exact absurd (p78_card_pseudocaterpillar hp) (by rw [hL, (p78_card_caterpillar hc').1]; decide)
  · exact absurd (p78_card_pseudocaterpillar hp) (by rw [hL, (p78_card_balanced hb').1]; decide)
  · rw [hp, hp']

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:86 ADR11.equation7”. -/
theorem equation7 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = balanced5) :
    exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) * exp (-σ.length {3, 4}) =
        6 * u σ 5 + 9 * u σ 7 ∧
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 * exp (-σ.length {3, 4}) =
        15 * u σ 7 ∧
      σ.length {0, 1, 2} = 1 / 2 * log ((2 * u σ 5 + 3 * u σ 7) / (5 * u σ 7)) ∧
      1 < (2 * u σ 5 + 3 * u σ 7) / (5 * u σ 7) := by
  obtain ⟨-, -, -, -, -, h5, -, -, -, h7, -⟩ := equation11 σ hσ
  obtain ⟨-, -, hY, hY1, -, -⟩ := tables_bal_bounds σ hσ
  have hn : 2 * u σ 5 + 3 * u σ 7 =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) * exp (-σ.length {3, 4}) / 3 * 1 := by
    rw [h5, h7]; ring
  have hd : 5 * u σ 7 =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) * exp (-σ.length {3, 4}) / 3 *
        exp (-σ.length {0, 1, 2}) ^ 2 := by
    rw [h7]; ring
  have r : (2 * u σ 5 + 3 * u σ 7) / (5 * u σ 7) = (exp (-σ.length {0, 1, 2}) ^ 2)⁻¹ := by
    rw [hn, hd, mul_div_mul_left _ _ (by positivity), one_div]
  refine ⟨by rw [h5, h7]; ring, by rw [h7]; ring, ?_, ?_⟩
  · rw [r, log_inv, log_pow, log_exp]
    push_cast
    ring
  · rw [r, one_lt_inv₀ (by positivity)]
    exact pow_lt_one₀ hY.le hY1 (by norm_num)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:116 ADR11.equation8”. -/
theorem equation8 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 =
        3 * (-u σ 2 + u σ 3 + 5 * u σ 7) ∧
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
          exp (-σ.length {0, 1, 2, 3}) ^ 6 = 15 * (u σ 2 - u σ 3 + u σ 7) ∧
      σ.length {0, 1, 2, 3} =
        1 / 6 * log ((-u σ 2 + u σ 3 + 5 * u σ 7) / (5 * u σ 2 - 5 * u σ 3 + 5 * u σ 7)) ∧
      1 < (-u σ 2 + u σ 3 + 5 * u σ 7) / (5 * u σ 2 - 5 * u σ 3 + 5 * u σ 7) := by
  obtain ⟨-, h2, h3, -, -, -, -, -, -, h7, -⟩ := equation12 σ hσ
  obtain ⟨-, -, -, -, hZ, hZ1⟩ := tables_cat_bounds σ hσ
  have hn : -u σ 2 + u σ 3 + 5 * u σ 7 =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 / 3 * 1 := by
    rw [h2, h3, h7]; ring
  have hd : 5 * u σ 2 - 5 * u σ 3 + 5 * u σ 7 =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 / 3 *
        exp (-σ.length {0, 1, 2, 3}) ^ 6 := by
    rw [h2, h3, h7]; ring
  have r : (-u σ 2 + u σ 3 + 5 * u σ 7) / (5 * u σ 2 - 5 * u σ 3 + 5 * u σ 7) =
      (exp (-σ.length {0, 1, 2, 3}) ^ 6)⁻¹ := by
    rw [hn, hd, mul_div_mul_left _ _ (by positivity), one_div]
  refine ⟨by rw [hn]; ring, by rw [h2, h3, h7]; ring, ?_, ?_⟩
  · rw [r, log_inv, log_pow, log_exp]
    push_cast
    ring
  · rw [r, one_lt_inv₀ (by positivity)]
    exact pow_lt_one₀ hZ.le hZ1 (by norm_num)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:147 ADR11.equation9”. -/
theorem equation9 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = pseudocaterpillar5) :
    exp (-σ.length {0, 1}) * exp (-σ.length {3, 4}) = 12 * u σ 5 + 3 * u σ 8 ∧
      exp (-σ.length {0, 1}) * exp (-σ.length {3, 4}) * exp (-σ.length {0, 1, 3, 4}) ^ 6 =
        30 * u σ 5 - 15 * u σ 8 ∧
      σ.length {0, 1, 3, 4} = 1 / 6 * log ((4 * u σ 5 + u σ 8) / (10 * u σ 5 - 5 * u σ 8)) ∧
      1 < (4 * u σ 5 + u σ 8) / (10 * u σ 5 - 5 * u σ 8) := by
  obtain ⟨-, -, -, -, -, h5, -, -, -, -, -, -, -, h8, -⟩ := equation13 σ hσ
  obtain ⟨-, -, -, -, hZ, hZ1⟩ := tables_pse_bounds σ hσ
  have hn : 4 * u σ 5 + u σ 8 = exp (-σ.length {0, 1}) * exp (-σ.length {3, 4}) / 3 * 1 := by
    rw [h5, h8]; ring
  have hd : 10 * u σ 5 - 5 * u σ 8 =
      exp (-σ.length {0, 1}) * exp (-σ.length {3, 4}) / 3 * exp (-σ.length {0, 1, 3, 4}) ^ 6 := by
    rw [h5, h8]; ring
  have r : (4 * u σ 5 + u σ 8) / (10 * u σ 5 - 5 * u σ 8) =
      (exp (-σ.length {0, 1, 3, 4}) ^ 6)⁻¹ := by
    rw [hn, hd, mul_div_mul_left _ _ (by positivity), one_div]
  refine ⟨by rw [h5, h8]; ring, by rw [h5, h8]; ring, ?_, ?_⟩
  · rw [r, log_inv, log_pow, log_exp]
    push_cast
    ring
  · rw [r, one_lt_inv₀ (by positivity)]
    exact pow_lt_one₀ hZ.le hZ1 (by norm_num)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:173
ADR11.p78_length_eq_of_not_root”. -/
theorem p78_length_eq_of_not_root {H : Finset (Finset (Fin 5))} {τ τ' : SpeciesTree (Fin 5)}
    (hτ : τ.clusters = H) (hτ' : τ'.clusters = H) (hU : τ.SameUnrootedMetricTree τ')
    {A B : Finset (Fin 5)}
    (hAB : Aᶜ = B ∧ A ∈ H ∧ A ≠ univ ∧ B ∉ H ∧ 2 ≤ #A ∧ 2 ≤ #B) :
    τ.length A = τ'.length A := by
  obtain ⟨hAB, hA, hAu, hB, h2, h2c⟩ := hAB
  rw [← five_unrootedLength_mem τ hAB (hτ ▸ hA) hAu (hτ ▸ hB),
    ← five_unrootedLength_mem τ' hAB (hτ' ▸ hA) hAu (hτ' ▸ hB)]
  exact hU.2 A (classify_mem_unroot.2 (Or.inl ⟨hτ ▸ hA, hAu⟩)) h2 (hAB ▸ h2c)

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:185
ADR11.p78_length_eq_of_sibling”. -/
theorem p78_length_eq_of_sibling {H : Finset (Finset (Fin 5))} {τ τ' : SpeciesTree (Fin 5)}
    (hτ : τ.clusters = H) (hτ' : τ'.clusters = H) (hU : τ.SameUnrootedMetricTree τ')
    {A B : Finset (Fin 5)}
    (hAB : Aᶜ = B ∧ A ∈ H ∧ A ≠ univ ∧ B ∈ H ∧ B ≠ univ ∧ 2 ≤ #A ∧ 2 ≤ #B)
    (hl : τ.length B = τ'.length B) : τ.length A = τ'.length A := by
  obtain ⟨hAB, hA, hAu, hB, hBu, h2, h2c⟩ := hAB
  have e := five_unrootedLength_both τ hAB (hτ ▸ hA) hAu (hτ ▸ hB) hBu
  have e' := five_unrootedLength_both τ' hAB (hτ' ▸ hA) hAu (hτ' ▸ hB) hBu
  have := hU.2 A (classify_mem_unroot.2 (Or.inl ⟨hτ ▸ hA, hAu⟩)) h2 (hAB ▸ h2c)
  linarith

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Proposition8.lean:197 ADR11.proposition8”. -/
theorem proposition8 (hX : Fintype.card X = 5) (σ σ' : SpeciesTree X) (hσ : σ.IsBinary)
    (hσ' : σ'.IsBinary) (h : σ.unrootedDist id = σ'.unrootedDist id) :
    σ.SameRootedMetricTree σ' := by
  have hψ := proposition7 hX σ σ' hσ hσ' h
  have hU := corollary6 σ σ' hσ hσ' h
  obtain ⟨e, he⟩ := p78_exists_relabel_rep hX σ hσ
  rw [← SpeciesTree.sameRootedMetricTree_relabel_iff σ σ' e]
  have hψ' : (σ'.relabel e).clusters = (σ.relabel e).clusters := by
    rw [SpeciesTree.relabel_clusters, SpeciesTree.relabel_clusters, hψ]
  have hU' := (SpeciesTree.sameUnrootedMetricTree_relabel_iff σ σ' e).2 hU
  have hu := cls_u_congr ((SpeciesTree.unrootedDist_relabel_eq_iff σ σ' e).2 h)
  generalize σ.relabel e = τ at he hψ' hU' hu ⊢
  generalize σ'.relabel e = τ' at hψ' hU' hu ⊢
  rcases he with hb | hc | hp
  · have hb' := hψ'.trans hb
    have hy : τ.length {0, 1, 2} = τ'.length {0, 1, 2} := by
      rw [(equation7 τ hb).2.2.1, (equation7 τ' hb').2.2.1, hu 5, hu 7]
    refine five_sameRootedMetricTree_of_lengths (C := {{0, 1}, {0, 1, 2}, {3, 4}}) hb hb' ?_
    simp only [mem_insert, mem_singleton]
    rintro A (rfl | rfl | rfl)
    · exact p78_length_eq_of_not_root hb hb' hU' (B := {2, 3, 4}) (by decide)
    · exact hy
    · exact p78_length_eq_of_sibling hb hb' hU' (B := {0, 1, 2}) (by decide) hy
  · have hc' := hψ'.trans hc
    refine five_sameRootedMetricTree_of_lengths (C := {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}}) hc hc' ?_
    simp only [mem_insert, mem_singleton]
    rintro A (rfl | rfl | rfl)
    · exact p78_length_eq_of_not_root hc hc' hU' (B := {2, 3, 4}) (by decide)
    · exact p78_length_eq_of_not_root hc hc' hU' (B := {3, 4}) (by decide)
    · rw [(equation8 τ hc).2.2.1, (equation8 τ' hc').2.2.1, hu 2, hu 3, hu 7]
  · have hp' := hψ'.trans hp
    refine five_sameRootedMetricTree_of_lengths (C := {{0, 1}, {3, 4}, {0, 1, 3, 4}}) hp hp' ?_
    simp only [mem_insert, mem_singleton]
    rintro A (rfl | rfl | rfl)
    · exact p78_length_eq_of_not_root hp hp' hU' (B := {2, 3, 4}) (by decide)
    · exact p78_length_eq_of_not_root hp hp' hU' (B := {0, 1, 2}) (by decide)
    · rw [(equation9 τ hp).2.2.1, (equation9 τ' hp').2.2.1, hu 5, hu 8]

end Rhone.ADR11
