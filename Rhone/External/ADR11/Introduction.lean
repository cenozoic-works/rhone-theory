/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Introduction.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.equation1 <- ADR11.equation1, Rhone.ADR11.equation1_iff <-
    ADR11.equation1_iff, Rhone.ADR11.introduction_tripleLength <- ADR11.introduction_tripleLength
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.SmallTrees
public import Rhone.External.ADR11.Computation.ThreeTaxa

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Introduction.lean:29 ADR11.equation1”. -/
theorem equation1 (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = clusters3) :
    σ.rootedDist id (rootedTree3 {0, 1}) = 1 - 2 / 3 * exp (-σ.length {0, 1}) ∧
    σ.rootedDist id (rootedTree3 {0, 2}) = 1 / 3 * exp (-σ.length {0, 1}) ∧
    σ.rootedDist id (rootedTree3 {1, 2}) = 1 / 3 * exp (-σ.length {0, 1}) ∧
    σ.rootedDist id (rootedTree3 {0, 2}) - σ.rootedDist id (rootedTree3 {1, 2}) = 0 ∧
    σ.rootedDist id (rootedTree3 {0, 1}) > σ.rootedDist id (rootedTree3 {0, 2}) := by
  have h := Computation.rootedDist_three_01 σ hσ
  have h₁ : σ.rootedDist id (rootedTree3 {0, 1}) = 1 - 2 / 3 * exp (-σ.length {0, 1}) := by
    rw [h, Computation.ite3_eq_first]
  have h₂ : σ.rootedDist id (rootedTree3 {0, 2}) = 1 / 3 * exp (-σ.length {0, 1}) := by
    rw [h, Computation.ite3_eq_second _ _ _ _ Computation.rootedTree3_ne_01_02]
  have h₃ : σ.rootedDist id (rootedTree3 {1, 2}) = 1 / 3 * exp (-σ.length {0, 1}) := by
    rw [h, Computation.ite3_eq_third _ _ _ Computation.rootedTree3_ne_01_12
      Computation.rootedTree3_ne_02_12]
  have hX : exp (-σ.length {0, 1}) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact σ.length_pos {0, 1} (by rw [hσ]; decide) (by decide)
  refine ⟨h₁, h₂, h₃, by rw [h₂, h₃, sub_self], ?_⟩
  rw [h₁, h₂]
  linarith

/-- Source: vu_le2026_adr11, “ADR11/Introduction.lean:52 ADR11.equation1_iff”. -/
theorem equation1_iff (σ : SpeciesTree (Fin 3)) (hσ : σ.IsBinary) :
    σ.rootedDist id (rootedTree3 {0, 2}) - σ.rootedDist id (rootedTree3 {1, 2}) = 0 ↔
      σ.clusters = clusters3 := by
  refine ⟨fun h => ?_, fun hc => (equation1 σ hc).2.2.2.1⟩
  rcases Computation.clusters_eq_of_isBinary_three σ hσ with hc | hc | hc
  · exact hc
  · exfalso
    have hd := Computation.rootedDist_three_02 σ hc
    rw [hd, hd, Computation.ite3_eq_second _ _ _ _ Computation.rootedTree3_ne_01_02,
      Computation.ite3_eq_third _ _ _ Computation.rootedTree3_ne_01_12
        Computation.rootedTree3_ne_02_12] at h
    have hX : exp (-σ.length {0, 2}) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]
      exact σ.length_pos {0, 2} (by rw [hc]; decide) (by decide)
    linarith
  · exfalso
    have hd := Computation.rootedDist_three_12 σ hc
    rw [hd, hd, Computation.ite3_eq_second _ _ _ _ Computation.rootedTree3_ne_01_02,
      Computation.ite3_eq_third _ _ _ Computation.rootedTree3_ne_01_12
        Computation.rootedTree3_ne_02_12] at h
    have hX : exp (-σ.length {1, 2}) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]
      exact σ.length_pos {1, 2} (by rw [hc]; decide) (by decide)
    linarith

/-- Source: vu_le2026_adr11, “ADR11/Introduction.lean:79 ADR11.introduction_tripleLength”. -/
theorem introduction_tripleLength (σ : SpeciesTree (Fin 3)) (hσ : σ.clusters = clusters3) :
    σ.length {0, 1} = -log (3 / 2 * (1 - σ.rootedDist id (rootedTree3 {0, 1}))) := by
  rw [(equation1 σ hσ).1]
  have h : 3 / 2 * (1 - (1 - 2 / 3 * exp (-σ.length {0, 1}))) = exp (-σ.length {0, 1}) := by
    ring
  rw [h, Real.log_exp, neg_neg]

end Rhone.ADR11
