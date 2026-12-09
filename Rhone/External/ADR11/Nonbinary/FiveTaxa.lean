/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary/FiveTaxa.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.appC_sameRootedMetricTree <- ADR11.appC_sameRootedMetricTree
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Nonbinary.FiveTaxa.StarOneSplit
public import Rhone.External.ADR11.Nonbinary.FiveTaxa.TwoSplits
public import Rhone.External.ADR11.Identifiability.Unrooted

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa.lean:39 ADR11.appC_sameRootedMetricTree”. -/
theorem appC_sameRootedMetricTree (hX : Fintype.card X = 5) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameRootedMetricTree σ' := by
  have hg : sh_groupOf σ.clusters = sh_groupOf σ'.clusters := sh_group_eq hX σ σ' h
  have hU := sameUnrootedMetricTree_of_unrootedDist_eq σ σ' h
  obtain ⟨e, k, hk, he⟩ := exists_equiv_unroot_eq_U5 hX σ
  have he' : unroot (σ'.relabel e.symm).clusters = U5 k := by
    rw [SpeciesTree.relabel_clusters, unroot_relabelFamily, ← hU.1, ← unroot_relabelFamily]
    exact he
  have hd := (SpeciesTree.unrootedDist_relabel_eq_iff σ σ' e.symm).2 h
  have hg' : sh_groupOf (σ.relabel e.symm).clusters = sh_groupOf (σ'.relabel e.symm).clusters := by
    rw [SpeciesTree.relabel_clusters, SpeciesTree.relabel_clusters, sh_groupOf_relabel,
      sh_groupOf_relabel]
    exact hg
  rw [← SpeciesTree.sameRootedMetricTree_relabel_iff σ σ' e.symm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact ac1_rootings_zero _ _ he he' hg' hd
  · exact ac1_rootings_one _ _ he he' hg' hd
  · exact ac2_rootings_two _ _ he he' hg' hd

end Rhone.ADR11
