/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/Corollary6.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.corollary6 <- ADR11.corollary6
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Identifiability.Proposition3
public import Rhone.External.ADR11.Identifiability.Lemma5
public import Rhone.External.ADR11.Identifiability.Quartets

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Corollary6.lean:37 ADR11.corollary6”. -/
theorem corollary6 (σ σ' : SpeciesTree X) (hσ : σ.IsBinary) (hσ' : σ'.IsBinary)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameUnrootedMetricTree σ' :=
  SpeciesTree.sameUnrootedMetricTree_of_restrict σ σ' fun Q hQ hQ4 =>
    (proposition3 (by simpa using hQ4)).1 (σ.restrict Q hQ) (σ'.restrict Q hQ)
      (SpeciesTree.restrict_isBinary hσ Q hQ) (SpeciesTree.restrict_isBinary hσ' Q hQ)
      (unrootedDist_restrict_eq h Q hQ)

end Rhone.ADR11
