/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Computation/Caterpillar5.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.Computation.cat5Shape <- ADR11.Computation.cat5Shape,
    Rhone.ADR11.Computation.cat5Shape_wfB <- ADR11.Computation.cat5Shape_wfB,
    Rhone.ADR11.Computation.decC_cat5 <- ADR11.Computation.decC_cat5,
    Rhone.ADR11.Computation.rootedDist_cat5_example1 <-
    ADR11.Computation.rootedDist_cat5_example1, Rhone.ADR11.Computation.rootedDist_cat5_example2
    <- ADR11.Computation.rootedDist_cat5_example2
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

/-- Source: vu_le2026_adr11, “ADR11/Computation/Caterpillar5.lean:24 ADR11.Computation.cat5Shape”.
-/
def cat5Shape : PTree :=
  .node 31 [.node 15 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .leaf 3], .leaf 4]

/--
Source: vu_le2026_adr11, “ADR11/Computation/Caterpillar5.lean:27 ADR11.Computation.cat5Shape_wfB”.
-/
theorem cat5Shape_wfB : cat5Shape.wfB 5 caterpillar5 = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/Caterpillar5.lean:29 ADR11.Computation.decC_cat5”.
-/
theorem decC_cat5 : decC 5 3 = {0, 1} ∧ decC 5 7 = {0, 1, 2} ∧ decC 5 15 = {0, 1, 2, 3} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Computation/Caterpillar5.lean:33
ADR11.Computation.rootedDist_cat5_example1”. -/
theorem rootedDist_cat5_example1 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    σ.rootedDist id (hierarchyOf {{1, 4}, {0, 1, 4}, {0, 1, 2, 4}}) =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
        exp (-σ.length {0, 1, 2, 3}) ^ 6 / 180 := by
  rw [rootedDist_eq_evalPoly σ hσ cat5Shape cat5Shape_wfB rfl
    (g := [1, 2, 4, 8, 16, 18, 19, 23, 31]) (by decide +kernel)
    (P := [(1 / 180, [(3, 1), (7, 3), (15, 6)])]) (by decide +kernel)]
  obtain ⟨h3, h7, h15⟩ := decC_cat5
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3, h7, h15]
  push_cast
  ring

/-- Source: vu_le2026_adr11, “ADR11/Computation/Caterpillar5.lean:46
ADR11.Computation.rootedDist_cat5_example2”. -/
theorem rootedDist_cat5_example2 (σ : SpeciesTree (Fin 5)) (hσ : σ.clusters = caterpillar5) :
    σ.rootedDist id (hierarchyOf {{1, 4}, {0, 1, 4}, {2, 3}}) =
      exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
          exp (-σ.length {0, 1, 2, 3}) ^ 3 / 54 -
        exp (-σ.length {0, 1}) * exp (-σ.length {0, 1, 2}) ^ 3 *
          exp (-σ.length {0, 1, 2, 3}) ^ 6 / 540 := by
  rw [rootedDist_eq_evalPoly σ hσ cat5Shape cat5Shape_wfB rfl
    (g := [1, 2, 4, 8, 16, 18, 19, 12, 31]) (by decide +kernel)
    (P := [(1 / 54, [(3, 1), (7, 3), (15, 3)]), (-1 / 540, [(3, 1), (7, 3), (15, 6)])])
    (by decide +kernel)]
  obtain ⟨h3, h7, h15⟩ := decC_cat5
  simp only [evalPoly_cons, evalPoly_nil, monoVal_cons, monoVal_nil, h3, h7, h15]
  push_cast
  ring

end Rhone.ADR11.Computation
