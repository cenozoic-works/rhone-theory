/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/FiveTaxa/Basic.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.linearInvariants <- ADR11.linearInvariants, Rhone.ADR11.ue <- ADR11.ue
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.SmallTrees

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Basic.lean:23 ADR11.linearInvariants”. -/
def linearInvariants (H : Finset (Finset (Fin 5))) : Submodule ℝ (Fin 15 → ℝ) where
  carrier := {c | ∀ σ : SpeciesTree (Fin 5), σ.clusters = H → ∑ i, c i * uVec σ i = 0}
  add_mem' := by
    intro a b ha hb σ hσ
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha σ hσ, hb σ hσ, add_zero]
  zero_mem' := by
    intro σ _
    simp
  smul_mem' := by
    intro r c hc σ hσ
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc σ hσ, mul_zero]

/-- Source: vu_le2026_adr11, “ADR11/FiveTaxa/Basic.lean:36 ADR11.ue”. -/
def ue (i : ℕ) : Fin 15 → ℝ := fun k => if k.val + 1 = i then 1 else 0

end Rhone.ADR11
