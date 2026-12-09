/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary/Proposition11.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.proposition11_proposition8 <- ADR11.proposition11_proposition8,
    Rhone.ADR11.proposition11_proposition7 <- ADR11.proposition11_proposition7,
    Rhone.ADR11.proposition11_theorem9_four <- ADR11.proposition11_theorem9_four,
    Rhone.ADR11.proposition11_corollary6 <- ADR11.proposition11_corollary6,
    Rhone.ADR11.proposition11_proposition3 <- ADR11.proposition11_proposition3,
    Rhone.ADR11.proposition11_theorem9 <- ADR11.proposition11_theorem9,
    Rhone.ADR11.proposition11_corollary10 <- ADR11.proposition11_corollary10
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Nonbinary.FiveTaxa
public import Rhone.External.ADR11.Nonbinary.FourTaxa
public import Rhone.External.ADR11.Nonbinary.Theorem9
public import Rhone.External.ADR11.Identifiability.Proposition3
public import Rhone.External.ADR11.Identifiability.Unrooted

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:40 ADR11.proposition11_proposition8”.
-/
theorem proposition11_proposition8 (hX : Fintype.card X = 5) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameRootedMetricTree σ' :=
  appC_sameRootedMetricTree hX σ σ' h

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:47 ADR11.proposition11_proposition7”.
-/
theorem proposition11_proposition7 (hX : Fintype.card X = 5) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.clusters = σ'.clusters :=
  (proposition11_proposition8 hX σ σ' h).1

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:52 ADR11.proposition11_theorem9_four”.
-/
theorem proposition11_theorem9_four (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) :
    σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' :=
  unrootedDist_eq_iff_four hX σ σ'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:58 ADR11.proposition11_corollary6”.
-/
theorem proposition11_corollary6 (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameUnrootedMetricTree σ' :=
  sameUnrootedMetricTree_of_unrootedDist_eq σ σ' h

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:64 ADR11.proposition11_proposition3”.
-/
theorem proposition11_proposition3 (hX : Fintype.card X = 4) :
    (∀ σ σ' : SpeciesTree X, σ.unrootedDist id = σ'.unrootedDist id →
        σ.SameUnrootedMetricTree σ') ∧
      ∃ σ σ' : SpeciesTree X, σ.unrootedDist id = σ'.unrootedDist id ∧
        ¬ σ.SameRootedMetricTree σ' := by
  refine ⟨fun σ σ' h => (proposition11_theorem9_four hX σ σ').1 h, ?_⟩
  obtain ⟨τ, τ', -, -, hd, hn⟩ := f1_exists_sameUnrootedDist_not_sameRooted_four
  let e : Fin 4 ≃ X := (Fintype.equivFinOfCardEq hX).symm
  exact ⟨τ.relabel e, τ'.relabel e, (SpeciesTree.unrootedDist_relabel_eq_iff τ τ' e).2 hd,
    fun hs => hn ((SpeciesTree.sameRootedMetricTree_relabel_iff τ τ' e).1 hs)⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:80 ADR11.proposition11_theorem9”.
-/
theorem proposition11_theorem9 (hX : 5 ≤ Fintype.card X) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameRootedMetricTree σ' :=
  rl_nb_theorem9 hX σ σ' h fun _ _ hS5 hd => proposition11_proposition8 (by simpa using hS5) _ _ hd

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/Proposition11.lean:85 ADR11.proposition11_corollary10”. -/
theorem proposition11_corollary10 (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x)
    (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨
      (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y))
    (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X) =
      σ'.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X)) :
    σ.SameRootedMetricTree σ' ∧ ∀ x, 2 ≤ ℓ x → σ.length {x} = σ'.length {x} :=
  c10_nb_corollary10 (fun hY τ τ' hd => proposition11_proposition8 hY τ τ' hd) ℓ hℓ hcond σ σ' h

end Rhone.ADR11
