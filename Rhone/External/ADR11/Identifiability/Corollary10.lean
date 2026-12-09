/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Identifiability/Corollary10.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.c10_card_filter_sigma_fst <- ADR11.c10_card_filter_sigma_fst,
    Rhone.ADR11.c10_keepTwo <- ADR11.c10_keepTwo, Rhone.ADR11.c10_five_le_card <-
    ADR11.c10_five_le_card, Rhone.ADR11.c10_of_theorem9 <- ADR11.c10_of_theorem9,
    Rhone.ADR11.corollary10 <- ADR11.corollary10
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.MSC.MultiSample
public import Rhone.External.ADR11.Identifiability.Theorem9

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset

universe u

section General

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Corollary10.lean:47
ADR11.c10_card_filter_sigma_fst”. -/
theorem c10_card_filter_sigma_fst (n : X → ℕ) (x : X) :
    #(univ.filter fun p : (Σ y, Fin (n y)) => p.1 = x) = n x := by
  have : (univ.filter fun p : (Σ y, Fin (n y)) => p.1 = x) =
      (univ : Finset (Fin (n x))).map ⟨Sigma.mk x, sigma_mk_injective⟩ := by
    ext ⟨y, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      exact (Sigma.mk.inj_iff.1 hj).1.symm
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Corollary10.lean:61 ADR11.c10_keepTwo”. -/
def c10_keepTwo (ℓ : X → ℕ) : (Σ x, Fin (min (ℓ x) 2)) ↪ (Σ x, Fin (ℓ x)) where
  toFun p := ⟨p.1, Fin.castLE (min_le_left _ _) p.2⟩
  inj' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Fin.castLE_inj] at h
    rw [h]

set_option linter.unusedDecidableInType false in
/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Corollary10.lean:72 ADR11.c10_five_le_card”. -/
theorem c10_five_le_card (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x)
    (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨
      (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y)) :
    5 ≤ Fintype.card (Σ x, Fin (min (ℓ x) 2)) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hone : ∀ x, 1 ≤ min (ℓ x) 2 := fun x => le_min (hℓ x) (by norm_num)
  rcases hcond with ⟨h4, x, hx⟩ | ⟨h3, x, y, hxy, hx, hy⟩
  · have hx2 : min (ℓ x) 2 = 2 := min_eq_right hx
    calc 5 ≤ ∑ z ∈ univ.erase x, 1 + 2 := by
            rw [sum_const, card_erase_of_mem (mem_univ x), card_univ, smul_eq_mul, mul_one]
            omega
      _ ≤ ∑ z ∈ univ.erase x, min (ℓ z) 2 + min (ℓ x) 2 := by
            rw [hx2]; exact Nat.add_le_add_right (sum_le_sum fun z _ => hone z) 2
      _ = ∑ z, min (ℓ z) 2 := sum_erase_add _ _ (mem_univ x)
  · have hx2 : min (ℓ x) 2 = 2 := min_eq_right hx
    have hy2 : min (ℓ y) 2 = 2 := min_eq_right hy
    have hyx : y ∈ univ.erase x := mem_erase.2 ⟨hxy.symm, mem_univ y⟩
    calc 5 ≤ ∑ z ∈ (univ.erase x).erase y, 1 + 2 + 2 := by
            rw [sum_const, card_erase_of_mem hyx, card_erase_of_mem (mem_univ x), card_univ,
              smul_eq_mul, mul_one]
            omega
      _ ≤ ∑ z ∈ (univ.erase x).erase y, min (ℓ z) 2 + min (ℓ y) 2 + min (ℓ x) 2 := by
            rw [hx2, hy2]
            exact Nat.add_le_add_right (Nat.add_le_add_right (sum_le_sum fun z _ => hone z) 2) 2
      _ = ∑ z, min (ℓ z) 2 := by
            rw [sum_erase_add _ _ hyx, sum_erase_add _ _ (mem_univ x)]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Corollary10.lean:106 ADR11.c10_of_theorem9”. -/
theorem c10_of_theorem9 {P : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y], SpeciesTree Y → Prop}
    (hP : ∀ {L : Type u} [Fintype L] [DecidableEq L] (τ : SpeciesTree X) (s : L → X)
      (hs : Function.Surjective s), (∀ x, #(univ.filter fun l => s l = x) ≤ 2) → P τ →
        P (τ.extend s hs))
    (thm9 : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y], 5 ≤ Fintype.card Y →
      ∀ τ τ' : SpeciesTree Y, P τ → P τ' → τ.unrootedDist id = τ'.unrootedDist id →
        τ.SameRootedMetricTree τ')
    (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x)
    (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨
      (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y))
    (σ σ' : SpeciesTree X) (hσ : P σ) (hσ' : P σ')
    (h : σ.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X) =
      σ'.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X)) :
    σ.SameRootedMetricTree σ' ∧ ∀ x, 2 ≤ ℓ x → σ.length {x} = σ'.length {x} := by
  set s' : (Σ x, Fin (min (ℓ x) 2)) → X := Sigma.fst
  have hcomp : (Sigma.fst : (Σ x, Fin (ℓ x)) → X) ∘ c10_keepTwo ℓ = s' := rfl
  have h' : σ.unrootedDist s' = σ'.unrootedDist s' := by
    funext T'
    rw [← hcomp, σ.unrootedDist_comp_embedding, σ'.unrootedDist_comp_embedding, h]
  have hsurj : Function.Surjective s' := fun x =>
    ⟨⟨x, ⟨0, lt_min (hℓ x) (by norm_num)⟩⟩, rfl⟩
  have hfib : ∀ x, #(univ.filter fun l => s' l = x) = min (ℓ x) 2 :=
    c10_card_filter_sigma_fst (fun y => min (ℓ y) 2)
  have h2 : ∀ x, #(univ.filter fun l => s' l = x) ≤ 2 := fun x => by
    rw [hfib]
    exact min_le_right _ _
  have hext : (σ.extend s' hsurj).unrootedDist id = (σ'.extend s' hsurj).unrootedDist id := by
    have e1 : ∀ τ : SpeciesTree X, (τ.extend s' hsurj).unrootedDist id = τ.unrootedDist s' := by
      intro τ
      funext T
      unfold SpeciesTree.unrootedDist
      simp_rw [← τ.rootedDist_extend hsurj h2]
    rw [e1, e1, h']
  have hsame := thm9 (c10_five_le_card ℓ hℓ hcond) _ _ (hP σ s' hsurj h2 hσ)
    (hP σ' s' hsurj h2 hσ') hext
  have hcardX : 2 ≤ Fintype.card X := by
    rcases hcond with ⟨h4, -⟩ | ⟨h3, -⟩ <;> omega
  obtain ⟨hc, hlen⟩ := SpeciesTree.sameRootedMetricTree_of_extend hcardX σ σ' hsurj hsame
  refine ⟨hc, fun x hx => hlen x ?_⟩
  rw [hfib, min_eq_right hx]

end General

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Source: vu_le2026_adr11, “ADR11/Identifiability/Corollary10.lean:164 ADR11.corollary10”. -/
theorem corollary10 (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x)
    (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨
      (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y))
    (σ σ' : SpeciesTree X) (hσ : σ.IsBinary) (hσ' : σ'.IsBinary)
    (h : σ.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X) =
      σ'.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X)) :
    σ.SameRootedMetricTree σ' ∧ ∀ x, 2 ≤ ℓ x → σ.length {x} = σ'.length {x} :=
  c10_of_theorem9 (P := fun τ => τ.IsBinary)
    (fun _ _ hs h2 hτ => SpeciesTree.extend_isBinary hτ hs h2)
    (fun hY τ τ' hτ hτ' hd => theorem9 hY τ τ' hτ hτ' hd) ℓ hℓ hcond σ σ' hσ hσ' h

end Rhone.ADR11
