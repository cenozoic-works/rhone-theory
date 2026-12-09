/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Counting two-pair witnesses to simultaneous occupied families -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Function

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

abbrev HeavyFamily (g : A → G) := {c : G // 2 ≤ Fintype.card {i : A // g i = c}}

abbrev TwoPairOccupancyWitness (g : A → G) :=
  {f : Fin 4 ↪ A // g (f 0) = g (f 1) ∧ g (f 2) = g (f 3) ∧ g (f 0) ≠ g (f 2)}

omit [Fintype G] in
private theorem heavyFamily_two_representatives (g : A → G) (c : HeavyFamily g) :
    ∃ i j : A, g i = c.val ∧ g j = c.val ∧ i ≠ j := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (show 1 < Fintype.card {i // g i = c.val} from
    c.property)
  exact ⟨i, j, i.property, j.property, fun he => hij (Subtype.ext he)⟩

private noncomputable def heavyRep (g : A → G) (c : HeavyFamily g) (b : Bool) : A :=
  if b then (heavyFamily_two_representatives g c).choose
    else (heavyFamily_two_representatives g c).choose_spec.choose

omit [Fintype G] in
private theorem heavyRep_family (g : A → G) (c : HeavyFamily g) (b : Bool) :
    g (heavyRep g c b) = c.val := by
  have h := (heavyFamily_two_representatives g c).choose_spec.choose_spec
  cases b
  · exact h.2.1
  · exact h.1

omit [Fintype G] in
private theorem heavyRep_ne_flip (g : A → G) (c : HeavyFamily g) (b : Bool) :
    heavyRep g c b ≠ heavyRep g c (!b) := by
  have h := (heavyFamily_two_representatives g c).choose_spec.choose_spec.2.2
  cases b
  · exact h.symm
  · exact h

omit [Fintype G] in
private theorem heavyRep_injective (g : A → G) :
    Injective (fun p : HeavyFamily g × Bool => heavyRep g p.1 p.2) := by
  rintro ⟨c, b⟩ ⟨d, b'⟩ h
  change heavyRep g c b = heavyRep g d b' at h
  have he : g (heavyRep g c b) = g (heavyRep g d b') := congrArg g h
  rw [heavyRep_family g c b, heavyRep_family g d b'] at he
  have he' : c = d := Subtype.ext he
  subst d
  have hbb : b = b' := by
    cases b <;> cases b' <;> first | rfl | exact ((heavyRep_ne_flip g c _) h).elim
  exact Prod.ext rfl hbb

private noncomputable def twoFamilyTuple (g : A → G) (c d : HeavyFamily g) (b b' : Bool) :
    Fin 4 → A :=
  ![heavyRep g c b, heavyRep g c (!b), heavyRep g d b', heavyRep g d (!b')]

omit [Fintype G] in
private theorem twoFamilyTuple_injective (g : A → G) {c d : HeavyFamily g} (hcd : c ≠ d)
    (b b' : Bool) : Injective (twoFamilyTuple g c d b b') := by
  have hd (u v : Bool) : heavyRep g c u ≠ heavyRep g d v :=
    fun h =>
      have he : (c, u) = (d, v) := heavyRep_injective g (by exact h)
      hcd (congrArg Prod.fst he)
  have hd' (u v : Bool) : heavyRep g d v ≠ heavyRep g c u := (hd u v).symm
  have h₁ := heavyRep_ne_flip g c b
  have h₂ := heavyRep_ne_flip g d b'
  have h₁' := h₁.symm
  have h₂' := h₂.symm
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hd _ _ (by simpa [twoFamilyTuple] using h)).elim
    | exact (hd' _ _ (by simpa [twoFamilyTuple] using h)).elim
    | exact (h₁ (by simpa [twoFamilyTuple] using h)).elim
    | exact (h₁' (by simpa [twoFamilyTuple] using h)).elim
    | exact (h₂ (by simpa [twoFamilyTuple] using h)).elim
    | exact (h₂' (by simpa [twoFamilyTuple] using h)).elim

theorem heavyFamily_pair_count_le_twoPairOccupancyWitness (g : A → G) :
    4 * (Fintype.card (HeavyFamily g) * Fintype.card (HeavyFamily g) -
      Fintype.card (HeavyFamily g)) ≤ Fintype.card (TwoPairOccupancyWitness g) := by
  classical
  let P := ((univ : Finset (HeavyFamily g)).offDiag : Finset (HeavyFamily g × HeavyFamily g))
  let f (p : P × (Bool × Bool)) : TwoPairOccupancyWitness g := by
    let c := p.1.val.1
    let d := p.1.val.2
    have hcd : c ≠ d := (mem_offDiag.1 p.1.property).2.2
    refine ⟨⟨twoFamilyTuple g c d p.2.1 p.2.2, twoFamilyTuple_injective g hcd _ _⟩, ?_⟩
    have hv : c.val ≠ d.val := fun h => hcd (Subtype.ext h)
    change g (heavyRep g c p.2.1) = g (heavyRep g c (!p.2.1)) ∧
      g (heavyRep g d p.2.2) = g (heavyRep g d (!p.2.2)) ∧
      g (heavyRep g c p.2.1) ≠ g (heavyRep g d p.2.2)
    simp only [heavyRep_family, true_and]
    exact hv
  have hf : Injective f := by
    rintro ⟨p, b, b'⟩ ⟨q, e, e'⟩ h
    have h₀ : heavyRep g p.val.1 b = heavyRep g q.val.1 e :=
      by simpa [f, twoFamilyTuple] using congrArg (fun w : TwoPairOccupancyWitness g => w.val 0) h
    have h₂ : heavyRep g p.val.2 b' = heavyRep g q.val.2 e' :=
      by simpa [f, twoFamilyTuple] using congrArg (fun w : TwoPairOccupancyWitness g => w.val 2) h
    have hp : (p.val.1, b) = (q.val.1, e) := heavyRep_injective g (by exact h₀)
    have hq : (p.val.2, b') = (q.val.2, e') := heavyRep_injective g (by exact h₂)
    have hp₁ : p.val.1 = q.val.1 := congrArg (fun x : HeavyFamily g × Bool => x.1) hp
    have hq₁ : p.val.2 = q.val.2 := congrArg (fun x : HeavyFamily g × Bool => x.1) hq
    have hp₂ : b = e := congrArg (fun x : HeavyFamily g × Bool => x.2) hp
    have hq₂ : b' = e' := congrArg (fun x : HeavyFamily g × Bool => x.2) hq
    have hpq : p = q := Subtype.ext (Prod.ext hp₁ hq₁)
    exact Prod.ext hpq (Prod.ext hp₂ hq₂)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hcard
  simpa only [P, offDiag_card, card_univ, Nat.mul_comm 4, show 2 * 2 = 4 by decide] using hcard

theorem four_mul_heavyFamily_le_twoPairOccupancyWitness (g : A → G)
    (h : 2 ≤ Fintype.card (HeavyFamily g)) :
    4 * Fintype.card (HeavyFamily g) ≤ Fintype.card (TwoPairOccupancyWitness g) := by
  apply le_trans _ (heavyFamily_pair_count_le_twoPairOccupancyWitness g)
  apply Nat.mul_le_mul_left
  let m := Fintype.card (HeavyFamily g)
  change m ≤ m * m - m
  have hm : 2 * m ≤ m * m := Nat.mul_le_mul_right m h
  omega

omit [Fintype G] in
theorem twoPairOccupancyWitness_card_le (g : A → G) :
    Fintype.card (TwoPairOccupancyWitness g) ≤ 24 * (Fintype.card A).choose 4 := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : TwoPairOccupancyWitness g → Fin 4 ↪ A) Subtype.val_injective
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose] at h
  exact h

end Rhone.Coalescent
