/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/Paintbox.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.paintboxRel <-
    Descent.Coalescent.paintboxRel, Rhone.Coalescent.ExchangeablePartition.paintboxRel_rel <-
    Descent.Coalescent.paintboxRel_rel, Rhone.Coalescent.ExchangeablePartition.paintboxRel_zero <-
    Descent.Coalescent.paintboxRel_zero, Rhone.Coalescent.ExchangeablePartition.paintboxRel_of_eq <-
    Descent.Coalescent.paintboxRel_of_eq, Rhone.Coalescent.ExchangeablePartition.permAction <-
    Descent.Coalescent.permAction, Rhone.Coalescent.ExchangeablePartition.paintboxRel_perm <-
    Descent.Coalescent.paintboxRel_perm
  changes: Ported from Lean v4.24.0; renamed namespace; source statements preserved.
-/
module

public import Mathlib.Tactic

/-! # Paintbox relations and permutation equivariance -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Nat

/-- Source: sauers2026_descent, “Descent/Coalescent/Paintbox.lean: paintboxRel”. -/
def paintboxRel (Z : ℕ → ℕ) : Setoid ℕ where
  r i j := i = j ∨ (Z i = Z j ∧ 1 ≤ Z i)
  iseqv := by
    constructor
    · intro i
      exact Or.inl rfl
    · rintro i j (h | ⟨h, hz⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.symm, h ▸ hz⟩
    · rintro i j k (hij | ⟨hij, hzi⟩) (hjk | ⟨hjk, hzj⟩)
      · exact Or.inl (hij.trans hjk)
      · exact Or.inr (hij ▸ ⟨hjk, hzj⟩)
      · exact Or.inr ⟨hjk ▸ hij, hzi⟩
      · exact Or.inr ⟨hij.trans hjk, hzi⟩

/-- Source: sauers2026_descent, “Descent/Coalescent/Paintbox.lean: paintboxRel_rel”. -/
theorem paintboxRel_rel (Z : ℕ → ℕ) (i j : ℕ) :
    (paintboxRel Z).r i j ↔ i = j ∨ (Z i = Z j ∧ 1 ≤ Z i) := Iff.rfl

/-- Source: sauers2026_descent, “Descent/Coalescent/Paintbox.lean: paintboxRel_zero”. -/
theorem paintboxRel_zero {Z : ℕ → ℕ} {i j : ℕ} (hi : Z i = 0) (hij : i ≠ j) :
    ¬ (paintboxRel Z).r i j := by
  rintro (h | ⟨-, hz⟩)
  · exact hij h
  · omega

/-- Source: sauers2026_descent, “Descent/Coalescent/Paintbox.lean: paintboxRel_of_eq”. -/
theorem paintboxRel_of_eq {Z : ℕ → ℕ} {i j : ℕ} (h : Z i = Z j) (hz : 1 ≤ Z i) :
    (paintboxRel Z).r i j := Or.inr ⟨h, hz⟩

/-- Source: sauers2026_descent, “Descent/Coalescent/Paintbox.lean: permAction”. -/
def permAction (σ : Equiv.Perm ℕ) (R : Setoid ℕ) : Setoid ℕ := Setoid.comap σ.symm R

/-- Source: sauers2026_descent, “Descent/Coalescent/Paintbox.lean: paintboxRel_perm”. -/
theorem paintboxRel_perm (σ : Equiv.Perm ℕ) (Z : ℕ → ℕ) :
    permAction σ (paintboxRel Z) = paintboxRel (Z ∘ σ.symm) := by
  refine Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · rcases hxy with h | ⟨h, hz⟩
    · exact Or.inl (σ.symm.injective h)
    · exact Or.inr ⟨h, hz⟩
  · rcases hxy with h | ⟨h, hz⟩
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨h, hz⟩

end Rhone.Coalescent.ExchangeablePartition
