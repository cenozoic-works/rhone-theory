/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandMoranCopyFixation
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs

/-! # Endpoint probabilities and times on the structured Moran event clock

The victim is uniform over all slots. Its deme chooses the parent deme by a
row-stochastic migration matrix. Within that deme the parent is chosen
proportionally to pre-event fecundity, with a positive total in each deme.
Durrett (2008), §§7.4 and 7.6, supplies the finite-chain boundary equations.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.IslandMoranDemeAbsorption

open Finset DirectedCopying

variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Slot (sizes : D → ℕ) := (d : D) × Fin (sizes d)

structure Parameters (sizes : D → ℕ) where
  occupied : ∀ d, 0 < sizes d
  population_pos : 0 < Fintype.card (Slot sizes)
  migration : D → D → ℝ
  migration_nonneg : ∀ i j, 0 ≤ migration i j
  migration_sum : ∀ i, ∑ j, migration i j = 1
  fecundity : State (Slot sizes) → Slot sizes → ℝ
  fecundity_nonneg : ∀ x p, 0 ≤ fecundity x p
  fecundity_total_pos : ∀ x d, 0 < ∑ p : Fin (sizes d), fecundity x ⟨d, p⟩

variable {sizes : D → ℕ}

def demeTotal (P : Parameters sizes) (x : State (Slot sizes)) (d : D) : ℝ :=
  ∑ p : Fin (sizes d), P.fecundity x ⟨d, p⟩

omit [DecidableEq D] in
theorem demeTotal_pos (P : Parameters sizes) (x : State (Slot sizes)) (d : D) :
    0 < demeTotal P x d := P.fecundity_total_pos x d

def parentProbability (P : Parameters sizes) (x : State (Slot sizes)) (i p : Slot sizes) : ℝ :=
  P.migration i.1 p.1 * (P.fecundity x p / demeTotal P x p.1)

omit [DecidableEq D] in
theorem parentProbability_sum (P : Parameters sizes) (x : State (Slot sizes)) (i : Slot sizes) :
    ∑ p, parentProbability P x i p = 1 := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ d, P.migration i.1 d := by
      apply sum_congr rfl
      intro d _
      change (∑ p : Fin (sizes d), P.migration i.1 d * (P.fecundity x ⟨d,p⟩ / demeTotal P x d)) = _
      rw [← mul_sum, ← sum_div]
      change P.migration i.1 d * (demeTotal P x d / demeTotal P x d) = _
      rw [div_self (demeTotal_pos P x d).ne', mul_one]
    _ = 1 := P.migration_sum i.1

def eventLaw (P : Parameters sizes) (x : State (Slot sizes)) : Law (Slot sizes) where
  mass i p := (Fintype.card (Slot sizes) : ℝ)⁻¹ * parentProbability P x i p
  nonneg i p := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg (P.migration_nonneg _ _) (div_nonneg (P.fecundity_nonneg x p) (demeTotal_pos P x _).le))
  total := by
    have hn : (Fintype.card (Slot sizes) : ℝ) ≠ 0 := by exact_mod_cast P.population_pos.ne'
    change (∑ i : Slot sizes, ∑ p : Slot sizes, (Fintype.card (Slot sizes) : ℝ)⁻¹ *
      parentProbability P x i p) = 1
    calc
      _ = ∑ _i : Slot sizes, (Fintype.card (Slot sizes) : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro i _
        rw [← mul_sum, parentProbability_sum, mul_one]
      _ = 1 := by simpa only [sum_const, card_univ, nsmul_eq_mul] using mul_inv_cancel₀ hn

def islandChain (P : Parameters sizes) : FinChain (State (Slot sizes)) where
  P x y := (DirectedCopying.chain (eventLaw P x)).P x y
  nonneg x y := (DirectedCopying.chain (eventLaw P x)).nonneg x y
  row_sum x := (DirectedCopying.chain (eventLaw P x)).row_sum x

theorem monomorphic_absorbing (P : Parameters sizes) (b : Bool) :
    (islandChain P).IsAbsorbing (fun _ => b) :=
  constant_absorbing (eventLaw P (fun _ => b)) b

def fixed (sizes : D → ℕ) : Finset (State (Slot sizes)) := {fun _ => true}
def lost (sizes : D → ℕ) : Finset (State (Slot sizes)) := {fun _ => false}

theorem fixed_absorbing (P : Parameters sizes) : (islandChain P).IsAbsorbingSet (fixed sizes) := by
  intro x hx
  rw [mem_singleton.mp hx]
  exact monomorphic_absorbing P true

theorem lost_absorbing (P : Parameters sizes) : (islandChain P).IsAbsorbingSet (lost sizes) := by
  intro x hx
  rw [mem_singleton.mp hx]
  exact monomorphic_absorbing P false

omit [DecidableEq D] in
theorem endpoints_disjoint (P : Parameters sizes) : Disjoint (fixed sizes) (lost sizes) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp P.population_pos
  refine Finset.disjoint_left.mpr ?_
  intro x hf hl
  have he := (mem_singleton.mp hf).symm.trans (mem_singleton.mp hl)
  exact Bool.noConfusion (congrFun he i)

theorem fixation_probability (P : Parameters sizes)
    (hr : (islandChain P).Reaches (fixed sizes ∪ lost sizes)) :
    FixationProbSpec (islandChain P) (fixed sizes) (lost sizes) :=
  finchain_fixation_prob (fixed_absorbing P) (lost_absorbing P) (endpoints_disjoint P) hr

theorem mean_absorption_time (P : Parameters sizes)
    (hr : (islandChain P).Reaches (fixed sizes ∪ lost sizes)) :
    MeanTimeSpec (islandChain P) (fixed sizes ∪ lost sizes) := by
  apply finchain_mean_time _ hr
  intro x hx
  rcases mem_union.mp hx with hf | hl
  · exact fixed_absorbing P x hf
  · exact lost_absorbing P x hl

end Rhone.MarkovChain.IslandMoranDemeAbsorption
