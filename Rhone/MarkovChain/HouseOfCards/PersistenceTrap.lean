/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.FinitePopulation

/-! # A persistence neighbourhood of a positive deterministic optimum atom -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

def effectRatioUpper (ν a : A → ℝ) (S u δ : ℝ) (i : A) : ℝ :=
  ((1 + δ) / optimumMass ν a S u) * equilibrium ν a S u (some i)

omit [DecidableEq A] in
private theorem equilibrium_some_mul_fitness_cost (ν a : A → ℝ)
    (S u : ℝ) (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (i : A) :
    equilibrium ν a S u (some i) * (1 - fitness a S (some i)) = u * ν i := by
  have hcost : 0 < 1 - Real.exp (-(a i)^2 / (2 * S)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos
      (sq_pos_of_ne_zero (ha i))) (by positivity)))
  exact div_mul_cancel₀ _ hcost.ne'

theorem mutationSelection_effectRatioUpper_margin
    (ν a : A → ℝ) (S u δ : ℝ) (hS : 0 < S) (ha : ∀ i, a i ≠ 0)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hα : 0 < optimumMass ν a S u)
    (p : Option A → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hr : ∀ i : A, p (some i) ≤ effectRatioUpper ν a S u δ i * p none)
    (i : A) :
    mutationSelection ν a S u p (some i) +
      δ * u * ν i * (p none / (∑ j, p j * fitness a S j)) ≤
      effectRatioUpper ν a S u δ i * mutationSelection ν a S u p none := by
  let α := optimumMass ν a S u
  let R := effectRatioUpper ν a S u δ
  let W (j : A) := fitness a S (some j)
  let m := ∑ j, p j * fitness a S j
  have hm : 0 < m := meanFitness_pos (fitness a S) p (fitness_pos a S) hp₀ hp
  have hW (j : A) : 0 ≤ W j := (fitness_pos a S (some j)).le
  have he : ∑ j : A, equilibrium ν a S u (some j) * W j = 1 - u - α := by
    have h := equilibrium_mean_fitness ν a S u hν hS ha
    rw [Fintype.sum_option] at h
    change α * 1 + _ = _ at h
    linarith
  have hs : ∑ j, R j * W j = ((1 + δ) / α) * (1 - u - α) := by
    rw [← he, mul_sum]
    apply sum_congr rfl
    intro j _
    change ((1 + δ) / α) * equilibrium ν a S u (some j) * W j = _
    ring
  have hcost : R i * (1 - W i) = ((1 + δ) / α) * (u * ν i) := by
    change ((1 + δ) / α) * equilibrium ν a S u (some i) * (1 - W i) = _
    rw [mul_assoc, equilibrium_some_mul_fitness_cost ν a S u hS ha i]
  have hmUpper : m ≤ p none * (1 + ∑ j, R j * W j) := by
    have hb : ∑ j : A, p (some j) * W j ≤ ∑ j : A, (R j * W j) * p none := by
      apply sum_le_sum
      intro j _
      calc
        _ ≤ (R j * p none) * W j := mul_le_mul_of_nonneg_right (hr j) (hW j)
        _ = _ := by ring
    rw [← sum_mul] at hb
    change (∑ j : Option A, p j * fitness a S j) ≤ _
    rw [Fintype.sum_option]
    change p none * 1 + (∑ j : A, p (some j) * W j) ≤ _
    linarith
  have hlinear : δ * u * ν i * p none ≤
      (1 - u) * (R i * p none - p (some i) * W i) - u * ν i * m := by
    calc
      _ = (1 - u) * (R i * (1 - W i)) * p none -
          u * ν i * (p none * (1 + ∑ j, R j * W j)) := by
        rw [hcost, hs]
        field_simp [show α ≠ 0 from hα.ne']
        ring
      _ ≤ _ := by
        apply sub_le_sub
        · have hb := mul_le_mul_of_nonneg_right (hr i) (hW i)
          have hdiff : R i * (1 - W i) * p none ≤ R i * p none - p (some i) * W i := by
            nlinarith
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hu₁)
        · exact mul_le_mul_of_nonneg_left hmUpper (mul_nonneg hu₀ (hν₀ i))
  rw [mutationSelection_apply_eq ν a S u p hm.ne' (some i),
    mutationSelection_apply_eq ν a S u p hm.ne' none]
  change (1 - u) * (p (some i) * W i / m) + u * ν i +
    δ * u * ν i * (p none / m) ≤ R i * ((1 - u) * (p none * 1 / m) + u * 0)
  have hleft : (1 - u) * (p (some i) * W i / m) + u * ν i +
      δ * u * ν i * (p none / m) =
      ((1 - u) * (p (some i) * W i) + u * ν i * m + δ * u * ν i * p none) / m := by
    field_simp [hm.ne']
  have hright : R i * ((1 - u) * (p none * 1 / m) + u * 0) =
      ((1 - u) * (R i * p none)) / m := by
    ring
  rw [hleft, hright, div_le_div_iff_of_pos_right hm]
  linarith

end Rhone.MarkovChain.HouseOfCards
