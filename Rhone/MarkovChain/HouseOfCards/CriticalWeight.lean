/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.WeightedOptimumSurvival

/-! # A critical right weight with an exact optimum-coordinate defect -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

variable (ν a : A → ℝ) (S u : ℝ)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem exists_critical_right_weight (hS : 0 < S)
    (hν : ∑ i, ν i = 1) (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0) :
    ∃ h : Option A → ℝ, (∀ j, 0 < h j) ∧ (∀ j, h j ≤ h none) ∧
      ∀ i : Option A, (∑ j, (M) i j * h j) =
        (1 - u) * h i + if i = none then 1 - u else 0 := by
  let c := 1 - u
  let w (i : A) := fitness a S (some i)
  have hw (i : A) : 0 < w i := fitness_pos _ _ _
  have hw₁ (i : A) : w i < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (ha i))) (by positivity))
  let e (i : A) := w i / (1 - w i)
  have he (i : A) : 0 < e i := div_pos (hw i) (sub_pos.mpr (hw₁ i))
  let B := 1 + ∑ i, e i
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (he i).le)
  have heB (i : A) : e i ≤ B :=
    (single_le_sum (fun j _ => (he j).le) (mem_univ i)).trans
      (le_add_of_nonneg_left one_pos.le)
  have hη : u * ∑ i, ν i * e i = c := by
    have hcoord (i : A) : ν i * e i = ν i / (1-w i) - ν i := by
      unfold e
      field_simp [(sub_pos.mpr (hw₁ i)).ne']
      ring
    simp_rw [hcoord, sum_sub_distrib, hν]
    change 1 - u * ∑ i, ν i / (1-w i) = 0 at hα
    dsimp [c]
    linarith [show u * ((∑ i, ν i / (1-w i)) - 1) =
      u * (∑ i, ν i / (1-w i)) - u by ring]
  refine ⟨Option.elim' B e, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact hB
    | some i => exact he i
  · intro j
    cases j with
    | none => exact le_rfl
    | some i => exact heB i
  · intro i
    cases i with
    | none =>
      rw [Fintype.sum_option]
      change c * B + ∑ i, (u * ν i) * e i = c * B + if none = (none : Option A) then c else 0
      simp only [ite_true]
      simp_rw [mul_assoc, ← mul_sum, hη]
    | some i =>
      rw [Fintype.sum_option]
      change 0 * B + ∑ j, w i * (c * (if i = j then 1 else 0) + u * ν j) * e j =
        c * e i + if some i = none then c else 0
      simp only [zero_mul, zero_add, Option.some_ne_none, ite_false, add_zero]
      have ht (j : A) : w i * (c * (if i = j then 1 else 0) + u * ν j) * e j =
          (if i = j then w i * c * e j else 0) + w i * (u * (ν j * e j)) := by
        split_ifs <;> ring
      simp_rw [ht, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, hη]
      unfold e
      field_simp [(sub_pos.mpr (hw₁ i)).ne']
      ring

theorem child_weightedOptimum_critical_exact {N : ℕ} (hN : 0 < N) (hu : u < 1)
    (h : Option A → ℝ) (hh : ∀ j, 0 < h j)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0) (x : CensusRoster N A) :
    mutationSelection ν a S u (censusFrequency x) none /
      (∑ j, mutationSelection ν a S u (censusFrequency x) j * h j) =
        weightedOptimumFrequency h x / (1 + weightedOptimumFrequency h x) := by
  let p := censusFrequency x
  let q := mutationSelection ν a S u p
  let c := 1 - u
  let m := ∑ i, p i * fitness a S i
  let H := ∑ j, p j * h j
  have hc : 0 < c := sub_pos.mpr hu
  have hm : 0 < m := meanFitness_pos (fitness a S) p (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hH : 0 < H := meanFitness_pos h p hh (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hsum : 0 < H + p none := add_pos_of_pos_of_nonneg hH (censusFrequency_nonneg x none)
  have hq (j : Option A) : q j = ∑ i, (p i / m) * (M) i j := by
    unfold q mutationSelection
    apply sum_congr rfl
    intro i _
    rw [optimumEffectMatrix_eq_fitness_mul_pim]
    change (p i * fitness a S i / m) * _ = _
    ring
  have hqn : q none = c * (p none / m) := by
    rw [hq, Fintype.sum_option]
    change (p none / m) * c + ∑ j : A, (p (some j) / m) * 0 = _
    simp only [mul_zero, sum_const_zero, add_zero]
    rw [mul_comm]
  have hqm : (∑ j, q j * h j) = c * (H + p none) / m := by
    simp_rw [hq, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, heig, mul_add, sum_add_distrib]
    change (∑ i, (p i / m) * (c * h i)) + (∑ i : Option A,
      (p i / m) * (if i = none then c else 0)) = _
    have he : (∑ i : Option A, (p i / m) * (c * h i)) = (c * H) / m := by
      unfold H
      rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      ring
    rw [he]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  change q none / (∑ j, q j * h j) = (p none / H) / (1 + p none / H)
  rw [hqn, hqm]
  have hd : 0 < 1 + p none / H :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (censusFrequency_nonneg x none) hH.le)
  field_simp [hc.ne', hm.ne', hH.ne', hsum.ne', hd.ne']

end Rhone.MarkovChain.HouseOfCards
