/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.FinitePopulation

/-! # Affine ratio dynamics in the positive-optimum region -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

def optimumRatio (p : Option A → ℝ) (i : A) : ℝ := p (some i) / p none

def optimumRatioLinear (ν a : A → ℝ) (S u : ℝ) (s : A → ℝ) (i : A) : ℝ :=
  fitness a S (some i) * s i +
    (u * ν i / (1 - u)) * ∑ j, fitness a S (some j) * s j

theorem mutationSelection_optimum_pos (ν a : A → ℝ) (S u : ℝ) (hu : u < 1)
    (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (hpos : 0 < p none) :
    0 < mutationSelection ν a S u p none := by
  have hm := meanFitness_pos (fitness a S) p (fitness_pos a S) hp₀ hp
  rw [mutationSelection_apply_eq ν a S u p hm.ne']
  change 0 < (1-u) * (p none * 1 / _) + u * 0
  rw [mul_one, mul_zero, add_zero]
  exact mul_pos (sub_pos.mpr hu) (div_pos hpos hm)

theorem mutationSelection_optimumRatio (ν a : A → ℝ) (S u : ℝ) (hu : u < 1)
    (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (hpos : 0 < p none)
    (i : A) :
    optimumRatio (mutationSelection ν a S u p) i =
      optimumRatioLinear ν a S u (optimumRatio p) i + u * ν i / (1 - u) := by
  let m := ∑ j, p j * fitness a S j
  let w (j : A) := fitness a S (some j)
  have hm : 0 < m := meanFitness_pos (fitness a S) p (fitness_pos a S) hp₀ hp
  have hsum : (∑ j, w j * optimumRatio p j) = (∑ j, p (some j) * w j) / p none := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    unfold optimumRatio
    ring
  have he : m = p none + ∑ j, p (some j) * w j := by
    rw [show m = ∑ j, p j * fitness a S j from rfl, Fintype.sum_option]
    simp [fitness, w]
  unfold optimumRatio at *
  unfold optimumRatioLinear
  rw [mutationSelection_apply_eq ν a S u p hm.ne' (some i),
    mutationSelection_apply_eq ν a S u p hm.ne' none]
  change ((1-u) * (p (some i) * w i / m) + u * ν i) /
    ((1-u) * (p none * 1 / m) + u * 0) =
      w i * (p (some i) / p none) +
        (u * ν i / (1-u)) * (∑ j, w j * (p (some j) / p none)) + u * ν i / (1-u)
  have hes : (∑ j, p (some j) * w j) = m - p none := by linarith
  rw [hsum, mul_one, mul_zero, add_zero, hes]
  field_simp [hm.ne', hpos.ne', (sub_pos.mpr hu).ne']
  ring

omit [DecidableEq A] in
theorem optimumRatioLinear_abs_sub_le (ν a : A → ℝ) (S u : ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu₀ : 0 ≤ u) (hu : u < 1)
    (s z w : A → ℝ) (M : ℝ)
    (hbound : ∀ j, |s j - z j| ≤ M * w j) (i : A) :
    |optimumRatioLinear ν a S u s i - optimumRatioLinear ν a S u z i| ≤
      M * optimumRatioLinear ν a S u w i := by
  let f (j : A) := fitness a S (some j)
  let c := u * ν i / (1 - u)
  have hf (j : A) : 0 ≤ f j := (fitness_pos _ _ _).le
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hu₀ (hν i)) (sub_nonneg.mpr hu.le)
  have hr : optimumRatioLinear ν a S u s i - optimumRatioLinear ν a S u z i =
      f i * (s i - z i) + c * ∑ j, f j * (s j - z j) := by
    unfold optimumRatioLinear
    change f i * s i + c * (∑ j, f j * s j) - (f i * z i + c * ∑ j, f j * z j) = _
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  rw [hr]
  calc
    _ ≤ |f i * (s i - z i)| + |c * ∑ j, f j * (s j - z j)| := abs_add_le ..
    _ = f i * |s i - z i| + c * |∑ j, f j * (s j - z j)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hf i), abs_of_nonneg hc]
    _ ≤ f i * (M * w i) + c * ∑ j, f j * (M * w j) := by
      apply add_le_add (mul_le_mul_of_nonneg_left (hbound i) (hf i))
      apply mul_le_mul_of_nonneg_left _ hc
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hf j)]
      exact mul_le_mul_of_nonneg_left (hbound j) (hf j)
    _ = _ := by
      unfold optimumRatioLinear
      change _ = M * (f i * w i + c * ∑ j, f j * w j)
      have h : (∑ j, f j * (M * w j)) = M * ∑ j, f j * w j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      rw [h]
      ring

omit [DecidableEq A] in
theorem equilibrium_some_pos (ν a : A → ℝ) (S u : ℝ)
    (hS : 0 < S) (hu : 0 < u) (hν : ∀ i, 0 < ν i) (ha : ∀ i, a i ≠ 0) (i : A) :
    0 < equilibrium ν a S u (some i) := by
  have hn : -(a i)^2/(2*S) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos
    (sq_pos_of_ne_zero (ha i))) (by positivity)
  exact div_pos (mul_pos hu (hν i)) (sub_pos.mpr (Real.exp_lt_one_iff.mpr hn))

omit [DecidableEq A] in
theorem exists_optimumRatioLinear_contraction (ν a : A → ℝ) (S u : ℝ)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hν : ∑ i, ν i = 1)
    (hνpos : ∀ i, 0 < ν i) (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ i, optimumRatioLinear ν a S u (optimumRatio (equilibrium ν a S u)) i ≤
        θ * optimumRatio (equilibrium ν a S u) i := by
  classical
  let p := equilibrium ν a S u
  let s := optimumRatio p
  let f (i : A) := optimumRatioLinear ν a S u s i / s i
  have hs (i : A) : 0 < s i := div_pos (equilibrium_some_pos ν a S u hS hu hνpos ha i) hα
  have hb (i : A) : optimumRatioLinear ν a S u s i < s i := by
    have h := mutationSelection_optimumRatio ν a S u hu' p
      (equilibrium_nonneg ν a S u (fun i => (hνpos i).le) hS ha hu.le hα.le)
      (equilibrium_total ν a S u) hα i
    dsimp [p] at h
    rw [equilibrium_stationary ν a S u hν hS ha hu'] at h
    have hc : 0 < u * ν i / (1 - u) :=
      div_pos (mul_pos hu (hνpos i)) (sub_pos.mpr hu')
    change s i = optimumRatioLinear ν a S u s i + _ at h
    linarith
  have hne : (univ : Finset A).Nonempty := by
    by_contra hempty
    have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [he, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, _, hi⟩ := exists_max_image univ f hne
  have hf (j : A) : f j < 1 := by
    apply (div_lt_iff₀ (hs j)).2
    simpa using hb j
  refine ⟨max 0 (f i), le_max_left _ _, max_lt (by norm_num) (hf i), fun j => ?_⟩
  apply (div_le_iff₀ (hs j)).1
  exact (hi j (mem_univ j)).trans (le_max_right _ _)

end Rhone.MarkovChain.HouseOfCards
