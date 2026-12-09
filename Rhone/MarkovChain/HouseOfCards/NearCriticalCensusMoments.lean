/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.NearCriticalWeight
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCountSecondMoment

/-! # Exact weighted-count moments for an optimum-coordinate defect -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_defect_weightedCount_moments (hN : 0 < N)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      r * h i + if i = none then d else 0) (x : CensusRoster N A) :
    let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let s := (((1 - u) / r) * f x) / (1 + (d / r) * (f x / (N : ℝ)))
    let D := (h none - b) / b
    let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
    s / (1 + D / (N : ℝ)) ≤ C.expect f x ∧ C.expect f x ≤ s ∧
      C.expect (fun y => f y ^ 2) x ≤ s ^ 2 + s / b := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q := mutationSelection ν a S u (censusFrequency x)
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let f (y : CensusRoster N A) := weightedOptimumFrequency h y
  let F (y : CensusRoster N A) := (N : ℝ) * f y
  let s := (((1 - u) / r) * F x) / (1 + (d / r) * (F x / (N : ℝ)))
  let D := (h none - b) / b
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  let Q := q none / ∑ j, q j * h j
  have hchild : Q = (((1 - u) / r) * f x) / (1 + (d / r) * f x) :=
    child_weightedOptimum_defect_exact ν a S u hN h (fun j => hb.trans_le (hl j)) r d hr hd heig x
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hs : (N : ℝ) * Q = s := by
    rw [hchild]
    unfold s F
    rw [mul_div_cancel_left₀ _ hN', ← mul_div_assoc]
    congr 1
    ring
  have hD : D / (N : ℝ) = (h none - b) / ((N : ℝ) * b) := by
    unfold D
    rw [div_div, mul_comm]
  have hfirst : Q / (1 + D / (N : ℝ)) ≤ C.expect f x ∧ C.expect f x ≤ Q := by
    have hh := iidExpect_weighted_count_sandwich (I := Fin N) q h none hq.1 hq.2 b hb hl hmax
    dsimp at hh
    rw [Fintype.card_fin] at hh
    simp_rw [← weightedOptimumFrequency_eq_count_ratio hN] at hh
    rw [hD]
    exact hh
  have hsecond : C.expect (fun y => f y ^ 2) x ≤ Q ^ 2 + Q / ((N : ℝ) * b) := by
    have hh := iidExpect_weighted_count_sq_le (I := Fin N) q h none hq.1 hq.2 b hb hl hmax
    dsimp at hh
    rw [Fintype.card_fin] at hh
    simp_rw [← weightedOptimumFrequency_eq_count_ratio hN] at hh
    exact hh
  have hscale : C.expect F x = (N : ℝ) * C.expect f x := by
    simp only [FinChain.expect_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold F; ring
  have hscale₂ : C.expect (fun y => F y ^ 2) x =
      (N : ℝ) ^ 2 * C.expect (fun y => f y ^ 2) x := by
    simp only [FinChain.expect_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold F; ring
  change s / (1 + D / (N : ℝ)) ≤ C.expect F x ∧ C.expect F x ≤ s ∧
    C.expect (fun y => F y ^ 2) x ≤ s ^ 2 + s / b
  rw [hscale, hscale₂, ← hs]
  refine ⟨?_, mul_le_mul_of_nonneg_left hfirst.2 (Nat.cast_nonneg _), ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfirst.1 (Nat.cast_nonneg _)
  · apply (mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)).trans_eq
    field_simp [hN', hb.ne']

end Rhone.MarkovChain.HouseOfCards
