/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedCount
public import Rhone.MarkovChain.HouseOfCards.SubcriticalRightWeight
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationary

/-! # The strictly subcritical finite-census survival multiplier -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def weightedOptimumFrequency (h : Option A → ℝ) (x : CensusRoster N A) : ℝ :=
  censusFrequency x none / ∑ j, censusFrequency x j * h j

private theorem census_mean_weight_eq (h : Option A → ℝ) (x : CensusRoster N A) :
    (∑ j, censusFrequency x j * h j) = (∑ i : Fin N, h (x i)) / (N : ℝ) := by
  classical
  unfold censusFrequency
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem weightedOptimumFrequency_eq_count_ratio (hN : 0 < N)
    (h : Option A → ℝ) (x : CensusRoster N A) :
    weightedOptimumFrequency h x =
      (∑ i : Fin N, if x i = none then (1 : ℝ) else 0) / ∑ i : Fin N, h (x i) := by
  unfold weightedOptimumFrequency
  rw [census_mean_weight_eq]
  unfold censusFrequency
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hN.ne') _ _

private theorem census_mean_weight_pos (h : Option A → ℝ) (hh : ∀ j, 0 < h j)
    (hN : 0 < N) (x : CensusRoster N A) : 0 < ∑ j, censusFrequency x j * h j :=
  meanFitness_pos h (censusFrequency x) hh (censusFrequency_nonneg x) (censusFrequency_sum hN x)

variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁
local notation "M" => optimumEffectMatrix (1-u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

include hN in
theorem child_weightedOptimum_exact (h : Option A → ℝ) (hh : ∀ j, 0 < h j)
    {r : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    (x : CensusRoster N A) :
    mutationSelection ν a S u (censusFrequency x) none /
      (∑ j, mutationSelection ν a S u (censusFrequency x) j * h j) =
        ((1-u) / r) * weightedOptimumFrequency h x := by
  let p := censusFrequency x
  let q := mutationSelection ν a S u p
  let m := ∑ i, p i * fitness a S i
  let H := ∑ j, p j * h j
  have hm : 0 < m := meanFitness_pos (fitness a S) p (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hH : 0 < H := census_mean_weight_pos h hh hN x
  have hq (j : Option A) : q j = ∑ i, (p i / m) * (M) i j := by
    unfold q mutationSelection
    apply sum_congr rfl
    intro i _
    rw [optimumEffectMatrix_eq_fitness_mul_pim]
    change (p i * fitness a S i / m) * _ = _
    ring
  have hqn : q none = (1-u) * (p none / m) := by
    rw [hq, Fintype.sum_option]
    change (p none / m) * (1-u) + ∑ j : A, (p (some j) / m) * 0 = _
    simp only [mul_zero, sum_const_zero, add_zero]
    rw [mul_comm]
  have hqm : (∑ j, q j * h j) = r * H / m := by
    simp_rw [hq, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, heig, div_mul_eq_mul_div, ← sum_div]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  change q none / (∑ j, q j * h j) = ((1-u) / r) * (p none/H)
  rw [hqn, hqm]
  field_simp [hr.ne', hm.ne', hH.ne']

theorem census_weightedOptimum_row_sandwich (h : Option A → ℝ) (b : ℝ) (hb : 0 < b)
    (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none)
    {r : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    (x : CensusRoster N A) :
    (((1-u) / r) * weightedOptimumFrequency h x) / (1 + (h none-b)/((N : ℝ)*b)) ≤
      (C).expect (weightedOptimumFrequency h) x ∧
        (C).expect (weightedOptimumFrequency h) x ≤ ((1-u) / r) * weightedOptimumFrequency h x := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let q := mutationSelection ν a S u (censusFrequency x)
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  let f (y : CensusRoster N A) :=
    (∑ i : Fin N, if y i = none then (1 : ℝ) else 0) / ∑ i : Fin N, h (y i)
  have hf : weightedOptimumFrequency h = f :=
    funext (weightedOptimumFrequency_eq_count_ratio hN h)
  have hrow : (C).expect (weightedOptimumFrequency h) x = iidExpect q f := by
    rw [hf, FinChain.expect_apply]
    rfl
  rw [hrow, ← child_weightedOptimum_exact ν a S u hN h (fun j => hb.trans_le (hl j)) hr heig]
  simpa only [q, f, Fintype.card_fin] using
    iidExpect_weighted_count_sandwich (I := Fin N) q h none hq.1 hq.2 b hb hl hu

theorem census_quasiStationary_weightedOptimum_expect_eq (h : Option A → ℝ)
    {r : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) r π) :
    (∑ x : LiveCensus N A, π x * (C).expect (weightedOptimumFrequency h) x.val) =
      r * ∑ x : LiveCensus N A, π x * weightedOptimumFrequency h x.val := by
  classical
  have hzero (x : CensusRoster N A) (hx : x ∈ optimumFree N A) :
      weightedOptimumFrequency h x = 0 := by
    unfold weightedOptimumFrequency
    rw [censusFrequency_none_of_mem_optimumFree hx, zero_div]
  have hrestrict (x : LiveCensus N A) : (C).expect (weightedOptimumFrequency h) x.val =
      ∑ y : LiveCensus N A, (K) x y * weightedOptimumFrequency h y.val := by
    rw [FinChain.expect_apply, ← sum_add_sum_compl (optimumFree N A)]
    have hz : ∑ y ∈ optimumFree N A, (C).P x.val y * weightedOptimumFrequency h y = 0 := by
      exact sum_eq_zero fun y hy => by rw [hzero y hy, mul_zero]
    rw [hz, zero_add, Finset.sum_subtype (optimumFree N A)ᶜ (fun _ => Iff.rfl)
      (fun y : CensusRoster N A => (C).P x.val y * weightedOptimumFrequency h y)]
    rfl
  simp_rw [hrestrict, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, hπ.2.2.2]

theorem census_quasiStationary_weighted_rate_sandwich (h : Option A → ℝ) (b : ℝ) (hb : 0 < b)
    (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none)
    {r ρ : ℝ} (hr : 0 < r) (heig : ∀ i, (∑ j, (M) i j * h j) = r * h i)
    {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π) :
    ((1-u) / r) / (1 + (h none-b)/((N : ℝ)*b)) ≤ ρ ∧ ρ ≤ (1-u)/r := by
  let s := ∑ x : LiveCensus N A, π x * weightedOptimumFrequency h x.val
  let x₀ : LiveCensus N A := ⟨fun _ => none, allOptimum_mem_liveCensus hN⟩
  have hpos (x : LiveCensus N A) : 0 < weightedOptimumFrequency h x.val :=
    div_pos (censusFrequency_optimum_pos_of_live hN x)
      (census_mean_weight_pos h (fun j => hb.trans_le (hl j)) hN x.val)
  have hs : 0 < s := sum_pos' (fun x _ => mul_nonneg (hπ.2.1 x).le (hpos x).le)
    ⟨x₀, mem_univ _, mul_pos (hπ.2.1 x₀) (hpos x₀)⟩
  constructor
  · apply (mul_le_mul_iff_left₀ hs).1
    calc
      _ = ∑ x : LiveCensus N A, π x *
          ((((1-u)/r) * weightedOptimumFrequency h x.val) / (1+(h none-b)/((N:ℝ)*b))) := by
        unfold s
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ x : LiveCensus N A, π x * (C).expect (weightedOptimumFrequency h) x.val :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (census_weightedOptimum_row_sandwich ν a S u hN hν₀ hν hu₀ hu₁ h b hb hl hu
            hr heig x.val).1 (hπ.2.1 x).le
      _ = _ := by rw [census_quasiStationary_weightedOptimum_expect_eq ν a S u hN hν₀ hν hu₀ hu₁
                    h hπ, mul_comm]
  · apply (mul_le_mul_iff_left₀ hs).1
    calc
      _ = ∑ x : LiveCensus N A, π x * (C).expect (weightedOptimumFrequency h) x.val := by
        rw [census_quasiStationary_weightedOptimum_expect_eq ν a S u hN hν₀ hν hu₀ hu₁ h hπ]
      _ ≤ ∑ x : LiveCensus N A, π x * (((1-u)/r) * weightedOptimumFrequency h x.val) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (census_weightedOptimum_row_sandwich ν a S u hN hν₀ hν hu₀ hu₁ h b hb hl hu
            hr heig x.val).2 (hπ.2.1 x).le
      _ = _ := by unfold s; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

end Rhone.MarkovChain.HouseOfCards
