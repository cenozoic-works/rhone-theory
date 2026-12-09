/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationary

/-! # The finite quasi-stationary loss identity and exclusion of small optimum proportions -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" x => mutationSelection ν a S u (censusFrequency x)

theorem census_quasiStationary_loss_eq {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) :
    (∑ x, p x * (1 - (q x.val) none) ^ N) = 1 - r := by
  have h := census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hp 1
  rw [pow_one] at h
  have he (x : LiveCensus N A) : (1 - (q x.val) none) ^ N =
      1 - (C).survival (optimumFree N A) 1 x.val := by
    have hrow := (C).survival_add_sum (optimumFree N A) 1 x.val
    rw [FinChain.stepN_one, census_optimumFree_row ν a S u hN hν₀ hν hu₀ hu₁] at hrow
    linarith
  simp_rw [he, mul_sub, mul_one]
  rw [sum_sub_distrib, hp.2.2.1, h]

include hN hu₁ in
theorem censusChild_optimum_le_of_fitness_floor (b : ℝ) (hb : 0 < b)
    (hfitness : ∀ j, b ≤ fitness a S j) (x : CensusRoster N A) :
    (q x) none ≤ ((1 - u) / b) * censusFrequency x none := by
  let p := censusFrequency x
  let m := ∑ j, p j * fitness a S j
  have hm : b ≤ m := calc
    b = ∑ j, p j * b := by rw [← sum_mul, censusFrequency_sum hN x, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfitness j)
      (censusFrequency_nonneg x j)
  have hmp : 0 < m := hb.trans_le hm
  rw [mutationSelection_apply_eq ν a S u p hmp.ne']
  change (1 - u) * (p none * 1 / m) + u * 0 ≤ _
  rw [mul_one, mul_zero, add_zero]
  calc
    _ ≤ (1 - u) * (p none / b) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (censusFrequency_nonneg x none) hb hm) (sub_nonneg.mpr hu₁)
    _ = _ := by ring

theorem census_quasiStationary_low_frequency_le
    (b : ℝ) (hb : 0 < b) (hfitness : ∀ j, b ≤ fitness a S j) (ε : ℝ)
    (hgap : 0 < 1 - ((1 - u) / b) * ε)
    {r : ℝ} {p : LiveCensus N A → ℝ} (hp : IsPositiveMatrixEigenlaw (K) r p) :
    (∑ x with censusFrequency x.val none ≤ ε, p x) ≤
      (1 - r) / (1 - ((1 - u) / b) * ε) ^ N := by
  let g := 1 - ((1 - u) / b) * ε
  let L := univ.filter (fun x : LiveCensus N A => censusFrequency x.val none ≤ ε)
  have hconst : 0 ≤ (1 - u) / b := div_nonneg (sub_nonneg.mpr hu₁) hb.le
  apply (le_div_iff₀ (pow_pos hgap N)).2
  calc
    _ = ∑ x ∈ L, p x * g ^ N := sum_mul ..
    _ ≤ ∑ x ∈ L, p x * (1 - (q x.val) none) ^ N := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hp.2.1 x).le
      apply pow_le_pow_left₀ hgap.le _ _
      have h := censusChild_optimum_le_of_fitness_floor ν a S u hN hu₁ b hb hfitness x.val
      have he := mul_le_mul_of_nonneg_left (mem_filter.1 hx).2 hconst
      linarith
    _ ≤ ∑ x, p x * (1 - (q x.val) none) ^ N :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (hp.2.1 x).le (pow_nonneg (by
          linarith [censusChild_optimum_le ν a S u hN hu₁ x.val]) _)
    _ = _ := census_quasiStationary_loss_eq ν a S u hN hν₀ hν hu₀ hu₁ hp

theorem census_quasiStationary_loss_le_mul_pow (δ z : ℝ)
    (hδ : 0 ≤ δ) (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u)
    (hfactor : ∀ i, Real.exp (-2 * (δ * u * ν i *
      censusTrapFrequencyFloor ν a S u δ / (1 + effectRatioUpper ν a S u δ i)) ^ 2) ≤ z)
    {r : ℝ} {p : LiveCensus N A → ℝ} (hp : IsPositiveMatrixEigenlaw (K) r p) :
    1 - r ≤ (Fintype.card A : ℝ) * z ^ N := by
  have hr := census_quasiStationary_rate_ge_of_optimum_pos ν a S u hN hν₀ hν hu₀ hu₁
    hp δ hδ hS ha hα
  have hsum : censusTrapExitBound ν a S u δ N ≤ (Fintype.card A : ℝ) * z ^ N := by
    unfold censusTrapExitBound
    calc
      _ ≤ ∑ _i : A, z ^ N := by
        apply sum_le_sum
        intro i _
        let w := (δ * u * ν i * censusTrapFrequencyFloor ν a S u δ /
          (1 + effectRatioUpper ν a S u δ i)) ^ 2
        change Real.exp (-2 * (N : ℝ) * w) ≤ z ^ N
        rw [show -2 * (N : ℝ) * w = (N : ℝ) * (-2 * w) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) (hfactor i) _
      _ = _ := by simp
  have hd := (le_max_right (0 : ℝ) (1 - censusTrapExitBound ν a S u δ N)).trans hr
  linarith

end Rhone.MarkovChain.HouseOfCards
