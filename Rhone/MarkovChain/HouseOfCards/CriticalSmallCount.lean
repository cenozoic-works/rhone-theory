/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalTimeSurvival
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniform quasi-stationary small-count bound at the critical menu -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

private theorem one_sub_pow_le_time_mul {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (t : ℕ) :
    1 - r^t ≤ (t : ℝ) * (1 - r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left ih hr
    have hm := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hr')) hr'
    nlinarith only [h, hm]

theorem exists_critical_census_quasiStationary_count_smallBall
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (hN : 0 < N) (ρ : ℝ) (π : LiveCensus N A → ℝ),
      IsPositiveMatrixEigenlaw (censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁) ρ π →
      ∀ y : ℝ, 0 ≤ y →
        (∑ x ∈ univ.filter (fun x : LiveCensus N A => (censusCount x.val none : ℝ) ≤ y), π x)
          ≤ B * (y+1) / Real.sqrt (N : ℝ) := by
  classical
  obtain ⟨h, hpos, htop, heig⟩ := exists_critical_right_weight ν a S u hS hν ha hα
  obtain ⟨i, _, hi⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let b := h i
  have hb : 0 < b := hpos i
  have hl (j : Option A) : b ≤ h j := hi j (mem_univ _)
  obtain ⟨k, hk, hsurv⟩ := exists_census_critical_survival_le_weighted_div ν a S u
    hν₀ hν hu₀ hu₁ hu hu' h b hb hl htop heig
  let D := (h none-b)/b
  let R := (1 + D) * (1 + 2 * D) / b
  let U := R + D + (1 + D)
  let J := 2*k/b
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl _)) hb.le
  have hU : 0 < U := by unfold U R; positivity
  have hJ : 0 < J := div_pos (mul_pos (by norm_num) hk) hb
  refine ⟨2*U*(J+1), by positivity, ?_⟩
  intro N hN ρ π hπ y hy
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let t : ℕ := ⌈J*y⌉₊
  let L : Finset (LiveCensus N A) :=
    univ.filter (fun x : LiveCensus N A => (censusCount x.val none : ℝ) ≤ y)
  let P (x : LiveCensus N A) := C.survival (optimumFree N A) t x.val
  have hr₀ : 0 ≤ ρ := hπ.1.le
  have hr₁ : ρ ≤ 1 := by
    have hh := census_quasiStationary_rate_le ν a S u hN hν₀ hν hu₀ hu₁ hπ
    exact hh.trans (sub_le_self _ (pow_nonneg hu₀ _))
  have hrate : 1 - ρ ≤ U / Real.sqrt (N : ℝ) :=
    census_critical_quasiStationary_survival_deficit_le ν a S u hν₀ hν hu₀ hu₁ hN hu'
      h b hb hl htop heig hπ
  have ht : J*y ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) ≤ (J+1)*(y+1) := by
    have hh := (Nat.ceil_lt_add_one (mul_nonneg hJ.le hy)).le
    exact hh.trans (by nlinarith only [hy, hJ.le])
  have hsmall (x : LiveCensus N A) (hx : x ∈ L) : P x ≤ 1/2 := by
    have hcount : (censusCount x.val none : ℝ) ≤ y := (mem_filter.1 hx).2
    have hf : (N : ℝ) * weightedOptimumFrequency h x.val ≤ y/b := by
      rw [← weightedDrawCount_none_eq hN]
      rw [← drawCount_none_eq_censusCount] at hcount
      exact (weightedDrawCount_bounds h none b hb hl htop x.val).2.2.trans
        (div_le_div_of_nonneg_right hcount hb.le)
    have htime : 2 * (k * (y/b)) ≤ 1 + (t : ℝ) := by
      rw [show 2 * (k * (y/b)) = J*y by unfold J; ring]
      linarith only [ht]
    have hd : 0 < 1 + (t : ℝ) := by positivity
    exact (hsurv N hN t x.val).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hk.le) hd.le).trans
        ((div_le_iff₀ hd).mpr (by linarith only [htime])))
  have hsum : (∑ x, π x * P x) = ρ^t :=
    census_quasiStationary_survival_eq ν a S u hN hν₀ hν hu₀ hu₁ hπ t
  have hnonneg (x : LiveCensus N A) : 0 ≤ π x * (1-P x) :=
    mul_nonneg (hπ.2.1 x).le (sub_nonneg.mpr (C.survival_le_one _ _ _))
  have hmass : (∑ x ∈ L, π x) ≤ 2 * (1 - ρ^t) := by
    have hh : (1/2:ℝ) * (∑ x ∈ L, π x) ≤ 1 - ρ^t := calc
      _ = ∑ x ∈ L, π x * (1/2) := by rw [← sum_mul, mul_comm]
      _ ≤ ∑ x ∈ L, π x * (1-P x) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (by linarith only [hsmall x hx]) (hπ.2.1 x).le
      _ ≤ ∑ x, π x * (1-P x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hnonneg x
      _ = _ := by simp_rw [mul_sub, mul_one, sum_sub_distrib, hπ.2.2.1, hsum]
    linarith only [hh]
  change (∑ x ∈ L, π x) ≤ 2*U*(J+1)*(y+1) / Real.sqrt (N : ℝ)
  calc
    _ ≤ 2 * (1 - ρ^t) := hmass
    _ ≤ 2 * ((t : ℝ) * (1 - ρ)) :=
      mul_le_mul_of_nonneg_left (one_sub_pow_le_time_mul hr₀ hr₁ t) (by norm_num)
    _ ≤ 2 * (((J+1)*(y+1)) * (U/Real.sqrt (N : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul ht' hrate (sub_nonneg.mpr hr₁)
        (mul_nonneg (by positivity) (by positivity))) (by norm_num)
    _ = _ := by ring

end Rhone.MarkovChain.HouseOfCards
