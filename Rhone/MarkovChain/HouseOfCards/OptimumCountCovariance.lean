/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.WeightedCountReplacementSlope
public import Rhone.MarkovChain.HouseOfCards.CriticalCensusMoments
public import Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError
public import Rhone.MarkovChain.SamplingLaws.BinomialCenteredMoments

/-! # Uniform variance lower bounds for the actual census count -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

omit [Fintype A] in
theorem drawCount_none_eq_censusCount (y : CensusRoster N A) :
    drawCount none y = (censusCount y none : ℝ) := by
  unfold drawCount censusCount
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedDrawCount_none_eq (hN : 0 < N) (h : Option A → ℝ) (y : CensusRoster N A) :
    weightedDrawCount h none y = (N : ℝ) * weightedOptimumFrequency h y := by
  unfold weightedDrawCount drawCount
  rw [Fintype.card_fin, weightedOptimumFrequency_eq_count_ratio hN, mul_div_assoc]

variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" => mutationSelection ν a S u

theorem census_weightedOptimumCount_covariance_ge (h : Option A → ℝ) (b : ℝ) (hb : 0 < b)
    (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none) (x : CensusRoster N A) :
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let p := (q (censusFrequency x)) none
    (b / (h none) ^ 2) * ((N : ℝ) * p * (1 - p)) ≤
      (C).expect (fun y => (F y - (C).expect F x) *
        ((censusCount y none : ℝ) - (N : ℝ) * p)) x := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let P := q (censusFrequency x)
  have hP := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hh := iidExpect_drawCount_covariance_ge (I := Fin N) P hP.1 hP.2 none
    (weightedDrawCount h none) (b / (h none) ^ 2)
    (fun y i => weightedDrawCount_taggedUpdate_ge h none b hb hl hu y i)
  have hF : weightedDrawCount h none =
      fun y : CensusRoster N A => (N : ℝ) * weightedOptimumFrequency h y :=
    funext (weightedDrawCount_none_eq hN h)
  simp_rw [Fintype.card_fin, hF, drawCount_none_eq_censusCount] at hh
  exact hh

theorem census_weightedOptimumCount_variance_ge (h : Option A → ℝ) (b : ℝ) (hb : 0 < b)
    (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none) (x : CensusRoster N A) :
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let p := (q (censusFrequency x)) none
    (b / (h none) ^ 2) ^ 2 * ((N : ℝ) * p * (1 - p)) ≤
      (C).expect (fun y => (F y - (C).expect F x) ^ 2) x := by
  let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let p := (q (censusFrequency x)) none
  let v := (N : ℝ) * p * (1 - p)
  let δ := b / (h none) ^ 2
  let D (y : CensusRoster N A) := (censusCount y none : ℝ) - (N : ℝ) * p
  let Z (y : CensusRoster N A) := F y - (C).expect F x
  let V := (C).expect (fun y => (Z y) ^ 2) x
  let w (y : CensusRoster N A) := (C).P x y
  have hw (y : CensusRoster N A) : 0 ≤ w y := (C).nonneg x y
  have hv : (C).expect (fun y => (D y) ^ 2) x = v := by
    unfold D
    rw [censusCount_expect_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x none
      (fun k : ℕ => ((k : ℝ) - (N : ℝ) * p) ^ 2)]
    exact sum_binomRow_centered_sq N p
  have hv₀ : 0 ≤ v := hv ▸ sum_nonneg (fun y _ => mul_nonneg (hw y) (sq_nonneg _))
  have hV₀ : 0 ≤ V := sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)
  have hδ : 0 ≤ δ := div_nonneg hb.le (sq_nonneg _)
  have hcov : δ*v ≤ (C).expect (fun y => Z y * D y) x :=
    census_weightedOptimumCount_covariance_ge ν a S u hν₀ hν hu₀ hu₁ hN h b hb hl hu x
  have hcs : ((C).expect (fun y => Z y * D y) x) ^ 2 ≤ V*v := by
    rw [← hv]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun y => w y * (Z y * D y)) (f := fun y => w y * (Z y) ^ 2)
      (g := fun y => w y * (D y) ^ 2)
      (fun y _ => mul_nonneg (hw y) (sq_nonneg _))
      (fun y _ => mul_nonneg (hw y) (sq_nonneg _))
      (fun y _ => by ring_nf; exact le_rfl)
  change δ^2*v ≤ V
  rcases hv₀.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hV₀
  · have hq := (sq_le_sq₀ (mul_nonneg hδ hv₀) ((mul_nonneg hδ hv₀).trans hcov)).2 hcov
    have hh : (δ^2*v)*v ≤ V*v := by
      have h := hq.trans hcs
      rw [mul_pow, pow_two v, ← mul_assoc] at h
      exact h
    exact le_of_mul_le_mul_right hh h

theorem census_weightedOptimumCount_variance_ge_mean (hu₀' : 0 < u)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b)
    (hl : ∀ j, b ≤ h j) (hu : ∀ j, h j ≤ h none) (x : CensusRoster N A) :
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let c := (b / (h none) ^ 2) ^ 2 * (b * u)
    c * (C).expect F x ≤ (C).expect (fun y => (F y - (C).expect F x) ^ 2) x := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let p := q (censusFrequency x) none
  let m := (N : ℝ) * p
  let μ := (C).expect F x
  let δ := b / (h none) ^ 2
  have hcnt : (C).expect (fun y => (censusCount y none : ℝ)) x = m := by
    rw [censusCount_expect_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x none
      (fun k : ℕ => (k : ℝ)), sum_binomRow_mul]
  have hbound (y : CensusRoster N A) : F y ≤ (censusCount y none : ℝ) / b := by
    simpa only [weightedDrawCount_none_eq hN, drawCount_none_eq_censusCount] using
      (weightedDrawCount_bounds h none b hb hl hu y).2.2
  have hm : b * μ ≤ m := by
    rw [← hcnt, FinChain.expect_apply]
    unfold μ
    rw [FinChain.expect_apply, mul_sum]
    apply sum_le_sum
    intro y _
    have hh := (le_div_iff₀ hb).1 (hbound y)
    nlinarith [mul_le_mul_of_nonneg_left hh ((C).nonneg x y)]
  have hp₀ : 0 ≤ p := (mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)).1 _
  have hp₁ : p ≤ 1 - u := censusChild_optimum_le ν a S u hN hu₁ x
  have hv : (b*u)*μ ≤ m * (1-p) := calc
    _ = u*(b*μ) := by ring
    _ ≤ u*m := mul_le_mul_of_nonneg_left hm hu₀'.le
    _ ≤ _ := by
      rw [mul_comm u]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) hp₀)
  change (δ^2*(b*u))*μ ≤ _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (census_weightedOptimumCount_variance_ge ν a S u hν₀ hν hu₀ hu₁ hN h b hb hl hu x)

end Rhone.MarkovChain.HouseOfCards
