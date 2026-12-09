/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.FinitePopulation
public import Rhone.MarkovChain.MultinomialAllocation

/-! # Exact coordinate sampling error in a finite house-of-cards census -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def censusCount (x : CensusRoster N A) (j : Option A) : ℕ :=
  (univ.filter fun i => x i = j).card

omit [Fintype A] in
theorem censusCount_le (x : CensusRoster N A) (j : Option A) : censusCount x j ≤ N := by
  unfold censusCount
  exact (card_filter_le ..).trans_eq (by simp)

omit [Fintype A] in
theorem censusFrequency_eq_count (x : CensusRoster N A) (j : Option A) :
    censusFrequency x j = (censusCount x j : ℝ) / N := by
  unfold censusFrequency censusCount
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" x => mutationSelection ν a S u (censusFrequency x)

theorem censusCount_row_eq_binom (x : CensusRoster N A) (j : Option A) (k : ℕ) :
    ∑ y with censusCount y j = k, (C).P x y = binomRow N ((q x) j) k := by
  let _ : MeasurableSpace (Option A) := ⊤
  let _ : DiscreteMeasurableSpace (Option A) := ⟨fun _ => trivial⟩
  have hq := mutationSelection_prob ν a S u (censusFrequency x) hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  let p := PMF.ofFintype (fun i => ENNReal.ofReal ((q x) i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq.1 i), hq.2, ENNReal.ofReal_one])
  let μ := p.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  let P := Measure.pi (fun _ : Fin N => μ)
  have hμ (i : Option A) : μ.real {i} = (q x) i := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    exact ENNReal.toReal_ofReal (hq.1 i)
  have hP (y : CensusRoster N A) : P.real {y} = (C).P x y := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => hμ (y i)
  have hμc : μ.real ({j} : Set (Option A))ᶜ = 1 - (q x) j := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, hμ]
  simp_rw [← hP]
  rw [sum_measureReal_singleton]
  have he :
      ((univ.filter fun y : CensusRoster N A => censusCount y j = k) : Set (CensusRoster N A)) =
        {y | (univ.filter fun i => y i ∈ ({j} : Set (Option A))).card = k} := by
    ext y
    change y ∈ (Finset.univ : Finset (CensusRoster N A)).filter
      (fun z => censusCount z j = k) ↔
        (univ.filter fun i => y i ∈ ({j} : Set (Option A))).card = k
    constructor
    · intro hy
      simpa [censusCount] using (Finset.mem_filter.1 hy).2
    · intro hy
      exact Finset.mem_filter.2 ⟨mem_univ y, by simpa [censusCount] using hy⟩
  rw [he, measureReal_def]
  change ((Measure.pi (fun _ : Fin N => μ))
    {y | (univ.filter fun i => y i ∈ ({j} : Set (Option A))).card = k}).toReal = _
  rw [pi_card_mem μ N (A := ({j} : Set (Option A))) MeasurableSet.of_discrete (j := k)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  change (N.choose k : ℝ) * (μ.real {j}) ^ k * (μ.real ({j} : Set (Option A))ᶜ) ^ (N - k) = _
  rw [hμ, hμc]
  rfl

theorem censusCount_expect_eq_binom (x : CensusRoster N A) (j : Option A) (f : ℕ → ℝ) :
    (C).expect (fun y => f (censusCount y j)) x =
      ∑ k ∈ range (N + 1), binomRow N ((q x) j) k * f k := by
  rw [FinChain.expect_apply, ← sum_fiberwise_of_maps_to (g := fun y => censusCount y j)
    (t := range (N + 1)) (fun y _ => mem_range.2 (Nat.lt_succ_of_le (censusCount_le y j)))]
  apply sum_congr rfl
  intro k _
  rw [← censusCount_row_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x j k, sum_mul]
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.1 hy).2]

private theorem binom_centered_sq (n : ℕ) (p : ℝ) :
    (∑ k ∈ range (n + 1), binomRow n p k * ((k : ℝ) - n * p)^2) = n * p * (1 - p) := by
  have h (k : ℕ) : binomRow n p k * ((k : ℝ) - n * p)^2 =
      binomRow n p k * ((k : ℝ) * k) - (2 * (n * p)) * (binomRow n p k * k) +
        (n * p)^2 * binomRow n p k := by ring
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_binomRow_mul_mul,
    sum_binomRow_mul, sum_binomRow]
  ring

theorem censusFrequency_expect_centered_sq (x : CensusRoster N A) (j : Option A) :
    (C).expect (fun y => (censusFrequency y j - (q x) j)^2) x =
      (q x) j * (1 - (q x) j) / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let p := (q x) j
  have h (y : CensusRoster N A) : (censusFrequency y j - p)^2 =
      (((censusCount y j : ℕ) : ℝ) - N * p)^2 / (N : ℝ)^2 := by
    rw [censusFrequency_eq_count]
    field_simp [hN']
  change (C).expect (fun y => (censusFrequency y j - p)^2) x = p * (1 - p) / N
  rw [show (fun y : CensusRoster N A => (censusFrequency y j - p)^2) =
      fun y => (((censusCount y j : ℕ) : ℝ) - N * p)^2 / (N : ℝ)^2 from funext h,
    censusCount_expect_eq_binom ν a S u hN hν₀ hν hu₀ hu₁ x j
      (fun k : ℕ => ((k : ℝ) - N * p)^2 / (N : ℝ)^2)]
  simp_rw [← mul_div_assoc]
  rw [← sum_div, binom_centered_sq]
  change (N : ℝ) * p * (1 - p) / (N : ℝ)^2 = p * (1 - p) / N
  field_simp [hN']

theorem censusFrequency_expect_abs_le (x : CensusRoster N A) (j : Option A) :
    (C).expect (fun y => |censusFrequency y j - (q x) j|) x ≤
      Real.sqrt (1 / (4 * (N : ℝ))) := by
  let w (y : CensusRoster N A) := (C).P x y
  let e (y : CensusRoster N A) := |censusFrequency y j - (q x) j|
  let m := ∑ y, w y * e y
  have hsum : ∑ y, w y = 1 := (C).row_sum x
  have hid : (∑ y, w y * (e y - m)^2) = (∑ y, w y * e y ^ 2) - m ^ 2 := by
    have h (y : CensusRoster N A) : w y * (e y - m)^2 =
        w y * e y ^ 2 - (2 * m) * (w y * e y) + m ^ 2 * w y := by ring
    simp_rw [h]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum]
    change (∑ y, w y * e y ^ 2) - 2 * m * m + m ^ 2 * 1 = _
    ring
  have hs : m ^ 2 ≤ ∑ y, w y * e y ^ 2 := by
    have hh : 0 ≤ ∑ y, w y * (e y - m)^2 :=
      sum_nonneg fun y _ => mul_nonneg ((C).nonneg x y) (sq_nonneg _)
    rw [hid] at hh
    linarith
  have hvar : (∑ y, w y * e y ^ 2) = (q x) j * (1 - (q x) j) / (N : ℝ) := by
    simp only [e, sq_abs]
    exact censusFrequency_expect_centered_sq ν a S u hN hν₀ hν hu₀ hu₁ x j
  change m ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [hvar] at hs
  apply hs.trans
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  nlinarith [sq_nonneg ((q x) j - 1 / 2)]

theorem censusFrequency_expect_sum_abs_le (x : CensusRoster N A) (J : Finset (Option A)) :
    (C).expect (fun y => ∑ j ∈ J, |censusFrequency y j - (q x) j|) x ≤
      (J.card : ℝ) * Real.sqrt (1 / (4 * (N : ℝ))) := by
  rw [FinChain.expect_apply]
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ J, Real.sqrt (1 / (4 * (N : ℝ))) := sum_le_sum fun j _ =>
      censusFrequency_expect_abs_le ν a S u hN hν₀ hν hu₀ hu₁ x j
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Rhone.MarkovChain.HouseOfCards
