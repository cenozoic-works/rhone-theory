/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CriticalSurvival
public import Rhone.MarkovChain.HouseOfCards.RareOptimumPoisson

/-! # An upper bound on the critical quasi-stationary optimum-count scale -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁
local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_critical_quasiStationary_optimum_count_sq_le (hu : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw (K) ρ π) :
    let D := (h none - b) / b
    let R := (1 + D) * (1 + 2 * D) / b
    let B := h none * (R + D + (1 + D)) * (1 + 1 / b)
    (∑ x : LiveCensus N A, π x * (censusCount x.val none : ℝ) ^ 2) ≤
      B ^ 2 * (N : ℝ) := by
  let D := (h none - b) / b
  let R := (1 + D) * (1 + 2 * D) / b
  let H := R + D + (1 + D)
  let L := Real.sqrt (N : ℝ)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hL : 0 < L := Real.sqrt_pos.2 hN₀
  have hL₂ : L ^ 2 = N := Real.sq_sqrt hN₀.le
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl none)) hb.le
  have hH : 0 ≤ H := by unfold H R; positivity
  let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let M₁ := ∑ x : LiveCensus N A, π x * f x.val
  let M₂ := ∑ x : LiveCensus N A, π x * (f x.val) ^ 2
  let den := (N : ℝ) * (1 + 1 / b)
  have hden : 0 < den := by unfold den; positivity
  have hmean (y : CensusRoster N A) : b ≤ ∑ j, censusFrequency y j * h j := calc
    _ = ∑ j, censusFrequency y j * b := by rw [← sum_mul, censusFrequency_sum hN y, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (censusFrequency_nonneg y j)
  have hf (y : CensusRoster N A) : 0 ≤ f y :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (censusFrequency_nonneg y none)
      (hb.le.trans (hmean y)))
  have htop (y : CensusRoster N A) : f y ≤ (N : ℝ) / b := by
    have hfreq : censusFrequency y none ≤ 1 := by
      rw [← censusFrequency_sum hN y]
      exact single_le_sum (fun j _ => censusFrequency_nonneg y j) (mem_univ none)
    change (N : ℝ) * (censusFrequency y none / ∑ j, censusFrequency y j * h j) ≤ _
    calc
      _ ≤ (N : ℝ) * (1 / b) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hfreq (hb.le.trans (hmean y))).trans
          (div_le_div_of_nonneg_left one_pos.le hb (hmean y))) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hM₁ : 0 ≤ M₁ := sum_nonneg fun x _ => mul_nonneg (hπ.2.1 x).le (hf x.val)
  have hM₂ : 0 ≤ M₂ := sum_nonneg fun x _ => mul_nonneg (hπ.2.1 x).le (sq_nonneg _)
  have hrow (y : CensusRoster N A) : (C).expect f y ≤ f y - (f y) ^ 2 / den := by
    have hm := (census_critical_weightedCount_moments ν a S u hν₀ hν hu₀ hu₁ hN hu
      h b hb hl hmax heig y).2.1
    have hh : f y / (1 + f y / (N : ℝ)) = f y - (f y) ^ 2 / ((N : ℝ) + f y) := by
      have h₁ : 0 < 1 + f y / (N : ℝ) :=
        add_pos_of_pos_of_nonneg one_pos (div_nonneg (hf y) hN₀.le)
      have h₂ : 0 < (N : ℝ) + f y := add_pos_of_pos_of_nonneg hN₀ (hf y)
      field_simp [h₁.ne', h₂.ne', hN₀.ne']
      ring
    refine hm.trans (hh.trans_le ?_)
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_pos_of_nonneg hN₀ (hf y))
    have he : den = (N : ℝ) + (N : ℝ) / b := by unfold den; ring
    rw [he]
    exact add_le_add le_rfl (htop y)
  have hzero (y : CensusRoster N A) (hy : y ∈ optimumFree N A) : f y = 0 := by
    unfold f weightedOptimumFrequency
    rw [censusFrequency_none_of_mem_optimumFree hy, zero_div, mul_zero]
  have havg : ρ * M₁ ≤ M₁ - M₂ / den := calc
    _ = ∑ y : LiveCensus N A, π y * (C).expect f y.val :=
      (census_quasiStationary_expect_eq_of_zero_extinct ν a S u hν₀ hν hu₀ hu₁ hN f hzero hπ).symm
    _ ≤ ∑ y : LiveCensus N A, π y * (f y.val - (f y.val) ^ 2 / den) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow y.val) (hπ.2.1 y).le
    _ = _ := by
      unfold M₁ M₂
      simp_rw [mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div]
  have hdef : 1 - ρ ≤ H / L :=
    census_critical_quasiStationary_survival_deficit_le ν a S u hν₀ hν hu₀ hu₁ hN
      hu h b hb hl hmax heig hπ
  let W := H * (1 + 1 / b) * L
  have hW : 0 ≤ W := by unfold W; positivity
  have hdom : M₂ ≤ W * M₁ := by
    have hgap : M₂ / den ≤ (H / L) * M₁ := (by
      linarith [havg] : M₂ / den ≤ (1 - ρ) * M₁).trans
        (mul_le_mul_of_nonneg_right hdef hM₁)
    have hrel : ((H / L) * M₁) * den = W * M₁ := by
      unfold den W
      rw [← hL₂]
      field_simp [hL.ne', hb.ne']
    rw [← hrel]
    exact (div_le_iff₀ hden).1 hgap
  have hcs : M₁ ^ 2 ≤ M₂ := by
    unfold M₁ M₂
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun x : LiveCensus N A => π x * f x.val) (f := π) (g := fun x => π x * (f x.val) ^ 2)
      (fun x _ => (hπ.2.1 x).le) (fun x _ => mul_nonneg (hπ.2.1 x).le (sq_nonneg _))
      (fun x _ => by rw [mul_pow, pow_two (π x), mul_assoc])
    rw [hπ.2.2.1, one_mul] at hcs
    exact hcs
  have hM₂bd : M₂ ≤ W ^ 2 := by
    obtain hz | hpos := hM₂.eq_or_lt
    · rw [← hz]
      exact sq_nonneg _
    · have hh : M₂ ^ 2 ≤ W ^ 2 * M₂ := calc
        _ ≤ (W * M₁) ^ 2 :=
          (sq_le_sq₀ hM₂ (mul_nonneg hW hM₁)).2 hdom
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      rw [pow_two M₂] at hh
      exact le_of_mul_le_mul_right hh hpos
  have hK (x : CensusRoster N A) : (censusCount x none : ℝ) ≤ h none * f x := by
    let w := ∑ j, censusFrequency x j * h j
    have hw : 0 < w := hb.trans_le (hmean x)
    have htop : w ≤ h none := calc
      _ ≤ ∑ j, censusFrequency x j * h none := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hmax j) (censusFrequency_nonneg x j)
      _ = _ := by rw [← sum_mul, censusFrequency_sum hN x, one_mul]
    have he : w * f x = (censusCount x none : ℝ) := by
      unfold f weightedOptimumFrequency
      rw [censusFrequency_eq_count]
      change w * ((N : ℝ) * (((censusCount x none : ℝ) / N) / w)) = _
      field_simp [hw.ne', hN₀.ne']
    rw [← he]
    exact mul_le_mul_of_nonneg_right htop (hf x)
  calc
    _ ≤ ∑ x : LiveCensus N A, π x * (h none * f x.val) ^ 2 := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hK x.val) _)
        (hπ.2.1 x).le
    _ = (h none) ^ 2 * M₂ := by unfold M₂; simp_rw [mul_pow, mul_left_comm (π _), ← mul_sum]
    _ ≤ (h none) ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_left hM₂bd (sq_nonneg _)
    _ = _ := by
      change (h none) ^ 2 * W ^ 2 = (h none * H * (1 + 1 / b)) ^ 2 * (N : ℝ)
      rw [← hL₂]
      unfold W
      ring

theorem exists_critical_census_quasiStationary_envelopes (hS : 0 < S) (hu : u < 1)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n+1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ n : ℕ,
      0 ≤ 1 - ρ n ∧ 1 - ρ n ≤ U / Real.sqrt (((n + 1 : ℕ) : ℝ)) ∧
        (∑ x : LiveCensus (n+1) A, π n x * (censusCount x.val none : ℝ) ^ 2) ≤
          V * ((n + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨h, hpos, hmax, heig⟩ := exists_critical_right_weight ν a S u hS hν ha hα
  obtain ⟨i, _, hi⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let b := h i
  have hb : 0 < b := hpos _
  have hl (j : Option A) : b ≤ h j := hi j (mem_univ _)
  let D := (h none - b) / b
  let R := (1 + D) * (1 + 2 * D) / b
  let U := R + D + (1 + D)
  let V := (h none * U * (1 + 1 / b)) ^ 2
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl none)) hb.le
  have hU : 0 ≤ U := by unfold U R; positivity
  refine ⟨U, V, hU, sq_nonneg _, fun n => ⟨?_, ?_, ?_⟩⟩
  · apply sub_nonneg.mpr
    exact (census_quasiStationary_rate_le ν a S u (Nat.zero_lt_succ n)
      hν₀ hν hu₀ hu₁ (hπ n)).trans (sub_le_self 1 (pow_nonneg hu₀ _))
  · exact census_critical_quasiStationary_survival_deficit_le ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) hu h b hb hl hmax heig (hπ n)
  · exact census_critical_quasiStationary_optimum_count_sq_le ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) hu h b hb hl hmax heig (hπ n)

end Rhone.MarkovChain.HouseOfCards
