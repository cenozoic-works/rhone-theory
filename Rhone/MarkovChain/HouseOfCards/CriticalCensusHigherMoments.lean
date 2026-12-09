/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedFactorialMoments
public import Rhone.MarkovChain.HouseOfCards.CriticalCountScale

/-! # Arbitrary integer moments of the weighted critical census count -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

theorem census_critical_weightedCount_pow_le (hN : 0 < N) (hu : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0) (x : CensusRoster N A) (p : ℕ) :
    let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let s := f x / (1 + f x / (N : ℝ))
    let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
    C.expect (fun y => f y ^ p) x ≤
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) * (s ^ j / b ^ (p - j)) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q := mutationSelection ν a S u (censusFrequency x)
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let f (y : CensusRoster N A) := weightedOptimumFrequency h y
  let F (y : CensusRoster N A) := (N : ℝ) * f y
  let s := F x / (1 + F x / (N : ℝ))
  let Q := q none / ∑ j, q j * h j
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hchild : Q = f x / (1 + f x) :=
    child_weightedOptimum_critical_exact ν a S u hN hu h (fun j => hb.trans_le (hl j)) heig x
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hs : (N : ℝ) * Q = s := by
    rw [hchild]
    change _ = ((N : ℝ) * f x) / (1 + ((N : ℝ) * f x) / N)
    rw [mul_div_cancel_left₀ _ hN', mul_div_assoc]
  have hc (y : CensusRoster N A) : (iidCount none y : ℝ) =
      ∑ i : Fin N, if y i = none then (1 : ℝ) else 0 := by
    unfold iidCount
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hrow : C.expect (fun y => f y ^ p) x ≤
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) *
        (Q ^ j / ((N : ℝ) * b) ^ (p - j)) := by
    have hh := iidExpect_weighted_count_pow_le (I := Fin N) q h none hq.1 hq.2 b hb hl hmax p
    dsimp at hh
    rw [Fintype.card_fin] at hh
    simp_rw [hc, ← weightedOptimumFrequency_eq_count_ratio hN] at hh
    exact hh
  have hscale : C.expect (fun y => F y ^ p) x =
      (N : ℝ) ^ p * C.expect (fun y => f y ^ p) x := by
    simp only [FinChain.expect_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold F; rw [mul_pow]; ring
  change C.expect (fun y => F y ^ p) x ≤
    ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) * (s ^ j / b ^ (p - j))
  rw [hscale]
  apply (mul_le_mul_of_nonneg_left hrow (pow_nonneg (Nat.cast_nonneg N) _)).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hp : (N : ℝ) ^ p = (N : ℝ) ^ j * (N : ℝ) ^ (p - j) :=
    (congrArg (fun k : ℕ => (N : ℝ) ^ k) (by omega : p = j + (p - j))).trans (pow_add _ _ _)
  rw [hp, ← hs, mul_pow (N : ℝ) b, mul_pow (N : ℝ) Q]
  field_simp [hN', hb.ne']

theorem census_critical_quasiStationary_weightedCount_moment_recursion (hN : 0 < N) (hu : u < 1)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (hmax : ∀ j, h j ≤ h none)
    (heig : ∀ i : Option A, (∑ j, (M) i j * h j) =
      (1 - u) * h i + if i = none then 1 - u else 0)
    {ρ : ℝ} {π : LiveCensus N A → ℝ} (hπ : IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁) ρ π)
    (p : ℕ) (hp : 0 < p) :
    let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    let A (k : ℕ) := ∑ x : LiveCensus N A, π x * f x.val ^ k
    A (p+1) ≤ ((N : ℝ) * (1 + 1 / b)) *
      ((1 - ρ) * A p + ∑ j ∈ range p, (Nat.stirlingSecond p j : ℝ) / b ^ (p - j) * A j) := by
  let C := censusChain ν a S u hN hν₀ hν hu₀ hu₁
  let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  let T (k : ℕ) := ∑ x : LiveCensus N A, π x * f x.val ^ k
  let d := (N : ℝ) * (1 + 1 / b)
  let coef (j : ℕ) := (Nat.stirlingSecond p j : ℝ) / b ^ (p - j)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < d := by unfold d; positivity
  have hmean (y : CensusRoster N A) : b ≤ ∑ j, censusFrequency y j * h j := calc
    _ = ∑ j, censusFrequency y j * b := by rw [← sum_mul, censusFrequency_sum hN y, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (censusFrequency_nonneg y j)
  have hf (y : CensusRoster N A) : 0 ≤ f y :=
    mul_nonneg hN₀.le (div_nonneg (censusFrequency_nonneg y none) (hb.le.trans (hmean y)))
  have htop (y : CensusRoster N A) : f y ≤ (N : ℝ) / b := by
    have hfreq : censusFrequency y none ≤ 1 := by
      rw [← censusFrequency_sum hN y]
      exact single_le_sum (fun j _ => censusFrequency_nonneg y j) (mem_univ none)
    change (N : ℝ) * (censusFrequency y none / ∑ j, censusFrequency y j * h j) ≤ _
    calc
      _ ≤ (N : ℝ) * (1 / b) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hfreq (hb.le.trans (hmean y))).trans
          (div_le_div_of_nonneg_left one_pos.le hb (hmean y))) hN₀.le
      _ = _ := by ring
  have hrow (y : CensusRoster N A) :
      C.expect (fun v => f v ^ p) y ≤ f y ^ p - f y ^ (p+1) / d +
        ∑ j ∈ range p, coef j * f y ^ j := by
    let t := f y
    let s := t / (1 + t / (N : ℝ))
    have ht₀ : 0 ≤ t := hf y
    have hpos : 0 < 1 + t / (N : ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg ht₀ hN₀.le)
    have hs₀ : 0 ≤ s := div_nonneg ht₀ hpos.le
    have hs₁ : s ≤ t := div_le_self (hf y)
      (le_add_of_nonneg_right (div_nonneg (hf y) hN₀.le))
    have hpow : s ^ p ≤ t ^ p - t ^ (p+1) / d := by
      have hprod : s * t ^ (p-1) = t ^ p - t ^ (p+1) / ((N : ℝ) + t) := by
        have hp1 : p - 1 + 1 = p := by omega
        rw [show s = t - t ^ 2 / ((N : ℝ) + t) by
          unfold s
          have ha₀ : 0 < (N : ℝ) + t := add_pos_of_pos_of_nonneg hN₀ ht₀
          have ha₁ : 0 < t + (N : ℝ) := add_pos_of_nonneg_of_pos ht₀ hN₀
          field_simp [hpos.ne', hN₀.ne', ha₀.ne', ha₁.ne']
          ring]
        have ha : t * t ^ (p-1) = t ^ p := by rw [← pow_succ', hp1]
        have hb' : t ^ 2 * t ^ (p-1) = t ^ (p+1) := by
          rw [← pow_add, show 2 + (p-1) = p+1 by omega]
        rw [sub_mul, ha, div_mul_eq_mul_div, hb']
      calc
        _ = s * s ^ (p-1) := by rw [← pow_succ', show p - 1 + 1 = p by omega]
        _ ≤ s * t ^ (p-1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs₀ hs₁ _) hs₀
        _ = _ - _ := hprod
        _ ≤ _ := by
          apply sub_le_sub_left
          apply div_le_div_of_nonneg_left (pow_nonneg (hf y) _)
            (add_pos_of_pos_of_nonneg hN₀ (hf y))
          have he : d = (N : ℝ) + (N : ℝ)/b := by unfold d; ring
          rw [he]
          exact add_le_add le_rfl (htop y)
    have he := census_critical_weightedCount_pow_le ν a S u hν₀ hν hu₀ hu₁ hN hu
      h b hb hl hmax heig y p
    change C.expect (fun v => f v ^ p) y ≤
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond p j : ℝ) * (s ^ j / b ^ (p - j)) at he
    rw [sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, Nat.sub_self, pow_zero, div_one,
      one_mul] at he
    apply he.trans
    rw [add_comm]
    apply add_le_add hpow
    apply sum_le_sum
    intro j _
    unfold coef
    conv_rhs => rw [div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs₀ hs₁ _) (pow_nonneg hb.le _)
  have hzero (y : CensusRoster N A) (hy : y ∈ optimumFree N A) : f y ^ p = 0 := by
    unfold f weightedOptimumFrequency
    rw [censusFrequency_none_of_mem_optimumFree hy, zero_div, mul_zero, zero_pow hp.ne']
  have hagg : ρ * T p ≤ T p - T (p+1) / d + ∑ j ∈ range p, coef j * T j := calc
    _ = ∑ y : LiveCensus N A, π y * C.expect (fun v => f v ^ p) y.val :=
      (census_quasiStationary_expect_eq_of_zero_extinct ν a S u hν₀ hν hu₀ hu₁ hN _ hzero hπ).symm
    _ ≤ ∑ y : LiveCensus N A, π y * (f y.val ^ p - f y.val ^ (p+1) / d +
        ∑ j ∈ range p, coef j * f y.val ^ j) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow y.val) (hπ.2.1 y).le
    _ = _ := by
      unfold T
      simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl fun _ _ => by ring
  change T (p+1) ≤ d * ((1 - ρ) * T p + ∑ j ∈ range p, coef j * T j)
  rw [mul_comm d]
  apply (div_le_iff₀ hd).1
  linarith

end Rhone.MarkovChain.HouseOfCards
