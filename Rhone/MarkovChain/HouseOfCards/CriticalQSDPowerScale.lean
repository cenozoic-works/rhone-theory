/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.RootScaleMomentRecursion
public import Rhone.MarkovChain.HouseOfCards.CriticalCensusHigherMoments

/-! # The critical live optimum count has all integer moments on the root-census scale -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

theorem exists_critical_census_quasiStationary_optimum_count_pow_bound
    (hS : 0 < S) (hu : u < 1) (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ p) ≤
        C * (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ p := by
  classical
  obtain ⟨h, hpos, hmax, heig⟩ := exists_critical_right_weight ν a S u hS hν ha hα
  obtain ⟨i, _, hi⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let b := h i
  have hb : 0 < b := hpos i
  have hl (j : Option A) : b ≤ h j := hi j (mem_univ _)
  let D := (h none - b) / b
  let R := (1 + D) * (1 + 2 * D) / b
  let U := R + D + (1 + D)
  let V := h none * U * (1 + 1 / b)
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hl none)) hb.le
  have hU : 0 ≤ U := by unfold U R; positivity
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (hpos none).le hU) (by positivity)
  let L (n : ℕ) := Real.sqrt (((n + 1 : ℕ) : ℝ))
  have hL (n : ℕ) : 1 ≤ L n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos n)
  have hLp (n : ℕ) : 0 < L n := one_pos.trans_le (hL n)
  have hL₂ (n : ℕ) : L n ^ 2 = ((n + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  let F (n : ℕ) (x : CensusRoster (n + 1) A) :=
    (((n + 1 : ℕ) : ℝ)) * weightedOptimumFrequency h x
  let m (p n : ℕ) := ∑ x : LiveCensus (n + 1) A, π n x * F n x.val ^ p
  have hcov (n : ℕ) (x : CensusRoster (n + 1) A) :
      0 ≤ F n x ∧ F n x ≤ (censusCount x none : ℝ) / b ∧
        (censusCount x none : ℝ) ≤ h none * F n x := by
    let H := ∑ j, censusFrequency x j * h j
    have hbH : b ≤ H := calc
      _ = ∑ j, censusFrequency x j * b := by
        rw [← sum_mul, censusFrequency_sum (Nat.zero_lt_succ n) x, one_mul]
      _ ≤ _ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hl j) (censusFrequency_nonneg x j)
    have hHH : H ≤ h none := calc
      _ ≤ ∑ j, censusFrequency x j * h none := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hmax j) (censusFrequency_nonneg x j)
      _ = _ := by rw [← sum_mul, censusFrequency_sum (Nat.zero_lt_succ n) x, one_mul]
    have he : F n x = (censusCount x none : ℝ) / H := by
      unfold F weightedOptimumFrequency
      rw [censusFrequency_eq_count]
      change ((n+1 : ℕ) : ℝ) * (((censusCount x none : ℝ) / _) / H) = _
      have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      field_simp [hn, (hb.trans_le hbH).ne']
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      exact div_nonneg (Nat.cast_nonneg _) (hb.le.trans hbH)
    · rw [he]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb hbH
    · rw [he]
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (hb.trans_le hbH)).2
        (by simpa only [mul_comm (h none)] using
          mul_le_mul_of_nonneg_left hHH (Nat.cast_nonneg (censusCount x none)))
  have h0 (n : ℕ) : m 0 n ≤ 1 := by
    simp only [m, pow_zero, mul_one]
    exact (hπ n).2.2.1.le
  have h1 (n : ℕ) : m 1 n ≤ (V / b) * L n := by
    have hsq : m 2 n ≤ ((V / b) * L n) ^ 2 := calc
      _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * (((censusCount x.val none : ℝ) / b)) ^ 2 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hcov n x.val).1 (hcov n x.val).2.1 2) ((hπ n).2.1 x).le
      _ = (∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ 2) / b ^ 2 := by
        simp_rw [div_pow, ← mul_div_assoc, ← sum_div]
      _ ≤ (V ^ 2 * ((n + 1 : ℕ) : ℝ)) / b ^ 2 :=
        div_le_div_of_nonneg_right
          (census_critical_quasiStationary_optimum_count_sq_le ν a S u hν₀ hν hu₀ hu₁
            (Nat.zero_lt_succ n) hu h b hb hl hmax heig (hπ n)) (sq_nonneg _)
      _ = _ := by rw [← hL₂ n]; ring
    have hm1 : 0 ≤ m 1 n :=
      sum_nonneg fun x _ => mul_nonneg ((hπ n).2.1 x).le (pow_nonneg (hcov n x.val).1 _)
    apply (sq_le_sq₀ hm1 (mul_nonneg (div_nonneg hV hb.le) (hLp n).le)).1
    apply LE.le.trans _ hsq
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun x : LiveCensus (n + 1) A => π n x * F n x.val)
      (f := π n) (g := fun x => π n x * F n x.val ^ 2)
      (fun x _ => ((hπ n).2.1 x).le) (fun x _ => mul_nonneg ((hπ n).2.1 x).le (sq_nonneg _))
      (fun x _ => by rw [mul_pow, pow_two (π n x), mul_assoc])
    rw [(hπ n).2.2.1, one_mul] at hc
    simpa only [m, pow_one] using hc
  let K (p j : ℕ) := (1 + 1 / b) * ((Nat.stirlingSecond p j : ℝ) / b ^ (p - j))
  have hK (p j : ℕ) : 0 ≤ K p j := by unfold K; positivity
  have hrec (p : ℕ) (hp : 0 < p) (n : ℕ) :
      m (p + 1) n ≤ ((1 + 1 / b) * U) * L n * m p n +
        L n ^ 2 * ∑ j ∈ range p, K p j * m j n := by
    have he := census_critical_quasiStationary_weightedCount_moment_recursion ν a S u
      hν₀ hν hu₀ hu₁ (Nat.zero_lt_succ n) hu h b hb hl hmax heig (hπ n) p hp
    have hd : 1 - ρ n ≤ U / L n :=
      census_critical_quasiStationary_survival_deficit_le ν a S u hν₀ hν hu₀ hu₁
        (Nat.zero_lt_succ n) hu h b hb hl hmax heig (hπ n)
    let Q (j : ℕ) := (Nat.stirlingSecond p j : ℝ) / b ^ (p - j)
    change m (p+1) n ≤ ((n + 1 : ℕ) : ℝ) * (1 + 1 / b) *
      ((1 - ρ n) * m p n + ∑ j ∈ range p, Q j * m j n) at he
    have hm : 0 ≤ m p n := sum_nonneg fun x _ =>
      mul_nonneg ((hπ n).2.1 x).le (pow_nonneg (hcov n x.val).1 _)
    refine he.trans ?_
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) * (1 + 1 / b) *
          ((U / L n) * m p n + ∑ j ∈ range p, Q j * m j n) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hd hm) le_rfl)
          (by positivity)
      _ = _ := by
        rw [← hL₂ n]
        simp_rw [show ∀ j, K p j * m j n = (1 + 1 / b) * (Q j * m j n) by
          intro j; unfold K Q; ring, ← mul_sum]
        field_simp [(hLp n).ne', hb.ne']
  intro p
  obtain ⟨C, hC, hbound⟩ := rootScale_moment_bound L hL m 1 (V / b) ((1 + 1 / b) * U)
    one_pos.le (div_nonneg hV hb.le) (mul_nonneg (by positivity) hU) K hK h0 h1 hrec p
  refine ⟨h none ^ p * C, mul_nonneg (pow_nonneg (hpos none).le _) hC, fun n => ?_⟩
  calc
    _ ≤ ∑ x : LiveCensus (n + 1) A, π n x * (h none * F n x.val) ^ p :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcov n x.val).2.2 _) ((hπ n).2.1 x).le
    _ = h none ^ p * m p n := by unfold m; simp_rw [mul_pow, mul_left_comm (π n _), ← mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg (hpos none).le _)

end Rhone.MarkovChain.HouseOfCards
