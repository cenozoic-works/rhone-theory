/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.BinomialPoissonFilterLimit
public import Rhone.MarkovChain.HouseOfCards.PositiveCountKernelUnique
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Uniqueness of the finite-mean Poisson count QSD by size bias -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

def IsPoissonCountQSD (m : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ p 0 = 0 ∧ Summable p ∧ (∑' k, p k) = 1 ∧
    (Summable (fun k => p k * (k : ℝ))) ∧
    ∀ j, 0 < j → Summable (fun k => p k * poissonCountWeight (m * (k : ℝ)) j) ∧
      (∑' k, p k * poissonCountWeight (m * (k : ℝ)) j) = m * p j

theorem poissonCountWeight_summable (μ : ℝ) : Summable (poissonCountWeight μ) := by
  unfold poissonCountWeight
  simp_rw [mul_div_assoc]
  exact (Real.summable_pow_div_factorial μ).mul_left _

theorem poissonCountWeight_tsum (μ : ℝ) : (∑' j, poissonCountWeight μ j) = 1 := by
  unfold poissonCountWeight
  simp_rw [mul_div_assoc, tsum_mul_left]
  have he : Real.exp μ = ∑' j : ℕ, μ ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← he, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem poissonCountWeight_pos {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    0 < poissonCountWeight μ j :=
  div_pos (mul_pos (Real.exp_pos _) (pow_pos hμ _)) (by exact_mod_cast j.factorial_pos)

private theorem poissonCountWeight_shift_mul (μ : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * poissonCountWeight μ (j + 1) = μ * poissonCountWeight μ j := by
  unfold poissonCountWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hj : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp

def poissonCountSizeBiased (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (p (n + 1) * ((n + 1 : ℕ) : ℝ)) / ∑' k : ℕ, p (k + 1) * ((k + 1 : ℕ) : ℝ)

private theorem sizeBiasMean_pos {p : ℕ → ℝ} (hpos : ∀ k, 0 ≤ p k) (hzero : p 0 = 0)
    (hp : Summable p) (hnorm : (∑' k, p k) = 1) (hmean : Summable (fun k => p k * (k : ℝ))) :
    0 < ∑' k : ℕ, p (k + 1) * ((k + 1 : ℕ) : ℝ) := by
  have hsum : Summable (fun k : ℕ => p (k + 1) * ((k + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hmean
  have htail : (∑' k : ℕ, p (k + 1)) = 1 := by
    have hh := hp.sum_add_tsum_nat_add 1
    simpa only [sum_range_one, hzero, zero_add, hnorm] using hh
  have hmass : 1 ≤ ∑' k : ℕ, p (k + 1) * ((k + 1 : ℕ) : ℝ) := by
    rw [← htail]
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr hp) hsum
    intro k
    exact le_mul_of_one_le_right (hpos _) (by exact_mod_cast Nat.succ_pos k)
  exact zero_lt_one.trans_le hmass

theorem poissonCountSizeBiased_stationary {m : ℝ} (hm : 0 < m)
    {p : ℕ → ℝ} (hp : IsPoissonCountQSD m p) :
    (∀ j, 0 ≤ poissonCountSizeBiased p j) ∧ Summable (poissonCountSizeBiased p) ∧
      (∑' j, poissonCountSizeBiased p j) = 1 ∧
      ∀ j, (∑' i, poissonCountSizeBiased p i *
        poissonCountWeight (m * ((i + 1 : ℕ) : ℝ)) j) = poissonCountSizeBiased p j := by
  obtain ⟨hpos, hzero, hsum, hnorm, hmean, hcols⟩ := hp
  let T (k : ℕ) := p (k + 1) * ((k + 1 : ℕ) : ℝ)
  let B := ∑' k, T k
  have hB : 0 < B := sizeBiasMean_pos hpos hzero hsum hnorm hmean
  have hT : Summable T := (summable_nat_add_iff 1).mpr hmean
  have hTpos (k : ℕ) : 0 ≤ T k := mul_nonneg (hpos _) (Nat.cast_nonneg _)
  have hnormT : (∑' j, T j / B) = 1 := by rw [tsum_div_const]; exact div_self hB.ne'
  refine ⟨fun j => div_nonneg (hTpos j) hB.le, hT.div_const B, hnormT, ?_⟩
  intro j
  let K (k : ℕ) := poissonCountWeight (m * ((k + 1 : ℕ) : ℝ)) j
  obtain ⟨hs, hcol⟩ := hcols (j + 1) (Nat.succ_pos j)
  have hshift := hs.sum_add_tsum_nat_add 1
  simp only [sum_range_one, hzero, zero_mul, zero_add] at hshift
  have he (k : ℕ) :
      m * (T k * K k) = ((j + 1 : ℕ) : ℝ) *
      (p (k + 1) * poissonCountWeight (m * ((k + 1 : ℕ) : ℝ)) (j + 1)) := by
    calc
      _ = p (k + 1) * ((m * ((k + 1 : ℕ) : ℝ)) * K k) := by unfold T; ring
      _ = _ := by
        rw [← poissonCountWeight_shift_mul]
        ring
  have hTrow : (∑' k, T k * K k) = T j := by
    apply mul_left_cancel₀ hm.ne'
    rw [← tsum_mul_left]
    simp_rw [he]
    rw [tsum_mul_left, hshift, hcol]
    unfold T
    ring
  change (∑' k, T k / B * K k) = T j / B
  simp_rw [div_mul_eq_mul_div, tsum_div_const, hTrow]

private theorem poissonCountSizeBiased_injective {m : ℝ} {p q : ℕ → ℝ}
    (hp : IsPoissonCountQSD m p) (hq : IsPoissonCountQSD m q)
    (h : poissonCountSizeBiased p = poissonCountSizeBiased q) : p = q := by
  obtain ⟨hp₀, hpz, hps, hp₁, hpm, _⟩ := hp
  obtain ⟨hq₀, hqz, hqs, hq₁, hqm, _⟩ := hq
  let P := ∑' k : ℕ, p (k + 1) * ((k + 1 : ℕ) : ℝ)
  let Q := ∑' k : ℕ, q (k + 1) * ((k + 1 : ℕ) : ℝ)
  have hP : 0 < P := sizeBiasMean_pos hp₀ hpz hps hp₁ hpm
  have hQ : 0 < Q := sizeBiasMean_pos hq₀ hqz hqs hq₁ hqm
  have hc (n : ℕ) : p n / P = q n / Q := by
    cases n with
    | zero => rw [hpz, hqz, zero_div, zero_div]
    | succ n =>
      have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hh := congrFun h n
      change p (n + 1) * ((n + 1 : ℕ) : ℝ) / P = q (n + 1) * ((n + 1 : ℕ) : ℝ) / Q at hh
      apply mul_right_cancel₀ hn
      simpa only [div_mul_eq_mul_div] using hh
  have hmean : (1 : ℝ) / P = 1 / Q := calc
    _ = ∑' n, p n / P := by rw [tsum_div_const, hp₁]
    _ = ∑' n, q n / Q := tsum_congr hc
    _ = _ := by rw [tsum_div_const, hq₁]
  have hPQ : P = Q := by
    have hh := (div_eq_div_iff hP.ne' hQ.ne').mp hmean
    simpa only [one_mul] using hh.symm
  funext n
  have hh := hc n
  rw [← hPQ] at hh
  exact (div_left_inj' hP.ne').mp hh

theorem isPoissonCountQSD_unique {m : ℝ} (hm : 0 < m) {p q : ℕ → ℝ}
    (hp : IsPoissonCountQSD m p) (hq : IsPoissonCountQSD m q) : p = q := by
  obtain ⟨hp₀, hps, hp₁, hpt⟩ := poissonCountSizeBiased_stationary hm hp
  obtain ⟨hq₀, hqs, hq₁, hqt⟩ := poissonCountSizeBiased_stationary hm hq
  let K (i j : ℕ) := poissonCountWeight (m * ((i + 1 : ℕ) : ℝ)) j
  apply poissonCountSizeBiased_injective hp hq
  exact stationary_countKernel_unique K
    (fun i j => poissonCountWeight_pos (mul_pos hm (by exact_mod_cast Nat.succ_pos i)) j)
    (fun _ => poissonCountWeight_summable _) (fun _ => poissonCountWeight_tsum _)
    _ _ hp₀ hq₀ hps hqs hp₁ hq₁ hpt hqt

end Rhone.MarkovChain
