/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.DecreaseRates
public import Rhone.Coalescent.Lambda.CDILambdaPotential

/-! # Quadratic comparison of Lambda decrease rates -/

@[expose] public section

open MeasureTheory Finset
open Rhone.Coalescent.ExchangeablePartition

namespace Rhone.Coalescent

theorem decreaseRate_quadratic_gap (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    ((b : ℝ) + 1) * decreaseRate (lambdaRate Λ) b -
      ((b : ℝ) - 1) * decreaseRate (lambdaRate Λ) (b + 1) =
      ∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 2) * ((b + 1).choose k : ℝ) *
        lambdaRate Λ (b + 1) k := by
  classical
  let D : ℝ := ∑ k ∈ Icc 2 (b + 1), (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 1) k
  have hrec : decreaseRate (lambdaRate Λ) (b + 1) = decreaseRate (lambdaRate Λ) b + D :=
    decreaseRate_succ Λ hΛ b hb
  have hcomb : ((b : ℝ) + 1) * D =
      ∑ k ∈ Icc 2 (b + 1), (k : ℝ) * ((b + 1).choose k : ℝ) *
        lambdaRate Λ (b + 1) k := by
    dsimp only [D]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk1 : k - 1 + 1 = k := by have := (mem_Icc.mp hk).1; omega
    have hnat := Nat.add_one_mul_choose_eq b (k - 1)
    rw [hk1] at hnat
    have hreal : ((b : ℝ) + 1) * (b.choose (k - 1) : ℝ) =
        (k : ℝ) * ((b + 1).choose k : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at h
      nlinarith
    calc ((b : ℝ) + 1) * ((b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 1) k)
        = (((b : ℝ) + 1) * (b.choose (k - 1) : ℝ)) * lambdaRate Λ (b + 1) k := by ring
      _ = _ := by rw [hreal]
  have hweighted :
      2 * decreaseRate (lambdaRate Λ) (b + 1) - ((b : ℝ) + 1) * D =
      ∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 2) * ((b + 1).choose k : ℝ) *
        lambdaRate Λ (b + 1) k := by
    rw [decreaseRate, Finset.mul_sum, hcomb, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    ring
  calc ((b : ℝ) + 1) * decreaseRate (lambdaRate Λ) b -
        ((b : ℝ) - 1) * decreaseRate (lambdaRate Λ) (b + 1)
      = 2 * decreaseRate (lambdaRate Λ) (b + 1) - ((b : ℝ) + 1) * D := by
        rw [hrec]
        ring
    _ = _ := hweighted

theorem decreaseRate_quadratic_step (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (b : ℕ) (hb : 1 ≤ b) :
    ((b : ℝ) - 1) * decreaseRate (lambdaRate Λ) (b + 1) ≤
      ((b : ℝ) + 1) * decreaseRate (lambdaRate Λ) b := by
  have hgap := decreaseRate_quadratic_gap Λ hΛ b hb
  have hnonneg : 0 ≤ ∑ k ∈ Icc 2 (b + 1), ((k : ℝ) - 2) *
      ((b + 1).choose k : ℝ) * lambdaRate Λ (b + 1) k := by
    apply sum_nonneg
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (lambdaRate_nonneg _ _)
  linarith

theorem decreaseRate_div_quadratic_antitone (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (c b : ℕ) (hc : 2 ≤ c) (hcb : c ≤ b) :
    decreaseRate (lambdaRate Λ) b / ((b : ℝ) * ((b : ℝ) - 1)) ≤
      decreaseRate (lambdaRate Λ) c / ((c : ℝ) * ((c : ℝ) - 1)) := by
  induction b, hcb using Nat.le_induction with
  | base => exact le_rfl
  | succ b hcb ih =>
    apply le_trans _ ih
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hc.trans hcb
    have hpos : 0 < (b : ℝ) := by linarith
    have hprev : 0 < (b : ℝ) * ((b : ℝ) - 1) := mul_pos hpos (by linarith)
    have hnext : 0 < ((b : ℝ) + 1) * (b : ℝ) := by positivity
    have hstep := decreaseRate_quadratic_step Λ hΛ b (by omega)
    have hmul := mul_le_mul_of_nonneg_left hstep hpos.le
    push_cast
    rw [show (b : ℝ) + 1 - 1 = b by ring]
    apply (div_le_div_iff₀ hnext hprev).mpr
    convert hmul using 1 <;> ring

theorem decreaseRate_quadratic_comparison (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (c b : ℕ) (hc : 2 ≤ c) (hcb : c ≤ b) :
    decreaseRate (lambdaRate Λ) b ≤
      (((b : ℝ) * ((b : ℝ) - 1)) / ((c : ℝ) * ((c : ℝ) - 1))) *
        decreaseRate (lambdaRate Λ) c := by
  have hratio := decreaseRate_div_quadratic_antitone Λ hΛ c b hc hcb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hc.trans hcb
  have hpos : 0 < (b : ℝ) * ((b : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have h := (div_le_iff₀ hpos).mp hratio
  convert h using 1
  ring

theorem decreaseRate_le_eight_of_le_twice (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (c b : ℕ) (hc : 2 ≤ c) (hcb : c ≤ b)
    (hhalf : b ≤ 2 * c) :
    decreaseRate (lambdaRate Λ) b ≤ 8 * decreaseRate (lambdaRate Λ) c := by
  have hcomp := decreaseRate_quadratic_comparison Λ hΛ c b hc hcb
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hbc : (b : ℝ) ≤ 2 * c := by exact_mod_cast hhalf
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hc.trans hcb
  have hcpos : 0 < (c : ℝ) * ((c : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hratio : (b : ℝ) * ((b : ℝ) - 1) / ((c : ℝ) * ((c : ℝ) - 1)) ≤ 8 := by
    apply (div_le_iff₀ hcpos).mpr
    nlinarith
  exact hcomp.trans (mul_le_mul_of_nonneg_right hratio (decreaseRate_lambda_nonneg Λ c))

theorem decreaseRate_small_drop_reciprocal_bound (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : ∀ n, 2 ≤ n → 0 < decreaseRate (lambdaRate Λ) n)
    (c b : ℕ) (hc : 2 ≤ c) (hcb : c ≤ b) (hhalf : b ≤ 2 * c) :
    reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1 b -
      reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1 c ≤
        8 * ((b - c : ℕ) : ℝ) / decreaseRate (lambdaRate Λ) b := by
  classical
  have hsub : Icc 2 c ⊆ Icc 2 b := Icc_subset_Icc_right hcb
  have hdiff : Icc 2 b \ Icc 2 c = Icc (c + 1) b := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    omega
  have hsum : reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1 b -
      reciprocalDescentPotential (decreaseRate (lambdaRate Λ)) 1 c =
      ∑ j ∈ Icc (c + 1) b, 1 / decreaseRate (lambdaRate Λ) j := by
    simp only [reciprocalDescentPotential, Nat.reduceAdd]
    rw [← sum_sdiff_eq_sub hsub, hdiff]
  rw [hsum]
  have hterm : ∀ j ∈ Icc (c + 1) b, 1 / decreaseRate (lambdaRate Λ) j ≤
      8 / decreaseRate (lambdaRate Λ) b := by
    intro j hj
    have hjb := (mem_Icc.mp hj).2
    have hjc := (mem_Icc.mp hj).1
    have hj2 : 2 ≤ j := by omega
    apply (div_le_div_iff₀ (hpos j hj2) (hpos b (hc.trans hcb))).mpr
    simpa only [one_mul] using decreaseRate_le_eight_of_le_twice Λ hΛ j b hj2 hjb
      (by omega)
  have hsumle := Finset.sum_le_sum hterm
  have hcard : (Icc (c + 1) b).card = b - c := by
    rw [Nat.card_Icc]
    omega
  have hsumconst : (∑ _j ∈ Icc (c + 1) b, 8 / decreaseRate (lambdaRate Λ) b) =
      8 * ((b - c : ℕ) : ℝ) / decreaseRate (lambdaRate Λ) b := by
    rw [sum_const, hcard, nsmul_eq_mul]
    ring
  rw [hsumconst] at hsumle
  exact hsumle

theorem decreaseRate_div_choose_two_antitone (Λ : Measure ℝ)
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (c b : ℕ) (hc : 2 ≤ c) (hcb : c ≤ b) :
    decreaseRate (lambdaRate Λ) b / (b.choose 2 : ℝ) ≤
      decreaseRate (lambdaRate Λ) c / (c.choose 2 : ℝ) := by
  have h := mul_le_mul_of_nonneg_left
    (decreaseRate_div_quadratic_antitone Λ hΛ c b hc hcb) (by norm_num : (0 : ℝ) ≤ 2)
  rw [Nat.cast_choose_two, Nat.cast_choose_two, div_div_eq_mul_div, div_div_eq_mul_div]
  convert h using 1 <;> ring

end Rhone.Coalescent
