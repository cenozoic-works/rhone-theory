/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CountPoisson
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.GeomSum

/-! # Mutation-driven exits and founder size in a two-type population -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset
open scoped Topology

private theorem one_sub_mul_le_pow_one_sub {p : ℝ} (hp : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  simpa only [mul_neg, ← sub_eq_add_neg] using
    (one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p) n)

private theorem exit_bounds {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    (1 - (n : ℝ) * p) * ((n : ℝ) * p) ≤ 1 - (1 - p) ^ n ∧
      1 - (1 - p) ^ n ≤ (n : ℝ) * p := by
  have hgeom : (∑ i ∈ range n, (1 - p) ^ i) * p = 1 - (1 - p) ^ n := by
    simpa using geom_sum_mul_neg (1 - p) n
  rw [← hgeom]
  constructor
  · have hl : (∑ _ ∈ range n, (1 - (n : ℝ) * p)) ≤ ∑ i ∈ range n, (1 - p) ^ i := by
      apply sum_le_sum
      intro i hi
      have hin : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hi).le
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hin hp) _).trans
        (one_sub_mul_le_pow_one_sub hp₁ i)
    simp only [sum_const, card_range, nsmul_eq_mul] at hl
    rw [show (1 - (n : ℝ) * p) * ((n : ℝ) * p) = ((n : ℝ) * (1 - (n : ℝ) * p)) * p by ring]
    exact mul_le_mul_of_nonneg_right hl hp
  · have hu : (∑ i ∈ range n, (1 - p) ^ i) ≤ ∑ _ ∈ range n, (1 : ℝ) :=
      sum_le_sum fun i _ => pow_le_one₀ (sub_nonneg.2 hp₁) (sub_le_self 1 hp)
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hu
    exact mul_le_mul_of_nonneg_right hu hp

theorem tendsto_twoType_exit_div {ε : ℕ → ℝ}
    (hε : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1)
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (1 - (1 - ε N) ^ N) / ((N : ℝ) * ε N)) atTop (𝓝 1) := by
  have hl : Tendsto (fun N : ℕ => 1 - (N : ℝ) * ε N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hε, eventually_ge_atTop 1] with N hN hN₁
    have hp : 0 < (N : ℝ) * ε N :=
      mul_pos (by exact_mod_cast (show 0 < N by omega)) hN.1
    exact (le_div_iff₀ hp).2 (exit_bounds hN.1.le hN.2).1
  · filter_upwards [hε, eventually_ge_atTop 1] with N hN hN₁
    have hp : 0 < (N : ℝ) * ε N :=
      mul_pos (by exact_mod_cast (show 0 < N by omega)) hN.1
    exact (div_le_iff₀ hp).2 (by simpa using (exit_bounds hN.1.le hN.2).2)

theorem tendsto_twoType_single_founder_given_exit {ε : ℕ → ℝ}
    (hε : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1)
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => binomRow N (ε N) 1 / (1 - (1 - ε N) ^ N)) atTop (𝓝 1) := by
  have hl : Tendsto (fun N : ℕ => 1 - (N : ℝ) * ε N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  have hpow : Tendsto (fun N : ℕ => (1 - ε N) ^ (N - 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [hε] with N hN
      have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hle hN.1.le) _).trans
        (one_sub_mul_le_pow_one_sub hN.2 (N - 1))
    · filter_upwards [hε] with N hN
      exact pow_le_one₀ (sub_nonneg.2 hN.2) (sub_le_self 1 hN.1.le)
  have hdiv := hpow.div (tendsto_twoType_exit_div hε hc) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun N => ?_
  change _ / ((1 - (1 - ε N) ^ N) / ((N : ℝ) * ε N)) = _
  rw [div_div_eq_mul_div, binomRow, Nat.choose_one_right, pow_one]
  ac_rfl

theorem tendsto_twoType_founder_path
    {w ρ ε : ℕ → ℝ} {φ r : ℝ} (hφ : 0 < φ)
    (hw : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hε : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1)
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    {m : ℕ} (path : Fin (m + 1) → ℕ) (hfirst : path 0 = 1) :
    let rate (j : ℕ) := r * (j * φ / (1 + j * φ))
    Tendsto (fun N : ℕ => binomRow N (ε N) (path 0) / (1 - (1 - ε N) ^ N) *
      ∏ i : Fin m, binomRow N (highChildProb N (w N) (ρ N) (ε N) (path i.castSucc))
        (path i.succ)) atTop
      (𝓝 (∏ i : Fin m, Real.exp (-rate (path i.castSucc)) *
        (rate (path i.castSucc)) ^ (path i.succ) / (path i.succ).factorial)) := by
  dsimp
  rw [hfirst]
  have hprod := tendsto_finsetProd univ fun (i : Fin m) _ =>
    tendsto_twoTypeCountRow_poisson hφ hw hρ hc (path i.castSucc) (path i.succ)
  simpa only [one_mul] using (tendsto_twoType_single_founder_given_exit hε hc).mul hprod

end Rhone.MarkovChain
