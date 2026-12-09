/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationChain

/-!
# Uniform moment bounds for binomial chains -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MarkovChain

theorem binomialChain_moment_bounds
    (C : ∀ N : ℕ, FinChain (Fin (N + 1))) (q : ℕ → ℝ → ℝ)
    (hq : ∀ N : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, q N x ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ (N : ℕ) (i j : Fin (N + 1)),
      (C N).P i j = binomRow N (q N (((i : ℕ) : ℝ) / N)) (j : ℕ))
    (B : ℝ) (hB : 0 ≤ B)
    (hshift : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |q N x - x| ≤ B / N) :
    (∀ᶠ N : ℕ in atTop, ∀ i : Fin (N + 1),
      |(C N).expect (fun j => ((j : ℕ) : ℝ) / N) i - ((i : ℕ) : ℝ) / N| ≤ B / N) ∧
    (∀ᶠ N : ℕ in atTop, ∀ i : Fin (N + 1),
      (C N).expect (fun j => (((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) ^ 2) i ≤
        (1 / 4 + B ^ 2) / N) ∧
    (∀ᶠ N : ℕ in atTop, ∀ i : Fin (N + 1),
      (C N).expect (fun j => (((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) ^ 4) i ≤
        (3 / 2 + 8 * B ^ 4) / (N : ℝ) ^ 2) := by
  have hexpect (N : ℕ) (i : Fin (N + 1)) (f : ℕ → ℝ) :
      (C N).expect (fun j => f (j : ℕ)) i =
        ∑ j ∈ range (N + 1), binomRow N (q N (((i : ℕ) : ℝ) / N)) j * f j := by
    rw [FinChain.expect_apply]
    simp_rw [hC]
    exact Fin.sum_univ_eq_sum_range (fun j => binomRow N (q N (((i : ℕ) : ℝ) / N)) j * f j) _
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hshift, eventually_ge_atTop 1] with N hs hN i
    let x : ℝ := ((i : ℕ) : ℝ) / N
    rw [hexpect N i (fun j => (j : ℝ) / N)]
    change |(∑ j ∈ range (N + 1), binomRow N (q N x) j * ((j : ℝ) / N)) - x| ≤ _
    have hmean : (∑ j ∈ range (N + 1), binomRow N (q N x) j * ((j : ℝ) / N)) - x =
        q N x - x := by
      calc
        _ = ∑ j ∈ range (N + 1), binomRow N (q N x) j * ((j : ℝ) / N - x) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_binomRow, one_mul]
        _ = q N x - x := sum_binomRow_freq_sub hN (q N x) x
    rw [hmean]
    exact hs x (freq_mem_Icc hN i)
  · filter_upwards [hshift, eventually_ge_atTop 1] with N hs hN i
    let x : ℝ := ((i : ℕ) : ℝ) / N
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc hN i
    have hqN := hq N x hx
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (0 : ℝ) < N := by linarith
    have hden : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hsq : (q N x - x) ^ 2 ≤ B ^ 2 / (N : ℝ) ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg (q N x - x)) (div_nonneg hB hNp.le)).2 (hs x hx)
      simpa only [sq_abs, div_pow] using h
    have hshift2 : (q N x - x) ^ 2 ≤ B ^ 2 / N :=
      hsq.trans (div_le_div_of_nonneg_left (sq_nonneg B) hNp hden)
    have hvar : q N x * (1 - q N x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (q N x - 1 / 2)]
    rw [hexpect N i (fun j => ((j : ℝ) / N - x) ^ 2), sum_binomRow_freq_sub_sq hN]
    change q N x * (1 - q N x) / N + (q N x - x) ^ 2 ≤ (1 / 4 + B ^ 2) / N
    calc
      _ ≤ (1 / 4) / N + B ^ 2 / N :=
        add_le_add (div_le_div_of_nonneg_right hvar hNp.le) hshift2
      _ = (1 / 4 + B ^ 2) / N := by ring
  · filter_upwards [hshift, eventually_ge_atTop 1] with N hs hN i
    let x : ℝ := ((i : ℕ) : ℝ) / N
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc hN i
    have hqN := hq N x hx
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (0 : ℝ) < N := by linarith
    have hN2p : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNp
    have hden : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
      have hNN : 0 ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) hNN]
    have hpow : (q N x - x) ^ 4 ≤ B ^ 4 / (N : ℝ) ^ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg (q N x - x)) (hs x hx) 4
      simpa only [pow_abs, abs_of_nonneg (show 0 ≤ (q N x - x) ^ 4 by positivity), div_pow] using h
    have hshift4 : (q N x - x) ^ 4 ≤ B ^ 4 / (N : ℝ) ^ 2 :=
      hpow.trans (div_le_div_of_nonneg_left (by positivity) hN2p hden)
    rw [hexpect N i (fun j => ((j : ℝ) / N - x) ^ 4)]
    change (∑ j ∈ range (N + 1), binomRow N (q N x) j * ((j : ℝ) / N - x) ^ 4) ≤ _
    calc
      _ ≤ 8 * (3 / (16 * (N : ℝ) ^ 2) + (q N x - x) ^ 4) :=
        sum_binomRow_freq_sub_pow_four_shift_le hN hqN x
      _ ≤ 8 * (3 / (16 * (N : ℝ) ^ 2) + B ^ 4 / (N : ℝ) ^ 2) := by gcongr
      _ = (3 / 2 + 8 * B ^ 4) / (N : ℝ) ^ 2 := by ring

end Rhone.Diffusion
