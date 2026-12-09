/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisherGeneratorLimitMoments
public import Rhone.Analysis.WrightFisherGeneratorLimitTaylor

/-!
# Uniform generator error for binomial sampling -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

theorem binomial_generator_error_le {f f' f'' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f' (f'' x) (Set.Icc 0 1) x)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f'' x - f'' y| ≤ L * |x - y|)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |(N : ℝ) *
        ((∑ j ∈ range (N + 1), Rhone.MarkovChain.binomRow N q j * f ((j : ℝ) / N))
          - f q) - q * (1 - q) / 2 * f'' q| ≤
      7 * L / (192 * Real.sqrt (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
  have hL0 : 0 ≤ L := by
    have h := hL 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h' : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h', mul_one] at h
    exact (abs_nonneg _).trans h
  have hfreq : ∀ j ∈ range (N + 1), (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    exact freq_mem_Icc hN ⟨j, mem_range.mp hj⟩
  have hP0 : ∀ j, 0 ≤ binomRow N q j := binomRow_nonneg hq.1 hq.2
  have hP1 : ∑ j ∈ range (N + 1), binomRow N q j = 1 := sum_binomRow N q
  have hE1 : ∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - q) = 0 := by
    have h := sum_binomRow_freq_sub_pow hN q 1
    simpa only [pow_one, sum_binomRow_central, zero_div] using h
  have hE2 : ∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - q) ^ 2 =
      q * (1 - q) / N := by
    rw [sum_binomRow_freq_sub_pow hN, sum_binomRow_central_sq]
    field_simp
  have hE3 := sum_binomRow_abs_freq_sub_cube_le hN hq.1 hq.2
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℝ, ∀ j, R j =
      f ((j : ℝ) / N) - f q - f' q * ((j : ℝ) / N - q)
        - f'' q / 2 * ((j : ℝ) / N - q) ^ 2 := ⟨_, fun _ => rfl⟩
  have hR : ∀ j ∈ range (N + 1), |R j| ≤ L / 6 * |(j : ℝ) / N - q| ^ 3 := by
    intro j hj
    rw [hRdef]
    exact Analysis.abs_taylor_two_remainder_le hf hf' hL hq (hfreq j hj)
  have hdecomp : ∑ j ∈ range (N + 1), binomRow N q j * R j =
      ∑ j ∈ range (N + 1), binomRow N q j * f ((j : ℝ) / N)
        - f q * ∑ j ∈ range (N + 1), binomRow N q j
        - f' q * ∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - q)
        - f'' q / 2 * ∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - q) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [hRdef]; ring
  have hid : (N : ℝ) *
      ((∑ j ∈ range (N + 1), binomRow N q j * f ((j : ℝ) / N)) - f q)
      - q * (1 - q) / 2 * f'' q =
      N * ∑ j ∈ range (N + 1), binomRow N q j * R j := by
    rw [hdecomp, hP1, hE1, hE2]
    field_simp
    ring
  rw [hid, abs_mul, abs_of_nonneg hNpos.le]
  have hsum : |∑ j ∈ range (N + 1), binomRow N q j * R j| ≤
      L / 6 * ∑ j ∈ range (N + 1), binomRow N q j * |(j : ℝ) / N - q| ^ 3 := by
    calc |∑ j ∈ range (N + 1), binomRow N q j * R j| ≤
        ∑ j ∈ range (N + 1), |binomRow N q j * R j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (N + 1), L / 6 * (binomRow N q j * |(j : ℝ) / N - q| ^ 3) := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (hP0 j)]
          calc binomRow N q j * |R j| ≤
              binomRow N q j * (L / 6 * |(j : ℝ) / N - q| ^ 3) :=
                mul_le_mul_of_nonneg_left (hR j hj) (hP0 j)
            _ = L / 6 * (binomRow N q j * |(j : ℝ) / N - q| ^ 3) := by ring
      _ = L / 6 * ∑ j ∈ range (N + 1), binomRow N q j * |(j : ℝ) / N - q| ^ 3 := by
          rw [mul_sum]
  calc (N : ℝ) * |∑ j ∈ range (N + 1), binomRow N q j * R j|
      ≤ N * (L / 6 * (7 / (32 * (N * Real.sqrt (N : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) hNpos.le
        exact mul_le_mul_of_nonneg_left hE3 (by positivity)
    _ = 7 * L / (192 * Real.sqrt (N : ℝ)) := by
        field_simp
        ring

end Rhone.Diffusion
