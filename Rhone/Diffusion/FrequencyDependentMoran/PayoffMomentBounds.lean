/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffPathLaw

/-!
# One-step moment bounds for the payoff Moran chain -/

@[expose] public section

namespace Rhone.Diffusion

open MarkovChain

theorem moranPayoff_moment_bounds
    {w a b c d : ℝ} (h : moranPayoffAdmissible w a b c d)
    {N : ℕ} (hN : 3 ≤ N) (i : Fin (N + 1)) :
    |(moranPayoffChain w a b c d h N).expect (moranFrequency N) i -
        moranFrequency N i| ≤ 1 / (N : ℝ) ∧
      (moranPayoffChain w a b c d h N).expect
        (fun j => (moranFrequency N j - moranFrequency N i) ^ 2) i ≤
          1 / (N : ℝ) ^ 2 ∧
      (moranPayoffChain w a b c d h N).expect
        (fun j => (moranFrequency N j - moranFrequency N i) ^ 4) i ≤
          1 / (N : ℝ) ^ 4 := by
  let C := moranPayoffChain w a b c d h N
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hstep (j : Fin (N + 1)) (hp : C.P i j ≠ 0) :
      |moranFrequency N j - moranFrequency N i| ≤ 1 / (N : ℝ) := by
    have hcases : (j : ℕ) = i ∨ (j : ℕ) = (i : ℕ) + 1 ∨
        (i : ℕ) = (j : ℕ) + 1 := by
      by_contra hnot
      push Not at hnot
      apply hp
      change moranPayoffKernel w a b c d N i j = 0
      simp [moranPayoffKernel, hN, moranPayoffSourceRow, hnot.1, hnot.2.1, hnot.2.2]
    have hdist : |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ≤ 1 := by
      rcases hcases with hji | hji | hij
      · simp [hji]
      · have he : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast hji
        rw [he]
        norm_num
      · have he : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) + 1 := by exact_mod_cast hij
        rw [he]
        norm_num
    unfold moranFrequency
    rw [← sub_div, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right hdist hNR.le
  have hpow (m : ℕ) : C.expect
      (fun j => (moranFrequency N j - moranFrequency N i) ^ m) i ≤
        (1 / (N : ℝ)) ^ m := by
    rw [FinChain.expect_apply]
    calc
      _ ≤ ∑ j, C.P i j * (1 / (N : ℝ)) ^ m := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hp : C.P i j = 0
        · simp [hp]
        · apply mul_le_mul_of_nonneg_left _ (C.nonneg i j)
          exact (le_abs_self _).trans (by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hstep j hp) m)
      _ = (1 / (N : ℝ)) ^ m := by rw [← Finset.sum_mul, C.row_sum]; ring
  have hmean : C.expect (moranFrequency N) i - moranFrequency N i =
      ∑ j, C.P i j * (moranFrequency N j - moranFrequency N i) := by
    rw [FinChain.expect_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, C.row_sum, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · change |C.expect (moranFrequency N) i - moranFrequency N i| ≤ _
    rw [hmean]
    calc
      _ ≤ ∑ j, |C.P i j * (moranFrequency N j - moranFrequency N i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, C.P i j * (1 / (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hp : C.P i j = 0
        · simp [hp]
        · rw [abs_mul, abs_of_nonneg (C.nonneg i j)]
          exact mul_le_mul_of_nonneg_left (hstep j hp) (C.nonneg i j)
      _ = 1 / (N : ℝ) := by rw [← Finset.sum_mul, C.row_sum]; ring
  · simpa only [one_div_pow] using hpow 2
  · simpa only [one_div_pow] using hpow 4

end Rhone.Diffusion
