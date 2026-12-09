/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs
public import Rhone.MarkovChain.CanningsHeterozygosity

/-! # Neutral Cannings absorption clock -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

theorem countChain_survival_clock (M : CanningsModel N Ω) (k : Fin N)
    (t : ℕ) (i : Fin (N + 1)) :
    ((N : ℝ) - 1) * M.countChain.survival (fixationBoundary N) t i ≤
      (1 - M.offspringVariance k / ((N : ℝ) - 1)) ^ t * ((i : ℝ) * ((N : ℝ) - i)) ∧
    (1 - M.offspringVariance k / ((N : ℝ) - 1)) ^ t * ((i : ℝ) * ((N : ℝ) - i)) ≤
      ((N : ℝ) ^ 2 / 4) * M.countChain.survival (fixationBoundary N) t i := by
  rw [← M.countChain_expectN_hetCount k t i, FinChain.expectN_apply, FinChain.survival]
  have hsplit : ∑ j, M.countChain.stepN t i j * ((j : ℝ) * ((N : ℝ) - j)) =
      ∑ j ∈ (fixationBoundary N)ᶜ,
        M.countChain.stepN t i j * ((j : ℝ) * ((N : ℝ) - j)) := by
    rw [← sum_add_sum_compl (fixationBoundary N)]
    suffices ∑ j ∈ fixationBoundary N,
        M.countChain.stepN t i j * ((j : ℝ) * ((N : ℝ) - j)) = 0 by rw [this, zero_add]
    apply sum_eq_zero
    intro j hj
    rcases mem_fixationBoundary.mp hj with rfl | rfl <;> simp
  rw [hsplit, mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro j hj
    obtain ⟨hj0, hjN⟩ := pos_and_lt_of_notMem_fixationBoundary (mem_compl.mp hj)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
    have hj2 : (1 : ℝ) ≤ (N : ℝ) - (j : ℝ) := by
      have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
      linarith
    rw [mul_comm ((N : ℝ) - 1)]
    apply mul_le_mul_of_nonneg_left _ (M.countChain.stepN_nonneg t i j)
    nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hj2)]
  · apply sum_le_sum
    intro j _
    rw [mul_comm ((N : ℝ) ^ 2 / 4)]
    apply mul_le_mul_of_nonneg_left _ (M.countChain.stepN_nonneg t i j)
    nlinarith [sq_nonneg (2 * (j : ℝ) - N)]

theorem countChain_clock_pos_le_one (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (hM : M.NonDegenerate) (k : Fin N) :
    0 < M.offspringVariance k / ((N : ℝ) - 1) ∧
      M.offspringVariance k / ((N : ℝ) - 1) ≤ 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos := (M.nonDegenerate_iff_offspringVariance_pos k).1 hM
  refine ⟨div_pos hpos (by linarith), ?_⟩
  let i : Fin (N + 1) := ⟨1, by omega⟩
  have h := (M.countChain_survival_clock k 1 i).1
  have h0 : 0 ≤ ((N : ℝ) - 1) * M.countChain.survival (fixationBoundary N) 1 i :=
    mul_nonneg (by linarith) (M.countChain.survival_nonneg _ _ _)
  have h' : 0 ≤ (1 - M.offspringVariance k / ((N : ℝ) - 1)) * ((N : ℝ) - 1) := by
    simpa [i] using h0.trans h
  have := nonneg_of_mul_nonneg_left h' (show (0 : ℝ) < (N : ℝ) - 1 by linarith)
  linarith

theorem countChain_absorbTime_clock (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (hM : M.NonDegenerate) (k : Fin N) (i : Fin (N + 1)) :
    ((N : ℝ) - 1) * M.countChain.absorbTime (fixationBoundary N) i ≤
      ((i : ℝ) * ((N : ℝ) - i)) / (M.offspringVariance k / ((N : ℝ) - 1)) ∧
    ((i : ℝ) * ((N : ℝ) - i)) / (M.offspringVariance k / ((N : ℝ) - 1)) ≤
      ((N : ℝ) ^ 2 / 4) * M.countChain.absorbTime (fixationBoundary N) i := by
  let c := M.offspringVariance k / ((N : ℝ) - 1)
  let H := (i : ℝ) * ((N : ℝ) - i)
  obtain ⟨hc0, hc1⟩ := M.countChain_clock_pos_le_one hN hM k
  change 0 < c at hc0
  change c ≤ 1 at hc1
  have hr0 : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hr1 : 1 - c < 1 := by linarith
  have hs := (canningsChain_absorbing M).isClosedSet.summable_survival (M.countChain_reaches hM) i
  have hg : Summable (fun t : ℕ => (1 - c) ^ t * H) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right _
  have hsum : ∑' t : ℕ, (1 - c) ^ t * H = H / c := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, sub_sub_cancel, div_eq_inv_mul]
  change ((N : ℝ) - 1) * (∑' t, M.countChain.survival (fixationBoundary N) t i) ≤ H / c ∧
    H / c ≤ ((N : ℝ) ^ 2 / 4) * (∑' t, M.countChain.survival (fixationBoundary N) t i)
  rw [← hsum, ← tsum_mul_left, ← tsum_mul_left]
  exact ⟨(hs.mul_left _).tsum_le_tsum (fun t => (M.countChain_survival_clock k t i).1) hg,
    hg.tsum_le_tsum (fun t => (M.countChain_survival_clock k t i).2) (hs.mul_left _)⟩

end Rhone.MarkovChain.CanningsModel
