/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.DiploidSelection
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs

/-! # Fixation and absorption in the diploid Wright–Fisher allele-count model -/

@[expose] public section

namespace Rhone.MarkovChain

open Rhone.Dynamics

private theorem diploidSelStep_bounds {a b c p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    selStep a b c p ∈ Set.Icc 0 1 ∧
      (0 < p → p < 1 → 0 < selStep a b c p ∧ selStep a b c p < 1) := by
  let A := p ^ 2 * a
  let B := p * (1 - p) * b
  let C := (1 - p) ^ 2 * c
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) ha.le
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hp hq) hb
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hc.le
  have hAp (h : 0 < p) : 0 < A := mul_pos (pow_pos h _) ha
  have hCp (h : p < 1) : 0 < C := mul_pos (pow_pos (sub_pos.mpr h) _) hc
  have hden : 0 < A + B + (B + C) := by
    rcases lt_or_eq_of_le hp' with h | h
    · linarith [hCp h]
    · linarith [hAp (h ▸ zero_lt_one)]
  have hsel : selStep a b c p = (A + B) / (A + B + (B + C)) := by
    unfold selStep
    congr 1
    unfold A B C meanFit
    ring
  rw [hsel]
  exact ⟨⟨div_nonneg (add_nonneg hA hB) hden.le, (div_le_one hden).2 (by linarith)⟩,
    fun h0 h1 => ⟨div_pos (by linarith [hAp h0]) hden, (div_lt_one hden).2
      (by linarith [hCp h1])⟩⟩

noncomputable def diploidSelectedCountChain (N : ℕ) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) : FinChain (Fin (2 * N + 1)) where
  P i j := binomRow (2 * N) (selStep a b c ((i : ℝ) / (2 * N : ℕ))) j
  nonneg i j := by
    have hi : (i : ℝ) / (2 * N : ℕ) ≤ 1 := by
      by_cases hN : N = 0
      · simp [hN]
      · exact (div_le_one (by positivity : (0 : ℝ) < (2 * N : ℕ))).2
          (by exact_mod_cast Fin.is_le i)
    have h := (diploidSelStep_bounds ha hb hc (by positivity) hi).1
    exact binomRow_nonneg h.1 h.2 j
  row_sum i := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_binomRow _ _

theorem diploidSelectedCountChain_boundary {N : ℕ} (hN : 0 < N) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    (diploidSelectedCountChain N a b c ha hb hc).IsAbsorbingSet (fixationBoundary (2 * N)) ∧
      (diploidSelectedCountChain N a b c ha hb hc).Reaches (fixationBoundary (2 * N)) := by
  refine binomChain_boundary (by omega) _ (selStep a b c) (fun _ _ => rfl) ?_ ?_ ?_
  · simp [selStep, meanFit]
  · simp [selStep, meanFit, ha.ne']
  · intro x h0 h1
    exact (diploidSelStep_bounds ha hb hc h0.le h1.le).2 h0 h1

theorem fixation_prob_wf_diploid_selection (N : ℕ) (hN : 0 < N) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    FixationProbSpec (diploidSelectedCountChain N a b c ha hb hc) {Fin.last (2 * N)} {0} :=
  let h := diploidSelectedCountChain_boundary hN a b c ha hb hc
  fixation_of_boundary (by omega) h.1 h.2

theorem fixation_time_mean_wf_diploid_selection (N : ℕ) (hN : 0 < N) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    MeanTimeSpec (diploidSelectedCountChain N a b c ha hb hc) (fixationBoundary (2 * N)) :=
  let h := diploidSelectedCountChain_boundary hN a b c ha hb hc
  mean_of_boundary h.1 h.2

theorem fixation_time_variance_wf_diploid_selection (N : ℕ) (hN : 0 < N) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    VarianceSpec (diploidSelectedCountChain N a b c ha hb hc) (fixationBoundary (2 * N)) :=
  let h := diploidSelectedCountChain_boundary hN a b c ha hb hc
  variance_of_boundary h.1 h.2

theorem fixation_time_conditional_wf_diploid_selection (N : ℕ) (hN : 0 < N) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    ConditionalTimeSpec (diploidSelectedCountChain N a b c ha hb hc) {Fin.last (2 * N)} {0} :=
  let h := diploidSelectedCountChain_boundary hN a b c ha hb hc
  conditional_of_boundary h.1 h.2

theorem diploidSelectedCountChain_one_example :
    let C := diploidSelectedCountChain 1 3 0 1 (by norm_num) (by norm_num) (by norm_num)
    C.P 1 0 = 1 / 16 ∧ C.P 1 1 = 3 / 8 ∧ C.P 1 2 = 9 / 16 := by
  norm_num [diploidSelectedCountChain, binomRow, selStep, meanFit]

theorem diploid_zero_fixed_fitness_row {N : ℕ} (hN : 0 < N) (b c : ℝ) :
    binomRow (2 * N) (selStep 0 b c 1) (2 * N) = 0 := by
  have h : 2 * N ≠ 0 := by omega
  simp [binomRow, selStep, meanFit, zero_pow h]

end Rhone.MarkovChain
