/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1

/-! # Uniform moment bounds from a critical recursion -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

theorem rootScale_moment_bound (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (m : ℕ → ℕ → ℝ) (C₀ C₁ U : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U)
    (K : ℕ → ℕ → ℝ) (hK : ∀ p j, 0 ≤ K p j)
    (hbase₀ : ∀ n, m 0 n ≤ C₀) (hbase₁ : ∀ n, m 1 n ≤ C₁ * L n)
    (hrec : ∀ p, 0 < p → ∀ n,
      m (p + 1) n ≤ U * L n * m p n + (L n) ^ 2 * ∑ j ∈ range p, K p j * m j n) :
    ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, m p n ≤ C * (L n) ^ p := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    cases p with
    | zero => exact ⟨C₀, hC₀, fun n => by simpa only [pow_zero, mul_one] using hbase₀ n⟩
    | succ p =>
      by_cases hp : p = 0
      · subst p
        exact ⟨C₁, hC₁, fun n => by simpa only [Nat.zero_add, pow_one] using hbase₁ n⟩
      have hprev (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, j < p + 1 → m j n ≤ C * (L n) ^ j := by
        by_cases hj : j < p + 1
        · obtain ⟨C, hC, hb⟩ := ih j hj
          exact ⟨C, hC, fun n _ => hb n⟩
        · exact ⟨0, le_rfl, fun n h => (hj h).elim⟩
      choose C hC hprevBound using hprev
      let B := U * C p + ∑ j ∈ range p, K p j * C j
      have hB : 0 ≤ B := add_nonneg (mul_nonneg hU (hC p))
        (sum_nonneg fun j _ => mul_nonneg (hK p j) (hC j))
      refine ⟨B, hB, fun n => ?_⟩
      have hn : 0 ≤ L n := zero_le_one.trans (hL n)
      have hpterm : U * L n * m p n ≤ (U * C p) * L n ^ (p + 1) := calc
        _ ≤ U * L n * (C p * L n ^ p) :=
          mul_le_mul_of_nonneg_left (hprevBound p n (Nat.lt_succ_self p)) (mul_nonneg hU hn)
        _ = _ := by rw [pow_succ]; ring
      have hlower :
          L n ^ 2 * (∑ j ∈ range p, K p j * m j n) ≤
            (∑ j ∈ range p, K p j * C j) * L n ^ (p + 1) := by
        rw [mul_sum, sum_mul]
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hs : L n ^ (j + 2) ≤ L n ^ (p + 1) :=
          pow_le_pow_right₀ (hL n) (by omega)
        calc
          _ ≤ L n ^ 2 * (K p j * (C j * L n ^ j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hprevBound j n (by omega)) (hK p j)) (sq_nonneg _)
          _ = (K p j * C j) * L n ^ (j + 2) := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg (hK p j) (hC j))
      exact (hrec p (Nat.pos_of_ne_zero hp) n).trans
        ((add_le_add hpterm hlower).trans_eq (by unfold B; rw [add_mul]))

end Rhone.MarkovChain
