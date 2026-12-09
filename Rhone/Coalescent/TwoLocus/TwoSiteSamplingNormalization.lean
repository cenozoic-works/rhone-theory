/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.TwoSiteSamplingDuality

/-! # Normalization of finite two-site sampling duality -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.WFTwoLocusDual

open Finset Rhone.Dynamics Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD

/-- Scale the linked observation while keeping the frequency coefficient in the split formula. -/
def literalScaledTwoSiteTest {M : ℕ} (c : ℝ) : Fin 2 → AlleleCounts M 4 → ℝ :=
  ![fun a => c * (countGametes M a).x11, fun a =>
    let g := countGametes M a
    ((M : ℝ) * (g.pA * g.pB) - c * g.x11) / ((M : ℝ) - 1)]

/-- A common factor on both sampling observations preserves the identity at every generation. -/
theorem twoSiteSampling_scaled_duality {M : ℕ} (hM : 2 ≤ M) (r c : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts M 4) :
    ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * (c * twoSiteSamplingTest u b) =
      ∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * (c * twoSiteSamplingTest v a) := by
  calc
    _ = c * (∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * twoSiteSamplingTest u b) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = c * (∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * twoSiteSamplingTest v a) := by
      rw [twoSiteSampling_duality hM]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- The actual finite count kernel detects a normalization mismatch in one linked step. -/
theorem literalScaledTwoSite_linked_defect {M : ℕ} (hM : 2 ≤ M) (r c : ℝ)
    (a : AlleleCounts M 4) :
    (∑ b : AlleleCounts M 4, countMatrix M r 0 a b * literalScaledTwoSiteTest c 0 b) -
      (∑ v : Fin 2, twoSiteT M r 0 v * literalScaledTwoSiteTest c v a) =
        r * (c - 1) * ((countGametes M a).pA * (countGametes M a).pB) := by
  have h := twoSiteSampling_scaled_duality hM r c 1 0 a
  rw [pow_one, pow_one] at h
  change (∑ b : AlleleCounts M 4, countMatrix M r 0 a b *
    (c * twoSiteSamplingTest 0 b)) - _ = _
  rw [h]
  simp [Fin.sum_univ_two, twoSiteT, twoSiteSamplingTest, literalScaledTwoSiteTest]
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : (M : ℝ) ≠ 0 := by linarith
  have hm1 : (M : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- If the recombination term is nonzero, a linked step holds exactly at unit frequency scale. -/
theorem literalScaledTwoSite_linked_iff {M : ℕ} (hM : 2 ≤ M) (r c : ℝ)
    (a : AlleleCounts M 4)
    (h : r * ((countGametes M a).pA * (countGametes M a).pB) ≠ 0) :
    (∑ b : AlleleCounts M 4, countMatrix M r 0 a b * literalScaledTwoSiteTest c 0 b) =
      (∑ v : Fin 2, twoSiteT M r 0 v * literalScaledTwoSiteTest c v a) ↔ c = 1 := by
  rw [← sub_eq_zero, literalScaledTwoSite_linked_defect hM]
  rw [mul_right_comm, mul_eq_zero, or_iff_right h, sub_eq_zero]

/-- The literal formulas give the original all-generation identity at unit frequency scale. -/
theorem literalScaledTwoSite_unit_duality {M : ℕ} (hM : 2 ≤ M) (r : ℝ) (t : ℕ)
    (u : Fin 2) (a : AlleleCounts M 4) :
    ∑ b : AlleleCounts M 4, ((countMatrix M r 0) ^ t) a b * literalScaledTwoSiteTest 1 u b =
      ∑ v : Fin 2, ((twoSiteT M r) ^ t) u v * literalScaledTwoSiteTest 1 v a := by
  have h : literalScaledTwoSiteTest (M := M) 1 = twoSiteSamplingTest := by
    funext v b
    fin_cases v <;> simp [literalScaledTwoSiteTest, twoSiteSamplingTest]
  rw [h]
  exact twoSiteSampling_duality hM r t u a

end Rhone.Coalescent.WFTwoLocusDual
