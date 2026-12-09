/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusMoran

/-! # Durrett's four-gamete generator on the gene-copy clock

Coordinates (0,0), (0,1), (1,0), (1,1) denote AB, Ab, aB, ab. At half
time and recombination parameter 2R, the first- and second-order
terms are those of Durrett, second edition, Theorem 8.6, pp. 322–323.
-/

@[expose] public section

namespace Rhone.Diffusion

open Finset MvPolynomial

local notation "G" => Fin 2 × Fin 2

/-- Signed linkage disequilibrium in the four-haplotype ordering. -/
def durrettFourGameteLD (z : G → ℝ) : ℝ :=
  z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0)

/-- The recombination signs are +, −, −, + in AB, Ab, aB, ab order. -/
def durrettRecombinationSign (g : G) : ℝ := if g.1 = g.2 then 1 else -1

theorem durrettFourGamete_drift (R : ℝ) (πA πB : Fin 2 → ℝ) (z : G → ℝ)
    (hz : ∑ g, z g = 1) (g : G) :
    (1 / 2 : ℝ) * eval z (twoLocusDrift 0 0 (2 * R) πA πB 0 0 g) =
      -durrettRecombinationSign g * R * durrettFourGameteLD z := by
  have hz11 : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hz
    linarith
  obtain ⟨a, b⟩ := g
  fin_cases a <;> fin_cases b <;>
    norm_num [twoLocusDrift, neutralDrift, durrettRecombinationSign,
      durrettFourGameteLD, margA, margB, Fin.sum_univ_two, hz11] <;> ring

private theorem covariance_contraction (z : G → ℝ) (D : G → G → ℝ) :
    (∑ g, ∑ h, z g * ((if h = g then 1 else 0) - z h) * D g h) =
      (∑ g, z g * D g g) - ∑ g, z g * ∑ h, z h * D g h := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  · simp [mul_ite, ite_mul]
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    ring

/-- Polynomial generator at half time, with the full drift vector and
covariance matrix in Durrett's random-union-of-gametes coordinates. -/
theorem durrettFourGamete_clock_generator (R : ℝ) (πA πB : Fin 2 → ℝ)
    (z : G → ℝ) (hz : ∑ g, z g = 1) (f : MvPolynomial G ℝ) :
    (1 / 2 : ℝ) * eval z (twoLocusGenerator 0 0 (2 * R) πA πB 0 0 f) =
      (∑ g, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
        eval z (pderiv g f)) +
      (1 / 2 : ℝ) * ∑ g, ∑ h, z g * ((if h = g then 1 else 0) - z h) *
        eval z (pderiv g (pderiv h f)) := by
  rw [eval_twoLocusGenerator_eq_sum, mul_add, mul_sum, covariance_contraction]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [← mul_assoc, durrettFourGamete_drift R πA πB z hz]

end Rhone.Diffusion
