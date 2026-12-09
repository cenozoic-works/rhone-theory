/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.MixedReproductionDuality
public import Rhone.MarkovChain.Diploid.WrightFisherAbsorption

/-! # Neutral diploid Wright–Fisher duality for arbitrary moment order

A population of N diploid individuals has M = 2N gene copies. For sampling
with replacement the number of draws may exceed M. After one backward
generation at most M distinct parents remain. Sampling without replacement
uses the falling-factorial observable and requires at most M distinct draws.
-/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

/-- A sample of up to K lineages chooses parents among M copies each generation. -/
def wfSampleAncestry (M K : ℕ) (hM : 0 < M) : FinChain (Fin (K + 1)) where
  P n m := (Nat.stirlingSecond n m : ℝ) * (M.descFactorial m : ℝ) / (M : ℝ) ^ (n : ℕ)
  nonneg _ _ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)
  row_sum n := by
    rw [← sum_div, sum_fin_stirlingSecond_mul K n (fun m => (M.descFactorial m : ℝ)),
      sum_stirlingSecond_descFactorial_cast]
    exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne'))

theorem wfSampleAncestry_zero_above_census {M K : ℕ} (hM : 0 < M) (n m : Fin (K + 1))
    (hm : M < m.val) : (wfSampleAncestry M K hM).P n m = 0 := by
  simp [wfSampleAncestry, Nat.descFactorial_eq_zero_iff_lt.mpr hm]

def wfSamplePower (M K : ℕ) : Matrix (Fin (M + 1)) (Fin (K + 1)) ℝ :=
  fun i n => ((i : ℝ) / M) ^ (n : ℕ)

/-- Every power order is legitimate, including powers above the number of gene copies. -/
theorem wf_arbitrary_power_duality (M K : ℕ) (hM : 0 < M) :
    (wfChain M).MomentDuality (wfSampleAncestry M K hM) (wfSamplePower M K) := by
  apply FinChain.MomentDuality.of_step
  ext i n
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let x := ((i : ℕ) : ℝ) / M
  change (∑ j : Fin (M + 1), binomRow M x j * ((j : ℝ) / M) ^ (n : ℕ)) =
    ∑ m : Fin (K + 1), x ^ (m : ℕ) *
      ((Nat.stirlingSecond n m : ℝ) * (M.descFactorial m : ℝ) / (M : ℝ) ^ (n : ℕ))
  rw [Fin.sum_univ_eq_sum_range
    (fun j => binomRow M x j * ((j : ℝ) / M) ^ (n : ℕ)), sum_binomRow_mul_div_pow, sum_div]
  calc
    _ = ∑ m : Fin (K + 1), (Nat.stirlingSecond n m : ℝ) *
        ((M.descFactorial m : ℝ) * x ^ (m : ℕ) / (M : ℝ) ^ (n : ℕ)) := by
      rw [sum_fin_stirlingSecond_mul K n
        (fun m => (M.descFactorial m : ℝ) * x ^ m / (M : ℝ) ^ (n : ℕ))]
      apply sum_congr rfl
      intro m _
      ring
    _ = _ := by
      apply sum_congr rfl
      intro m _
      ring

/-- The binomial allele-count row obtained from the diploid viability model
when the three genotype viabilities all equal one. -/
theorem diploid_neutral_sampling_row (N : ℕ) :
    (diploidSelectedCountChain N 1 1 1 one_pos zero_le_one one_pos).P = (wfChain (2*N)).P := by
  have neutral (p : ℝ) : Rhone.Dynamics.selStep 1 1 1 p = p := by
    unfold Rhone.Dynamics.selStep Rhone.Dynamics.meanFit
    ring_nf
  ext i j
  change binomRow (2*N) (Rhone.Dynamics.selStep 1 1 1 _) j = binomRow (2*N) _ j
  rw [neutral]

/-- For n with-replacement draws, the backwards chain starts at n, even
when there are fewer than n copies in the population. -/
theorem diploid_all_sampling_moments (N n t : ℕ) (hN : 0 < N) (i : Fin (2*N+1)) :
    let hM : 0 < 2*N := by omega
    let C := diploidSelectedCountChain N 1 1 1 one_pos zero_le_one one_pos
    C.expectN t (fun j => ((j : ℝ) / (2*N : ℕ)) ^ n) i =
      (wfSampleAncestry (2*N) n hM).expectN t (fun k => ((i : ℝ) / (2*N : ℕ)) ^ (k : ℕ))
        (Fin.last n) := by
  let hM : 0 < 2*N := by omega
  have h : (diploidSelectedCountChain N 1 1 1 one_pos zero_le_one one_pos).MomentDuality
      (wfSampleAncestry (2*N) n hM) (wfSamplePower (2*N) n) := by
    apply FinChain.MomentDuality.of_step
    rw [diploid_neutral_sampling_row]
    exact (wf_arbitrary_power_duality (2*N) n hM).step
  exact h.expectN_eq t i (Fin.last n)

/-- Without replacement the falling-factorial sampling probability uses at
most 2N distinct gene copies and the usual occupancy ancestral chain. -/
theorem diploid_without_replacement_duality (N : ℕ) :
    (diploidSelectedCountChain N 1 1 1 one_pos zero_le_one one_pos).MomentDuality
      (wfAncestralChain (2*N)) (hypergeomDual (2*N)) := by
  apply FinChain.MomentDuality.of_step
  rw [diploid_neutral_sampling_row]
  exact (wf_hypergeom_blockCount_duality (2*N)).step

/-- Moment duality of the diploid Wright–Fisher chain with its ancestral chain. -/
theorem duality_pairs_wf_diploid_neutral (N : ℕ) :
    FinChain.MomentDuality (wfChain (2 * N)) (wfAncestralChain (2 * N)) (powerDual (2 * N)) :=
  wf_blockCount_duality (2 * N)

end Rhone.Coalescent
