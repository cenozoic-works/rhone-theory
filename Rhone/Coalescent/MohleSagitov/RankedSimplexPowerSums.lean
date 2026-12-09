/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedSimplexTopology
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries

/-! # Continuous power sums on the compact ranked simplex -/

@[expose] public section

namespace Rhone.Coalescent

open Set Finset

/-- Source: schweinsberg2000, Lemma 26, p. 33. -/
theorem rankedSimplex_coord_le_recip (x : RankedSimplex) (n : ℕ) :
    x.val n ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
  simpa only [mul_comm] using rankedSimplex_rank_bound x n

/-- Source: schweinsberg2000, Lemma 26, p. 33. -/
theorem rankedSimplex_power_bound (x : RankedSimplex) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ‖x.val n ^ k‖ ≤ 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (x.property.1 n) k)]
  calc
    x.val n ^ k ≤ x.val n ^ 2 :=
      pow_le_pow_of_le_one (x.property.1 n) (rankedSimplex_coord_mem_Icc x n).2 hk
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (x.property.1 n) (rankedSimplex_coord_le_recip x n) 2
    _ = 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by rw [div_pow, one_pow]

/-- Source: schweinsberg2000, Lemma 26, p. 33. -/
theorem summable_rankedSimplex_power_majorant :
    Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

/-- Source: schweinsberg2000, Lemma 26, eq. (61), p. 32. -/
theorem summable_rankedSimplex (x : RankedSimplex) : Summable x.val :=
  summable_of_sum_range_le x.property.1 x.property.2.2

/-- Source: schweinsberg2000, Lemma 26, eq. (61), p. 32. -/
theorem rankedSimplex_tsum_le_one (x : RankedSimplex) : ∑' n, x.val n ≤ 1 :=
  (summable_rankedSimplex x).tsum_le_of_sum_range_le x.property.2.2

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
theorem summable_rankedSimplex_power (x : RankedSimplex) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n => x.val n ^ k) :=
  Summable.of_norm_bounded summable_rankedSimplex_power_majorant
    (rankedSimplex_power_bound x hk)

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
noncomputable def rankedSimplexPowerSum (k : ℕ) (x : RankedSimplex) : ℝ :=
  ∑' n, x.val n ^ k

/-- Source: schweinsberg2000, Lemma 26, p. 33. -/
theorem continuous_rankedSimplexPowerSum {k : ℕ} (hk : 2 ≤ k) :
    Continuous (rankedSimplexPowerSum k) :=
  continuous_tsum (fun n => ((continuous_apply n).comp continuous_subtype_val).pow k)
    summable_rankedSimplex_power_majorant (fun n x => rankedSimplex_power_bound x hk n)

/-- Source: schweinsberg2000, Lemma 26, eq. (61), p. 32. -/
theorem rankedSimplexPowerSum_nonneg (k : ℕ) (x : RankedSimplex) :
    0 ≤ rankedSimplexPowerSum k x :=
  tsum_nonneg fun n => pow_nonneg (x.property.1 n) k

/-- Source: schweinsberg2000, Lemma 26, eq. (61), p. 32. -/
theorem rankedSimplexPowerSum_le_one {k : ℕ} (hk : 2 ≤ k) (x : RankedSimplex) :
    rankedSimplexPowerSum k x ≤ 1 := by
  apply le_trans ((summable_rankedSimplex_power x hk).tsum_le_tsum (fun n => ?_)
    (summable_rankedSimplex x)) (rankedSimplex_tsum_le_one x)
  simpa only [pow_one] using pow_le_pow_of_le_one (x.property.1 n)
    (rankedSimplex_coord_mem_Icc x n).2 (by omega : 1 ≤ k)

/-- Source: schweinsberg2000, Lemma 26, p. 33. -/
theorem rankedSimplex_square_tail_bound (x : RankedSimplex) (N : ℕ) :
    (∑' n, x.val (n + N) ^ 2) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
  have hs := (summable_rankedSimplex x).comp_injective (add_left_injective N)
  have hq := (summable_rankedSimplex_power x (le_refl 2)).comp_injective
    (add_left_injective N)
  have ht : (∑' n, x.val (n + N)) ≤ 1 :=
    (tsum_comp_le_tsum_of_inj (summable_rankedSimplex x) x.property.1
      (add_left_injective N)).trans (rankedSimplex_tsum_le_one x)
  calc
    (∑' n, x.val (n + N) ^ 2) ≤ ∑' n, x.val N * x.val (n + N) := by
      apply hq.tsum_le_tsum _ (hs.mul_left _)
      intro n
      change x.val (n + N) ^ 2 ≤ x.val N * x.val (n + N)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (x.property.2.1 (Nat.le_add_left N n))
        (x.property.1 _)
    _ = x.val N * ∑' n, x.val (n + N) := tsum_mul_left
    _ ≤ x.val N * 1 := mul_le_mul_of_nonneg_left ht (x.property.1 N)
    _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      simpa only [mul_one] using rankedSimplex_coord_le_recip x N

end Rhone.Coalescent
