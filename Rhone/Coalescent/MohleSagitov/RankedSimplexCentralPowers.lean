/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedSimplexPowerSums

/-! # Continuous central single-group moments at the dust boundary -/

@[expose] public section

namespace Rhone.Coalescent

open Set Finset Filter
open scoped Topology

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
theorem rankedSimplexPowerSum_two_eq_zero_iff (x : RankedSimplex) :
    rankedSimplexPowerSum 2 x = 0 ↔ ∀ n, x.val n = 0 := by
  constructor
  · intro h n
    have hn : x.val n ^ 2 ≤ rankedSimplexPowerSum 2 x :=
      (summable_rankedSimplex_power x le_rfl).le_tsum n
        (fun j _ => sq_nonneg (x.val j))
    rw [h] at hn
    nlinarith [sq_nonneg (x.val n)]
  · intro h
    simp [rankedSimplexPowerSum, h]

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
theorem rankedSimplexPowerSum_le_first_mul_two (x : RankedSimplex)
    {k : ℕ} (hk : 3 ≤ k) :
    rankedSimplexPowerSum k x ≤ x.val 0 * rankedSimplexPowerSum 2 x := by
  have hc (n : ℕ) : x.val n ^ k ≤ x.val 0 * x.val n ^ 2 := by
    calc
      x.val n ^ k ≤ x.val n ^ 3 := pow_le_pow_of_le_one (x.property.1 n)
        (rankedSimplex_coord_mem_Icc x n).2 hk
      _ = x.val n * x.val n ^ 2 := by ring
      _ ≤ x.val 0 * x.val n ^ 2 :=
        mul_le_mul_of_nonneg_right (x.property.2.1 (Nat.zero_le n)) (sq_nonneg _)
  unfold rankedSimplexPowerSum
  rw [← tsum_mul_left]
  exact (summable_rankedSimplex_power x (by omega)).tsum_le_tsum hc
    ((summable_rankedSimplex_power x le_rfl).mul_left _)

open Classical in
/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
noncomputable def rankedSimplexCentralPower (k : ℕ) (x : RankedSimplex) : ℝ :=
  if rankedSimplexPowerSum 2 x = 0 then (if k = 2 then 1 else 0)
  else rankedSimplexPowerSum k x / rankedSimplexPowerSum 2 x

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem rankedSimplexCentralPower_two (x : RankedSimplex) :
    rankedSimplexCentralPower 2 x = 1 := by
  classical
  by_cases h : rankedSimplexPowerSum 2 x = 0 <;>
    simp [rankedSimplexCentralPower, h]

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
theorem rankedSimplexCentralPower_nonneg (x : RankedSimplex) (k : ℕ) :
    0 ≤ rankedSimplexCentralPower k x := by
  classical
  unfold rankedSimplexCentralPower
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (rankedSimplexPowerSum_nonneg k x) (rankedSimplexPowerSum_nonneg 2 x)

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
theorem rankedSimplexCentralPower_le_first (x : RankedSimplex) {k : ℕ} (hk : 3 ≤ k) :
    rankedSimplexCentralPower k x ≤ x.val 0 := by
  classical
  unfold rankedSimplexCentralPower
  by_cases h : rankedSimplexPowerSum 2 x = 0
  · simp only [h, ite_true, show k ≠ 2 by omega, ite_false]
    exact x.property.1 0
  · simp only [h, ite_false]
    apply (div_le_iff₀ (lt_of_le_of_ne (rankedSimplexPowerSum_nonneg 2 x) (Ne.symm h))).mpr
    exact rankedSimplexPowerSum_le_first_mul_two x hk

/-- Source: schweinsberg2000, Lemma 26, pp. 32–33. -/
theorem continuous_rankedSimplexCentralPower {k : ℕ} (hk : 2 ≤ k) :
    Continuous (rankedSimplexCentralPower k) := by
  classical
  by_cases hk2 : k = 2
  · subst k
    have heq : rankedSimplexCentralPower 2 = (fun _ : RankedSimplex => (1 : ℝ)) :=
      funext rankedSimplexCentralPower_two
    rw [heq]
    exact continuous_const
  have hk3 : 3 ≤ k := by omega
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hq : rankedSimplexPowerSum 2 x = 0
  · have hx0 := (rankedSimplexPowerSum_two_eq_zero_iff x).mp hq 0
    have hc : Tendsto (fun y : RankedSimplex => y.val 0) (𝓝 x) (𝓝 0) := by
      rw [← hx0]
      exact (((continuous_apply 0).comp continuous_subtype_val).tendsto x)
    have hg : rankedSimplexCentralPower k x = 0 := by
      simp [rankedSimplexCentralPower, hq, hk2]
    rw [ContinuousAt, hg]
    exact squeeze_zero (fun y => rankedSimplexCentralPower_nonneg y k)
      (fun y => rankedSimplexCentralPower_le_first y hk3) hc
  · have hnear : ∀ᶠ y in 𝓝 x, rankedSimplexPowerSum 2 y ≠ 0 :=
      (continuous_rankedSimplexPowerSum le_rfl).continuousAt.eventually_ne hq
    apply ContinuousAt.congr_of_eventuallyEq
      (((continuous_rankedSimplexPowerSum hk).continuousAt).div
        (continuous_rankedSimplexPowerSum le_rfl).continuousAt hq)
    filter_upwards [hnear] with y hy
    simp [rankedSimplexCentralPower, hy]

end Rhone.Coalescent
