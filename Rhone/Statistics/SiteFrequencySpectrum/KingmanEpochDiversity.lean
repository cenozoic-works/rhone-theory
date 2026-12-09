/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.TajimaInitialPotentials
public import Rhone.Statistics.TreeLengthLaplace

/-! # Expected pairwise diversity reward at each embedded Kingman epoch -/

@[expose] public section

namespace Rhone.Statistics

open Coalescent MarkovChain MeasureTheory Rhone.Combinatorics Set

private theorem coalRate_real (k : ℕ) : (coalRate k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  simp [coalRate]

private theorem epoch_step {n j : ℕ} (hj : j < n - 1) :
    (∫ ω, kingmanDiversityReward n (ω (j + 1))
      ∂(partitionChain (Fin n)).jumpChain.pathLaw ⊥) =
    (1 - 1 / (coalRate (n - j) : ℝ)) *
      (∫ ω, kingmanDiversityReward n (ω j) ∂(partitionChain (Fin n)).jumpChain.pathLaw ⊥) := by
  let J := (partitionChain (Fin n)).jumpChain
  change (∫ ω, kingmanDiversityReward n (ω (j + 1)) ∂J.pathLaw ⊥) = _
  rw [← setIntegral_univ, J.setIntegral_eval_succ _ _ _ MeasurableSet.univ,
    setIntegral_univ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [partition_path_countdown_general n] with ω hw
  have hc : (ω j).parts.card = n - j := by rw [hw]; omega
  have hnot : ω j ∉ coalescedPartitions (Fin n) := by
    rw [mem_coalescedPartitions, hc]
    omega
  have h := kingmanDiversityReward_jump_drift (show 0 < n by omega) (ω j)
  rw [ite_eq_right hnot, partitionChain_rate, hc] at h
  rw [show (1 - 1 / (coalRate (n-j) : ℝ)) * kingmanDiversityReward n (ω j) =
    kingmanDiversityReward n (ω j) - kingmanDiversityReward n (ω j) /
      (coalRate (n-j) : ℝ) by ring]
  linarith only [h]

/-- With k = n − j surviving lineages, the actual embedded Kingman epoch has mean
diversity reward 2(k−1)(n+1)/((k+1)(n−1)). Its half is the probability that an
initial pair sampled without replacement is still in distinct ancestral blocks.
The recurrence uses the unit rate of each unordered merger pair (Kingman 1982,
Section 1, Eqs. (1.1)–(1.4)). -/
theorem kingmanDiversityReward_epoch_mean {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n - 1) :
    (∫ ω, kingmanDiversityReward n (ω j) ∂(partitionChain (Fin n)).jumpChain.pathLaw ⊥) =
      (2 : ℝ) * ((n - j : ℕ) - 1 : ℝ) * ((n : ℝ) + 1) /
        (((n - j : ℕ) + 1 : ℝ) * ((n : ℝ) - 1)) := by
  induction j with
  | zero =>
    rw [(partitionChain (Fin n)).jumpChain.integral_eval, FinChain.expectN_zero,
      kingmanDiversityReward_bot hn, Nat.sub_zero]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hplus : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hp.ne', hplus.ne']
  | succ j ih =>
    have hj' : j < n - 1 := by omega
    rw [epoch_step hj', ih hj'.le, coalRate_real]
    have hk : 2 ≤ n - j := by omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hkR : (2 : ℝ) ≤ ((n-j : ℕ) : ℝ) := by exact_mod_cast hk
    have hsub : ((n - (j + 1) : ℕ) : ℝ) = ((n-j : ℕ) : ℝ) - 1 := by
      rw [show n - (j + 1) = (n - j) - 1 by omega, Nat.cast_sub (by omega)]
      norm_num
    simp only [hsub]
    have hkm : (0 : ℝ) < ((n-j : ℕ) : ℝ) - 1 := by linarith
    have hkn : (0 : ℝ) < ((n-j : ℕ) : ℝ) := by linarith
    have hkp : (0 : ℝ) < ((n-j : ℕ) : ℝ) + 1 := by positivity
    have hnm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    field_simp [hkm.ne', hkn.ne', hkp.ne', hnm.ne']
    ring

end Rhone.Statistics
