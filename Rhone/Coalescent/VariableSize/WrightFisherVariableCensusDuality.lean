/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Duality.MixedReproductionDuality

/-! # Exact neutral Wright–Fisher sampling duality across census changes -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

noncomputable def wfCensusForward (N M : ℕ) :
    Matrix (Fin (N + 1)) (Fin (M + 1)) ℝ :=
  fun i j => binomRow M (((i : ℕ) : ℝ) / N) j

noncomputable def wfCensusBackward (N M : ℕ) :
    Matrix (Fin (M + 1)) (Fin (N + 1)) ℝ :=
  fun n m => (Nat.stirlingSecond n m : ℝ) * (N.descFactorial m : ℝ) / (N : ℝ) ^ (n : ℕ)

theorem wfCensusForward_fixed (N : ℕ) : wfCensusForward N N = (wfChain N).P := rfl

theorem wfCensusBackward_fixed (N : ℕ) : wfCensusBackward N N = (wfAncestralChain N).P := rfl

theorem wfCensusForward_nonneg {N M : ℕ} (hN : 0 < N)
    (i : Fin (N + 1)) (j : Fin (M + 1)) : 0 ≤ wfCensusForward N M i j := by
  change 0 ≤ binomRow M (((i : ℕ) : ℝ) / N) j
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact binomRow_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le)
    ((div_le_one hNr).mpr (by exact_mod_cast Fin.is_le i)) j

theorem wfCensusForward_row_sum (N M : ℕ) (i : Fin (N + 1)) :
    ∑ j, wfCensusForward N M i j = 1 := by
  change ∑ j : Fin (M + 1), binomRow M (((i : ℕ) : ℝ) / N) j = 1
  rw [Fin.sum_univ_eq_sum_range (binomRow M (((i : ℕ) : ℝ) / N)), sum_binomRow]

theorem wfCensusBackward_nonneg (N M : ℕ) (n : Fin (M + 1)) (m : Fin (N + 1)) :
    0 ≤ wfCensusBackward N M n m :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)

private theorem sum_occupancy_factorial {x N : ℕ} (hx : x ≤ N) (n : ℕ) :
    ∑ m : Fin (N + 1), (Nat.stirlingSecond n m : ℝ) * (x.descFactorial m : ℝ) =
      (x : ℝ) ^ n := by
  by_cases hn : n ≤ N
  · rw [sum_fin_stirlingSecond_mul N (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (N + 1))
      (fun m => (x.descFactorial m : ℝ))]
    exact sum_stirlingSecond_descFactorial_cast x n
  · rw [Fin.sum_univ_eq_sum_range
      (fun m => (Nat.stirlingSecond n m : ℝ) * (x.descFactorial m : ℝ)),
      ← sum_stirlingSecond_descFactorial_cast]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
    have hxm : x < m := by
      rw [Finset.mem_range] at hm
      omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hxm, Nat.cast_zero, mul_zero]

theorem wfCensusBackward_row_sum {N M : ℕ} (hN : 0 < N) (n : Fin (M + 1)) :
    ∑ m, wfCensusBackward N M n m = 1 := by
  change (∑ m : Fin (N + 1), (Nat.stirlingSecond n m : ℝ) * (N.descFactorial m : ℝ) /
    (N : ℝ) ^ (n : ℕ)) = 1
  rw [← Finset.sum_div, sum_occupancy_factorial le_rfl]
  exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne'))

theorem wf_census_step_duality (N M : ℕ) :
    wfCensusForward N M * hypergeomDual M =
      hypergeomDual N * (wfCensusBackward N M)ᵀ := by
  ext i n
  have hden {K : ℕ} (m : Fin (K + 1)) : (K.descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Fin.is_le m)).ne'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hforward : ∑ j, wfCensusForward N M i j * hypergeomDual M j n =
      (((i : ℕ) : ℝ) / N) ^ (n : ℕ) := by
    simp only [hypergeomDual_eq_descFactorial, ← mul_div_assoc, ← Finset.sum_div]
    change (∑ j : Fin (M + 1), binomRow M (((i : ℕ) : ℝ) / N) j *
      ((j : ℕ).descFactorial n : ℝ)) / (M.descFactorial n : ℝ) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun j => binomRow M (((i : ℕ) : ℝ) / N) j * (j.descFactorial n : ℝ)),
      sum_binomRow_descFactorial, mul_comm, mul_div_cancel_right₀ _ (hden n)]
  have hbackward : ∑ m, hypergeomDual N i m * (wfCensusBackward N M)ᵀ m n =
      (((i : ℕ) : ℝ) / N) ^ (n : ℕ) := by
    calc
      _ = ∑ m : Fin (N + 1), (Nat.stirlingSecond n m : ℝ) *
          ((i : ℕ).descFactorial m : ℝ) / (N : ℝ) ^ (n : ℕ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hypergeomDual_eq_descFactorial, Matrix.transpose_apply]
        change _ * ((Nat.stirlingSecond n m : ℝ) * (N.descFactorial m : ℝ) /
          (N : ℝ) ^ (n : ℕ)) = _
        rw [← mul_div_assoc, mul_comm (Nat.stirlingSecond n m : ℝ), ← mul_assoc,
          div_mul_cancel₀ _ (hden m), mul_comm]
      _ = _ := by
        rw [← Finset.sum_div, sum_occupancy_factorial (Fin.is_le i), div_pow]
  rw [hforward, hbackward]

inductive WFCensusPath : ℕ → ℕ → Type
  | nil (N : ℕ) : WFCensusPath N N
  | cons {N M K : ℕ} (positive : 0 < N) (tail : WFCensusPath M K) : WFCensusPath N K

noncomputable def WFCensusPath.forward : {N K : ℕ} → WFCensusPath N K →
    Matrix (Fin (N + 1)) (Fin (K + 1)) ℝ
  | _, _, .nil _ => 1
  | _, _, .cons (M := M) _ tail => wfCensusForward _ M * tail.forward

noncomputable def WFCensusPath.backward : {N K : ℕ} → WFCensusPath N K →
    Matrix (Fin (K + 1)) (Fin (N + 1)) ℝ
  | _, _, .nil _ => 1
  | _, _, .cons (M := M) _ tail => tail.backward * wfCensusBackward _ M

theorem WFCensusPath.duality {N K : ℕ} (path : WFCensusPath N K) :
    path.forward * hypergeomDual K = hypergeomDual N * path.backwardᵀ := by
  induction path with
  | nil N => simp [WFCensusPath.forward, WFCensusPath.backward]
  | @cons N M K hN tail ih =>
    rw [WFCensusPath.forward, WFCensusPath.backward, Matrix.transpose_mul, Matrix.mul_assoc,
      ih, ← Matrix.mul_assoc, wf_census_step_duality, Matrix.mul_assoc]

end Rhone.Coalescent
