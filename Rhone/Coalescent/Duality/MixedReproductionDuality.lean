/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.WrightFisherMomentDuality
public import Rhone.Coalescent.MoranBlockDuality

/-! # A common sampling duality for Wright–Fisher and Moran events -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

theorem hypergeomDual_eq_descFactorial (N : ℕ) (i n : Fin (N + 1)) :
    hypergeomDual N i n =
      ((i : ℕ).descFactorial n : ℝ) / (N.descFactorial n : ℝ) := by
  change ((i : ℕ).choose n : ℝ) / (N.choose n : ℝ) = _
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem wf_hypergeom_blockCount_duality (N : ℕ) :
    FinChain.MomentDuality (wfChain N) (wfAncestralChain N) (hypergeomDual N) := by
  refine FinChain.MomentDuality.of_step ?_
  ext i n
  have hden (m : Fin (N + 1)) : (N.descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Fin.is_le m)).ne'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hforward : ∑ j, (wfChain N).P i j * hypergeomDual N j n = powerDual N i n := by
    simp only [hypergeomDual_eq_descFactorial, ← mul_div_assoc, ← Finset.sum_div]
    change (∑ j : Fin (N + 1), binomRow N (((i : ℕ) : ℝ) / N) j *
      ((j : ℕ).descFactorial n : ℝ)) / (N.descFactorial n : ℝ) = _
    change _ = (((i : ℕ) : ℝ) / N) ^ (n : ℕ)
    rw [Fin.sum_univ_eq_sum_range
      (fun j => binomRow N (((i : ℕ) : ℝ) / N) j * (j.descFactorial n : ℝ)),
      sum_binomRow_descFactorial]
    rw [mul_comm, mul_div_cancel_right₀ _ (hden n)]
  have hbackward : ∑ m, hypergeomDual N i m * (wfAncestralChain N).Pᵀ m n =
      powerDual N i n := by
    calc
      _ = ∑ m : Fin (N + 1), (Nat.stirlingSecond n m : ℝ) *
          ((i : ℕ).descFactorial m : ℝ) / (N : ℝ) ^ (n : ℕ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hypergeomDual_eq_descFactorial, Matrix.transpose_apply, wfAncestralChain_apply]
        rw [← mul_div_assoc, mul_comm (Nat.stirlingSecond n m : ℝ),
          ← mul_assoc, div_mul_cancel₀ _ (hden m), mul_comm]
      _ = _ := by
        change _ = (((i : ℕ) : ℝ) / N) ^ (n : ℕ)
        rw [← Finset.sum_div, sum_fin_stirlingSecond_mul N n
          (fun m => ((i : ℕ).descFactorial m : ℝ)), sum_stirlingSecond_descFactorial_cast]
        rw [div_pow]
  rw [hforward, hbackward]

inductive ReproductionEvent
  | wrightFisher
  | moran

noncomputable def ReproductionEvent.forward (N : ℕ) :
    ReproductionEvent → FinChain (Fin (N + 1))
  | .wrightFisher => wfChain N
  | .moran => moranChain N 1 (by norm_num)

noncomputable def ReproductionEvent.backward (N : ℕ) :
    ReproductionEvent → FinChain (Fin (N + 1))
  | .wrightFisher => wfAncestralChain N
  | .moran => moranBlockChain N

theorem mixed_reproduction_duality (N : ℕ) (events : List ReproductionEvent) :
    (events.map (fun event => (event.forward N).P)).prod * hypergeomDual N =
      hypergeomDual N * ((events.reverse.map (fun event => (event.backward N).P)).prod)ᵀ := by
  induction events with
  | nil => simp
  | cons event events ih =>
    have step : (event.forward N).P * hypergeomDual N =
        hypergeomDual N * (event.backward N).Pᵀ := by
      cases event
      · exact (wf_hypergeom_blockCount_duality N).step
      · exact (moran_blockCount_duality N).step
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil, List.prod_append,
      List.prod_nil, mul_one, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, step, Matrix.mul_assoc]

end Rhone.Coalescent
