/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Duality.MixedReproductionDuality
public import Rhone.MarkovChain.JumpProcesses.ExitJumpChain
public import Rhone.MarkovChain.RateScale

/-! # Continuous-time duality for one-copy Moran replacement -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open MarkovChain Matrix Finset

def moranOverlapCalendar (N : ℕ) (hN : 0 < N) : RateChain (Fin (N + 1)) :=
  (moranChain N 1 one_pos).discreteGenerator.scaled N (by exact_mod_cast hN)

def moranOverlapAncestralCalendar (N : ℕ) (hN : 0 < N) : RateChain (Fin (N + 1)) :=
  (moranBlockChain N).discreteGenerator.scaled N (by exact_mod_cast hN)

theorem moranOverlapAncestralCalendar_Q (N : ℕ) (hN : 0 < N) :
    (moranOverlapAncestralCalendar N hN).Q = (2 / (N : ℝ)) • (blockChain N).Q := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  change (N : ℝ) • ((1 + (2 / (N : ℝ) ^ 2) • (blockChain N).Q) - 1) = _
  rw [add_sub_cancel_left, smul_smul]
  congr 1
  field_simp

theorem moran_overlap_calendar_duality (N : ℕ) (hN : 0 < N) :
    (moranOverlapCalendar N hN).MomentDuality (moranOverlapAncestralCalendar N hN)
      (hypergeomDual N) := by
  apply RateChain.MomentDuality.of_generator
  change ((N : ℝ) • ((moranChain N 1 one_pos).P - 1)) * hypergeomDual N =
    hypergeomDual N * ((N : ℝ) • ((moranBlockChain N).P - 1))ᵀ
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    (moran_blockCount_duality N).step]

theorem moran_overlap_calendar_sample (N : ℕ) (hN : 0 < N) (t : ℝ)
    (i n : Fin (N + 1)) :
    ∑ j, (moranOverlapCalendar N hN).semigroup t i j *
        ((j.val.descFactorial n.val : ℝ) / N.descFactorial n.val) =
      ∑ k, (moranOverlapAncestralCalendar N hN).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / N.descFactorial k.val) := by
  simpa only [hypergeomDual_eq_descFactorial] using
    (moran_overlap_calendar_duality N hN).semigroup_apply t i n

end Rhone.Coalescent
