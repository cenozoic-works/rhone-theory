/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.PairedResidualRates

/-! # Triangle inequality for the paired residual rate -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem leftResidualRate_le_add (A B C : RateChain S) (a y : S) :
    leftResidualRate A C a y ≤ leftResidualRate A B a y + leftResidualRate B C a y := by
  by_cases hy : y = a
  · simp [leftResidualRate, hy]
  simp only [leftResidualRate, ite_eq_right hy]
  by_cases h : A.Q a y ≤ C.Q a y
  · rw [min_eq_left h, sub_self]
    exact add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _))
  rw [min_eq_right (le_of_not_ge h)]
  linarith [min_le_right (A.Q a y) (B.Q a y), min_le_right (B.Q a y) (C.Q a y)]

theorem pairedResidualRate_triangle (A B C : RateChain S) (a : S) :
    pairedResidualRate A C a ≤ pairedResidualRate A B a + pairedResidualRate B C a := by
  unfold pairedResidualRate
  apply max_le
  · exact (sum_le_sum fun y _ => leftResidualRate_le_add A B C a y).trans
      (by rw [sum_add_distrib]; exact add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (sum_le_sum fun y _ => leftResidualRate_le_add C B A a y).trans
      (by rw [sum_add_distrib, add_comm]; exact add_le_add (le_max_right _ _) (le_max_right _ _))

end Rhone.MarkovChain.RateChain
