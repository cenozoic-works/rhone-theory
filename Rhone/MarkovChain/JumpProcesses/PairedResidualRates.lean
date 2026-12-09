/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CoupledRateChain

/-! # Pairing the residual rates of two finite generators -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset Rhone.Coalescent.MohleSagitov

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def leftResidualRate (A B : RateChain S) (a y : S) : ℝ :=
  if y = a then 0 else A.Q a y - min (A.Q a y) (B.Q a y)

theorem leftResidualRate_nonneg (A B : RateChain S) (a y : S) :
    0 ≤ leftResidualRate A B a y := by
  by_cases hy : y = a
  · simp [leftResidualRate, hy]
  · rw [leftResidualRate, ite_eq_right hy]
    exact sub_nonneg.mpr (min_le_left _ _)

noncomputable def pairedResidualRate (A B : RateChain S) (a : S) : ℝ :=
  max (∑ y, leftResidualRate A B a y) (∑ y, leftResidualRate B A a y)

theorem pairedResidualRate_comm (A B : RateChain S) (a : S) :
    pairedResidualRate A B a = pairedResidualRate B A a := by
  rw [pairedResidualRate, pairedResidualRate, max_comm]

noncomputable def paddedResidualRate (A B : RateChain S) (a y : S) : ℝ :=
  if y = a then pairedResidualRate A B a - ∑ z, leftResidualRate A B a z
  else leftResidualRate A B a y

theorem paddedResidualRate_nonneg (A B : RateChain S) (a y : S) :
    0 ≤ paddedResidualRate A B a y := by
  by_cases hy : y = a
  · rw [paddedResidualRate, ite_eq_left hy]
    exact sub_nonneg.mpr (le_max_left _ _)
  · rw [paddedResidualRate, ite_eq_right hy]
    exact leftResidualRate_nonneg A B a y

theorem sum_paddedResidualRate (A B : RateChain S) (a : S) :
    ∑ y, paddedResidualRate A B a y = pairedResidualRate A B a := by
  have h (y : S) : paddedResidualRate A B a y =
      leftResidualRate A B a y +
        if y = a then pairedResidualRate A B a - ∑ z, leftResidualRate A B a z else 0 := by
    by_cases hy : y = a <;> simp [paddedResidualRate, leftResidualRate, hy]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_sub_cancel]

noncomputable def residualJointRate (A B : RateChain S) (a x y : S) : ℝ :=
  paddedResidualRate A B a x * paddedResidualRate B A a y / pairedResidualRate A B a

theorem residualJointRate_nonneg (A B : RateChain S) (a x y : S) :
    0 ≤ residualJointRate A B a x y :=
  div_nonneg (mul_nonneg (paddedResidualRate_nonneg A B a x)
    (paddedResidualRate_nonneg B A a y))
    ((sum_nonneg fun z _ => leftResidualRate_nonneg A B a z).trans (le_max_left _ _))

theorem residualJointRate_comm (A B : RateChain S) (a x y : S) :
    residualJointRate A B a x y = residualJointRate B A a y x := by
  rw [residualJointRate, residualJointRate, mul_comm, pairedResidualRate_comm]

theorem sum_residualJointRate_left (A B : RateChain S) (a x : S) :
    ∑ y, residualJointRate A B a x y = paddedResidualRate A B a x := by
  by_cases hM : pairedResidualRate A B a = 0
  · have hp : paddedResidualRate A B a x = 0 := by
      apply le_antisymm _ (paddedResidualRate_nonneg A B a x)
      calc
        _ ≤ ∑ y, paddedResidualRate A B a y :=
          single_le_sum (fun y _ => paddedResidualRate_nonneg A B a y) (mem_univ x)
        _ = 0 := (sum_paddedResidualRate A B a).trans hM
    simp [residualJointRate, hM, hp]
  · unfold residualJointRate
    rw [← sum_div, ← mul_sum, sum_paddedResidualRate, ← pairedResidualRate_comm A B]
    exact mul_div_cancel_right₀ _ hM

theorem sum_residualJointRate_right (A B : RateChain S) (a y : S) :
    ∑ x, residualJointRate A B a x y = paddedResidualRate B A a y := by
  simp_rw [residualJointRate_comm A B]
  exact sum_residualJointRate_left B A a y

theorem residualJointRate_diag (A B : RateChain S) (a x : S) :
    residualJointRate A B a x x = 0 := by
  unfold residualJointRate
  by_cases hx : x = a
  · subst x
    rw [paddedResidualRate, paddedResidualRate, ite_eq_left rfl, ite_eq_left rfl,
      ← pairedResidualRate_comm A B]
    rcases le_total (∑ y, leftResidualRate A B a y) (∑ y, leftResidualRate B A a y) with h | h
    · rw [pairedResidualRate, max_eq_right h, sub_self, mul_zero, zero_div]
    · rw [pairedResidualRate, max_eq_left h, sub_self, zero_mul, zero_div]
  · rw [paddedResidualRate, paddedResidualRate, ite_eq_right hx, ite_eq_right hx,
      leftResidualRate, leftResidualRate, ite_eq_right hx, ite_eq_right hx]
    rcases le_total (A.Q a x) (B.Q a x) with h | h
    · rw [min_eq_left h, sub_self, zero_mul, zero_div]
    · rw [min_eq_left h, sub_self, mul_zero, zero_div]

end Rhone.MarkovChain.RateChain
