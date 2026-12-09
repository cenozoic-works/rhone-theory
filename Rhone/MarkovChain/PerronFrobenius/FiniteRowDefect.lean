/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1

/-! # Linear control of discrepancy before row normalization -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {A : Type*} [Fintype A]

def finiteRowDefect (q v : A → ℝ) : ℝ := ∑ i, |v i - (∑ j, v j) * q i|

theorem finiteRowDefect_eq_mass_mul_l1 (q v : A → ℝ) (hm : 0 < ∑ i, v i) :
    finiteRowDefect q v = (∑ i, v i) * finiteArrayL1 (fun i => v i / ∑ j, v j) q := by
  unfold finiteRowDefect finiteArrayL1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← abs_of_pos hm, ← abs_mul]
  congr 1
  rw [abs_of_pos hm, mul_sub]
  field_simp [hm.ne']

theorem finiteRowDefect_add_le (q v w : A → ℝ) :
    finiteRowDefect q (v+w) ≤ finiteRowDefect q v + finiteRowDefect q w := by
  have hm : (∑ i, (v+w) i) = (∑ i, v i) + (∑ i, w i) :=
    sum_add_distrib
  unfold finiteRowDefect
  rw [hm]
  conv_rhs => rw [← sum_add_distrib]
  simp only [Pi.add_apply]
  apply sum_le_sum
  intro i _
  convert abs_add_le (v i - (∑ j, v j) * q i) (w i - (∑ j, w j) * q i) using 1
  congr 1
  ring

theorem finiteRowDefect_mul (q v : A → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    finiteRowDefect q (fun i => s * v i) = s * finiteRowDefect q v := by
  unfold finiteRowDefect
  rw [mul_sum, ← mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show s * v i - s * (∑ j, v j) * q i = s * (v i - (∑ j, v j) * q i) by ring,
     abs_mul, abs_of_nonneg hs]

omit [Fintype A] in
private theorem sum_row_apply {J : Type*} (I : Finset J) (f : J → A → ℝ) (i : A) :
    (∑ j ∈ I, f j) i = ∑ j ∈ I, f j i := by
  exact Finset.sum_apply i I f

theorem finiteRowDefect_sum_le {J : Type*} (q : A → ℝ) (I : Finset J) (f : J → A → ℝ) :
    finiteRowDefect q (∑ j ∈ I, f j) ≤ ∑ j ∈ I, finiteRowDefect q (f j) := by
  unfold finiteRowDefect
  simp_rw [sum_row_apply]
  have hcomm (i : A) :
      (∑ j ∈ I, f j i) - (∑ a, ∑ j ∈ I, f j a) * q i =
        ∑ j ∈ I, (f j i - (∑ a, f j a) * q i) := by
    rw [sum_sub_distrib, ← sum_mul, sum_comm (s := I)]
  simp_rw [hcomm]
  calc
    _ ≤ ∑ i, ∑ j ∈ I, |f j i - (∑ a, f j a) * q i| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = _ := sum_comm

end Rhone.MarkovChain
