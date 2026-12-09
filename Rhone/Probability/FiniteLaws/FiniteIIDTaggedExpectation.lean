/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite independent draws with one tagged replacement -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I]

def iidExpect (q : Z → ℝ) (f : (I → Z) → ℝ) : ℝ :=
  ∑ y, (∏ i, q (y i)) * f y

private theorem iidExpect_split (q : Z → ℝ) (f : (I → Z) → ℝ) (i : I) :
    iidExpect q f = ∑ z, q z *
      ∑ y : ({j // j ≠ i} → Z), (∏ j, q (y j)) * f ((Equiv.funSplitAt i Z).symm (z,y)) := by
  classical
  let e := Equiv.funSplitAt i Z
  unfold iidExpect
  have hprod (y : I → Z) : (∏ j, q (y j)) =
      q (y i) * ∏ j : {j // j ≠ i}, q (y j) := by
    rw [← prod_subtype (univ.erase i) (fun j => by simp) (fun j => q (y j))]
    rw [mul_comm, prod_erase_mul _ _ (mem_univ i)]
  simp_rw [hprod]
  calc
    _ = ∑ a : Z × ({j // j ≠ i} → Z), (q a.1 * ∏ j, q (a.2 j)) * f (e.symm a) := by
      apply Fintype.sum_equiv e
      intro y
      rw [e.symm_apply_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc, ← mul_sum]
      rfl

omit [Fintype I] [Fintype Z] in
private theorem tagged_update_split (i : I) (z w : Z) (y : {j // j ≠ i} → Z) :
    Function.update ((Equiv.funSplitAt i Z).symm (z,y)) i w =
      (Equiv.funSplitAt i Z).symm (w,y) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Equiv.funSplitAt_symm_apply]
  · simp [Equiv.funSplitAt_symm_apply, h, Function.update_of_ne]

theorem iidExpect_mul_tagged_update (q a : Z → ℝ) (hq : ∑ z, q z = 1)
    (i : I) (w : Z) (f : (I → Z) → ℝ) :
    iidExpect q (fun y => a (y i) * f (Function.update y i w)) =
      (∑ z, q z * a z) * iidExpect q (fun y => f (Function.update y i w)) := by
  rw [iidExpect_split q _ i, iidExpect_split q _ i]
  simp_rw [tagged_update_split]
  have he (z : Z) (y : {j // j ≠ i} → Z) : ((Equiv.funSplitAt i Z).symm (z,y)) i = z := by
    simp [Equiv.funSplitAt_symm_apply]
  simp_rw [he]
  let B := ∑ y : ({j // j ≠ i} → Z), (∏ j, q (y j)) *
    f ((Equiv.funSplitAt i Z).symm (w,y))
  have hz (z : Z) :
      (∑ y : ({j // j ≠ i} → Z), (∏ j, q (y j)) *
        (a z * f ((Equiv.funSplitAt i Z).symm (w,y)))) = a z * B := by
    dsimp [B]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [hz, ← mul_assoc, ← sum_mul]
  change (∑ z, q z * a z) * B = (∑ z, q z * a z) * ((∑ z, q z) * B)
  rw [hq, one_mul]

theorem iidExpect_indicator_eq_tagged_update [DecidableEq Z] (q : Z → ℝ)
    (hq : ∑ z, q z = 1) (i : I) (w : Z) (f : (I → Z) → ℝ) :
    iidExpect q (fun y => (if y i = w then 1 else 0) * f y) =
      q w * iidExpect q (fun y => f (Function.update y i w)) := by
  have h := iidExpect_mul_tagged_update q (fun z => if z = w then 1 else 0) hq i w f
  have he (y : I → Z) :
      (if y i = w then (1 : ℝ) else 0) * f (Function.update y i w) =
        (if y i = w then 1 else 0) * f y := by
    by_cases hy : y i = w
    · rw [← hy, Function.update_eq_self]
    · simp [hy]
  simpa only [he, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using h

end Rhone.MarkovChain
