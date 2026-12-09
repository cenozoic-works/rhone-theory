/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! # Finite inclusive tail p-values -/

@[expose] public section
noncomputable section
namespace Rhone.Probability.FiniteTailPValue
open Finset

def lowerTail (n : Nat) (weight : Nat → Real) (k : Nat) : Real :=
  ∑ j ∈ range (n + 1), if j ≤ k then weight j else 0

def upperTail (n : Nat) (weight : Nat → Real) (k : Nat) : Real :=
  ∑ j ∈ range (n + 1), if k ≤ j then weight j else 0

def lowerRejectionMass (n : Nat) (weight : Nat → Real) (a : Real) : Real :=
  ∑ k ∈ range (n + 1), if lowerTail n weight k < a then weight k else 0

def upperRejectionMass (n : Nat) (weight : Nat → Real) (a : Real) : Real :=
  ∑ k ∈ range (n + 1), if upperTail n weight k < a then weight k else 0

theorem lower_pvalue_mass_le {n : Nat} {weight : Nat → Real} {a : Real}
    (hw : ∀ k ∈ range (n + 1), 0 ≤ weight k) (ha : 0 ≤ a) :
    lowerRejectionMass n weight a ≤ a := by
  classical
  let bad := (range (n + 1)).filter (fun k => lowerTail n weight k < a)
  by_cases hbad : bad.Nonempty
  · let k := bad.max' hbad
    have hk : lowerTail n weight k < a := (mem_filter.mp (bad.max'_mem hbad)).2
    have hsum : lowerRejectionMass n weight a ≤ lowerTail n weight k := by
      change (∑ j ∈ range (n + 1), if lowerTail n weight j < a then weight j else 0) ≤
        ∑ j ∈ range (n + 1), if j ≤ k then weight j else 0
      apply sum_le_sum
      intro j hj
      by_cases hreject : lowerTail n weight j < a
      · have hjk : j ≤ k := bad.le_max' j (mem_filter.mpr ⟨hj, hreject⟩)
        simp only [ite_eq_left hreject, ite_eq_left hjk, le_refl]
      · rw [ite_eq_right hreject]
        split_ifs
        · exact hw j hj
        · exact le_refl 0
    exact hsum.trans hk.le
  · have hempty : bad = ∅ := not_nonempty_iff_eq_empty.mp hbad
    have hnone : ∀ j ∈ range (n + 1), ¬ lowerTail n weight j < a := by
      intro j hj hreject
      have hjbad : j ∈ bad := mem_filter.mpr ⟨hj, hreject⟩
      rw [hempty] at hjbad
      exact notMem_empty j hjbad
    have hzero : lowerRejectionMass n weight a = 0 := by
      apply sum_eq_zero
      intro j hj
      exact ite_eq_right (hnone j hj)
    rw [hzero]
    exact ha

theorem upper_pvalue_mass_le {n : Nat} {weight : Nat → Real} {a : Real}
    (hw : ∀ k ∈ range (n + 1), 0 ≤ weight k) (ha : 0 ≤ a) :
    upperRejectionMass n weight a ≤ a := by
  classical
  let bad := (range (n + 1)).filter (fun k => upperTail n weight k < a)
  by_cases hbad : bad.Nonempty
  · let k := bad.min' hbad
    have hk : upperTail n weight k < a := (mem_filter.mp (bad.min'_mem hbad)).2
    have hsum : upperRejectionMass n weight a ≤ upperTail n weight k := by
      change (∑ j ∈ range (n + 1), if upperTail n weight j < a then weight j else 0) ≤
        ∑ j ∈ range (n + 1), if k ≤ j then weight j else 0
      apply sum_le_sum
      intro j hj
      by_cases hreject : upperTail n weight j < a
      · have hkj : k ≤ j := bad.min'_le j (mem_filter.mpr ⟨hj, hreject⟩)
        simp only [ite_eq_left hreject, ite_eq_left hkj, le_refl]
      · rw [ite_eq_right hreject]
        split_ifs
        · exact hw j hj
        · exact le_refl 0
    exact hsum.trans hk.le
  · have hempty : bad = ∅ := not_nonempty_iff_eq_empty.mp hbad
    have hnone : ∀ j ∈ range (n + 1), ¬ upperTail n weight j < a := by
      intro j hj hreject
      have hjbad : j ∈ bad := mem_filter.mpr ⟨hj, hreject⟩
      rw [hempty] at hjbad
      exact notMem_empty j hjbad
    have hzero : upperRejectionMass n weight a = 0 := by
      apply sum_eq_zero
      intro j hj
      exact ite_eq_right (hnone j hj)
    rw [hzero]
    exact ha

theorem coverage_of_tail_acceptance {n : Nat} {weight : Nat → Real} {a : Real}
    {accepts : Nat → Prop} [DecidablePred accepts]
    (hw : ∀ k ∈ range (n + 1), 0 ≤ weight k)
    (htotal : ∑ k ∈ range (n + 1), weight k = 1) (ha : 0 ≤ a)
    (haccept : ∀ k ∈ range (n + 1), a ≤ lowerTail n weight k →
      a ≤ upperTail n weight k → accepts k) :
    1 - 2 * a ≤ ∑ k ∈ range (n + 1), if accepts k then weight k else 0 := by
  have hterm : ∀ k ∈ range (n + 1), weight k ≤
      (if accepts k then weight k else 0) +
      (if lowerTail n weight k < a then weight k else 0) +
      (if upperTail n weight k < a then weight k else 0) := by
    intro k hk
    have hlow0 : 0 ≤ if lowerTail n weight k < a then weight k else 0 := by
      split_ifs <;> first | exact hw k hk | exact le_refl 0
    have hupp0 : 0 ≤ if upperTail n weight k < a then weight k else 0 := by
      split_ifs <;> first | exact hw k hk | exact le_refl 0
    by_cases hcover : accepts k
    · rw [ite_eq_left hcover]
      linarith
    · by_cases hlow : lowerTail n weight k < a
      · rw [ite_eq_right hcover, ite_eq_left hlow]
        linarith
      · have hupp : upperTail n weight k < a := by
          by_contra hnot
          exact hcover (haccept k hk (le_of_not_gt hlow) (le_of_not_gt hnot))
        simp only [ite_eq_right hcover, ite_eq_right hlow, ite_eq_left hupp, zero_add, le_refl]
  have hsum := sum_le_sum (fun k hk => hterm k hk)
  rw [htotal, sum_add_distrib, sum_add_distrib] at hsum
  have hlow := lower_pvalue_mass_le hw ha
  have hupp := upper_pvalue_mass_le hw ha
  unfold lowerRejectionMass at hlow
  unfold upperRejectionMass at hupp
  linarith

end Rhone.Probability.FiniteTailPValue
