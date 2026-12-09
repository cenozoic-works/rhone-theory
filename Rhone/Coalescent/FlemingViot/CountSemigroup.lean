/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaPartitionChain

/-! # Compatibility of capped Λ block-count semigroups -/

@[expose] public section

open Finset MeasureTheory Rhone.MarkovChain
open scoped Matrix

namespace Rhone.Coalescent

theorem lambdaBlockChain_lumps_castLE (Λ : Measure ℝ) {n N : ℕ} (h : n ≤ N) :
    (lambdaBlockChain Λ n).Lumps (Fin.castLE (Nat.succ_le_succ h))
      (lambdaBlockChain Λ N) := by
  let e := Fin.castLE (Nat.succ_le_succ h)
  intro i j
  change (∑ k with e k = j, (lambdaBlockChain Λ n).Q i k) =
    (lambdaBlockChain Λ N).Q (e i) j
  by_cases hj : j.val < n + 1
  · let k : Fin (n + 1) := ⟨j.val, hj⟩
    have he : e k = j := Fin.ext rfl
    have hset : univ.filter (fun v => e v = j) = {k} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [← he, Fin.ext_iff, Fin.ext_iff]
      rfl
    rw [hset, sum_singleton]
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp only [lambdaBlockChain_Q, lambdaBlockQ]
    rw [sum_lambdaMergeRate Λ n hi, sum_lambdaMergeRate Λ N (b := (e i).val) (hi.trans h)]
    simp only [Fin.ext_iff, e, Fin.val_castLE, k]
  · have hset : univ.filter (fun v => e v = j) = ∅ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro he
      have hv := congrArg Fin.val he
      exact hj (hv ▸ v.isLt)
    rw [hset, sum_empty]
    have hji : ¬(1 ≤ j.val ∧ j.val < (e i).val) := by
      have hi := i.isLt
      change ¬(1 ≤ j.val ∧ j.val < i.val)
      omega
    have hne : j ≠ e i := by
      intro he
      apply hj
      rw [he]
      exact i.isLt
    change 0 = lambdaMergeRate Λ (e i) j -
      (if j = e i then ∑ k : Fin (N + 1), lambdaMergeRate Λ (e i) k else 0)
    rw [ite_eq_right hne, sub_zero, lambdaMergeRate, ite_eq_right hji]

theorem lambdaBlockChain_semigroup_castLE (Λ : Measure ℝ) {n N : ℕ} (h : n ≤ N)
    (t : ℝ) (g : Fin (N + 1) → ℝ) (i : Fin (n + 1)) :
    ((lambdaBlockChain Λ N).semigroup t *ᵥ g) (Fin.castLE (Nat.succ_le_succ h) i) =
      ((lambdaBlockChain Λ n).semigroup t *ᵥ
        (g ∘ Fin.castLE (Nat.succ_le_succ h))) i :=
  (congrFun ((lambdaBlockChain_lumps_castLE Λ h).semigroup_mulVec_comp t g) i).symm

end Rhone.Coalescent
