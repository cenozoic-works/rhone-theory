/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsBlockDuality
public import Rhone.MarkovChain.WrightFisher

/-! # Exact Cannings factorial duality with independent one-way mutation -/

public section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

theorem sum_binomRow_mul_choose (j n : ℕ) (p : ℝ) :
    ∑ k ∈ range (j+1), binomRow j p k * (k.choose n : ℝ) = (j.choose n : ℝ) * p^n := by
  classical
  by_cases h : n ≤ j
  · have hs : n ≤ j+1 := by omega
    rw [← sum_range_add_sum_Ico _ hs]
    have hzero : (∑ k ∈ range n, binomRow j p k * (k.choose n : ℝ)) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk),Nat.cast_zero,mul_zero]
    rw [hzero,zero_add,sum_Ico_eq_sum_range,
      show j+1-n = j-n+1 by omega,← mul_one ((j.choose n : ℝ) * p^n),
      ← sum_binomRow (j-n) p,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hn : n ≤ n+k := by omega
    have hc : (j.choose (n+k) : ℝ) * ((n+k).choose n : ℝ) =
        (j.choose n : ℝ) * ((j-n).choose k : ℝ) := by
      exact_mod_cast (Nat.choose_mul (n := j) hn).trans (by rw [Nat.add_sub_cancel_left])
    simp only [binomRow]
    rw [pow_add,show j-(n+k) = j-n-k by omega]
    calc
      _ = ((j.choose (n+k) : ℝ) * ((n+k).choose n : ℝ)) *
          (p^n * p^k * (1-p)^(j-n-k)) := by ring
      _ = _ := by rw [hc]; ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,zero_mul]
    apply sum_eq_zero
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hk; omega),Nat.cast_zero,mul_zero]

theorem sum_fin_binomRow_mul_choose {N : ℕ} (j n : Fin (N+1)) (p : ℝ) :
    ∑ k : Fin (N+1), binomRow j p k * ((k : ℕ).choose n : ℝ) =
      ((j : ℕ).choose n : ℝ) * p^(n : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => binomRow j p k * (k.choose (n : ℕ) : ℝ)),← sum_binomRow_mul_choose]
  symm
  apply sum_subset (range_subset_range.mpr (Nat.succ_le_succ (Fin.is_le j)))
  intro k _ hk
  have hjk : (j : ℕ) < k := by simpa only [mem_range,not_lt,Nat.succ_le_iff] using hk
  simp [binomRow,Nat.choose_eq_zero_of_lt hjk]

noncomputable def countRetentionChain (N : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    FinChain (Fin (N+1)) where
  P j k := binomRow j p k
  nonneg _ k := binomRow_nonneg hp₀ hp₁ k
  row_sum j := by
    rw [Fin.sum_univ_eq_sum_range (binomRow j p),← sum_binomRow (j : ℕ) p]
    symm
    apply sum_subset (range_subset_range.mpr (Nat.succ_le_succ (Fin.is_le j)))
    intro k _ hk
    have hjk : (j : ℕ) < k := by simpa only [mem_range,not_lt,Nat.succ_le_iff] using hk
    simp [binomRow,Nat.choose_eq_zero_of_lt hjk]

theorem countRetentionChain_mul_canningsHypergeom {N : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (j n : Fin (N+1)) :
    ((countRetentionChain N p hp₀ hp₁).P * canningsHypergeom N) j n =
      p^(n : ℕ) * canningsHypergeom N j n := by
  rw [Matrix.mul_apply]
  change (∑ k : Fin (N+1), binomRow j p k * (((k : ℕ).choose n : ℝ) / (N.choose n : ℝ))) = _
  simp_rw [← mul_div_assoc]
  rw [← sum_div,sum_fin_binomRow_mul_choose]
  unfold canningsHypergeom
  ring

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

noncomputable def canningsCountRetentionChain (M : CanningsModel N Ω)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FinChain (Fin (N+1)) :=
  FinChain.ofRowStochastic (M.countChain.P * (countRetentionChain N p hp₀ hp₁).P)
    (mul_mem M.countChain.mem_rowStochastic (countRetentionChain N p hp₀ hp₁).mem_rowStochastic)

private noncomputable def killedCanningsAncestorRow (M : CanningsModel N Ω)
    (p : ℝ) : Option (Fin (N+1)) → Option (Fin (N+1)) → ℝ
  | none, none => 1
  | none, some _ => 0
  | some n, none => 1 - p^(n : ℕ)
  | some n, some m => p^(n : ℕ) * (canningsAncestralChain M).P n m

noncomputable def canningsRetentionAncestralChain (M : CanningsModel N Ω)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : FinChain (Option (Fin (N+1))) where
  P := killedCanningsAncestorRow M p
  nonneg n m := by
    cases n <;> cases m <;> simp only [killedCanningsAncestorRow]
    · exact zero_le_one
    · exact le_rfl
    · exact sub_nonneg.mpr (pow_le_one₀ hp₀ hp₁)
    · exact mul_nonneg (pow_nonneg hp₀ _) ((canningsAncestralChain M).nonneg _ _)
  row_sum n := by
    cases n
    · simp [Fintype.sum_option,killedCanningsAncestorRow]
    · simp only [Fintype.sum_option,killedCanningsAncestorRow,← mul_sum,
        (canningsAncestralChain M).row_sum,mul_one,sub_add_cancel]

noncomputable def canningsRetentionHypergeom (N : ℕ) :
    Matrix (Fin (N+1)) (Option (Fin (N+1))) ℝ :=
  fun j n => n.elim 0 (canningsHypergeom N j)

theorem cannings_countRetention_factorial_duality (M : CanningsModel N Ω)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (canningsCountRetentionChain M hp₀ hp₁).MomentDuality
      (canningsRetentionAncestralChain M hp₀ hp₁) (canningsRetentionHypergeom N) := by
  apply FinChain.MomentDuality.of_step
  ext i n
  cases n with
  | none =>
    simp [Matrix.mul_apply,Matrix.transpose,Fintype.sum_option,canningsRetentionHypergeom,
      canningsRetentionAncestralChain,killedCanningsAncestorRow]
  | some n =>
    change (M.countChain.P * (countRetentionChain N p hp₀ hp₁).P *
      canningsRetentionHypergeom N) i (some n) = _
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    have hmut (j : Fin (N+1)) :
        ((countRetentionChain N p hp₀ hp₁).P * canningsRetentionHypergeom N) j (some n) =
          p^(n : ℕ) * canningsHypergeom N j n :=
      countRetentionChain_mul_canningsHypergeom hp₀ hp₁ j n
    simp only [hmut]
    simp_rw [show ∀ j : Fin (N+1), M.countChain.P i j * (p^(n : ℕ) * canningsHypergeom N j n) =
      p^(n : ℕ) * (M.countChain.P i j * canningsHypergeom N j n) by intro j; ring]
    rw [← mul_sum,← Matrix.mul_apply,(cannings_blockCount_duality M).step,Matrix.mul_apply]
    rw [Matrix.mul_apply,Fintype.sum_option, mul_sum]
    simp only [Matrix.transpose,canningsRetentionHypergeom,Option.elim_some, Option.elim_none,
      canningsRetentionAncestralChain,killedCanningsAncestorRow,zero_mul,zero_add]
    exact sum_congr rfl fun m _ => by
      simp only [Matrix.of_apply]
      ring

end Rhone.Coalescent
