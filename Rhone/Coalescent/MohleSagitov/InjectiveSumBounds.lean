/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

/-! # Sums over injective index maps: factorization and monotone comparison -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open Finset

section Inj

variable {ι : Type*} [Fintype ι] {r : ℕ}

open Classical in
def injSum (u : Fin r → ι → ℝ) : ℝ :=
  ∑ c : Fin r → ι, if Function.Injective c then ∏ j, u j (c j) else 0

theorem sum_prod_all (u : Fin r → ι → ℝ) :
    ∑ c : Fin r → ι, ∏ j, u j (c j) = ∏ j, ∑ i, u j i := by
  classical
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

theorem injSum_nonneg (u : Fin r → ι → ℝ) (hu : ∀ j i, 0 ≤ u j i) : 0 ≤ injSum u := by
  classical
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ => hu j _
  · exact le_rfl

theorem injSum_le_prod_sum (u : Fin r → ι → ℝ) (hu : ∀ j i, 0 ≤ u j i) :
    injSum u ≤ ∏ j, ∑ i, u j i := by
  classical
  rw [← sum_prod_all]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ => hu j _

theorem injSum_sub_le (u g : Fin r → ι → ℝ) (hg : ∀ j i, 0 ≤ g j i)
    (hgu : ∀ j i, g j i ≤ u j i) :
    injSum g ≤ injSum u ∧ injSum u - injSum g ≤ (∏ j, ∑ i, u j i) - ∏ j, ∑ i, g j i := by
  classical
  have hu : ∀ j i, 0 ≤ u j i := fun j i => (hg j i).trans (hgu j i)
  have hterm : ∀ c : Fin r → ι, ∏ j, g j (c j) ≤ ∏ j, u j (c j) := fun c =>
    Finset.prod_le_prod₀ (fun j _ => hg j _) fun j _ => hgu j _
  constructor
  · refine Finset.sum_le_sum fun c _ => ?_
    split_ifs
    · exact hterm c
    · exact le_rfl
  · rw [← sum_prod_all, ← sum_prod_all, injSum, injSum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs
    · exact le_rfl
    · have := Finset.prod_nonneg (s := Finset.univ) (fun j _ => hu j (c j))
      have h2 := hterm c
      linarith

end Inj

theorem prod_sub_prod_le {κ : Type*} {s : Finset κ} (a b : κ → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hba : ∀ i, b i ≤ a i) (ha : ∀ i, a i ≤ 1) :
    ∏ i ∈ s, a i - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (a i - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have h1 : ∏ i ∈ s, b i ≤ ∏ i ∈ s, a i :=
      Finset.prod_le_prod₀ (fun i _ => hb i) fun i _ => hba i
    have ha0 : ∀ i, 0 ≤ a i := fun i => (hb i).trans (hba i)
    have h2 : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ (fun i _ => ha0 i) fun i _ => ha i
    have h3 : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg fun i _ => hb i
    have e : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [e]
    have h4 : 0 ≤ ∏ i ∈ s, a i - ∏ i ∈ s, b i := by linarith
    have h5 : a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ ∏ i ∈ s, a i - ∏ i ∈ s, b i :=
      mul_le_of_le_one_left h4 (ha x)
    have h6 : (a x - b x) * ∏ i ∈ s, b i ≤ a x - b x := by
      have : 0 ≤ a x - b x := by linarith [hba x]
      exact mul_le_of_le_one_right this (h2.trans' h1)
    linarith

theorem kappa_bounds (N : ℕ) : ∀ r : ℕ, 2 * r ≤ N →
    1 ≤ (N : ℝ) ^ r / (N.descFactorial r : ℝ) ∧
      (N : ℝ) ^ r / (N.descFactorial r : ℝ) ≤ 2 ^ r ∧
      (N : ℝ) ^ r / (N.descFactorial r : ℝ) - 1 ≤ (r : ℝ) * 2 ^ r / N := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hrN : (2 * r : ℝ) + 2 ≤ N := by exact_mod_cast h
    have hd : (0 : ℝ) < (N.descFactorial r : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hsub : ((N - r : ℕ) : ℝ) = (N : ℝ) - r := by
      rw [Nat.cast_sub (by omega)]
    have hpos : (0 : ℝ) < (N : ℝ) - r := by linarith
    rw [Nat.descFactorial_succ, Nat.cast_mul, hsub, pow_succ]
    set κ : ℝ := (N : ℝ) ^ r / (N.descFactorial r : ℝ) with hκ
    set a : ℝ := (N : ℝ) / ((N : ℝ) - r) with ha
    have hk : (N : ℝ) ^ r * N / (((N : ℝ) - r) * (N.descFactorial r : ℝ)) = κ * a := by
      rw [hκ, ha]; field_simp
    rw [hk]
    have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ hpos]; linarith
    have ha2 : a ≤ 2 := by rw [ha, div_le_iff₀ hpos]; linarith
    have ha3 : a - 1 ≤ 2 * r / N := by
      have : a - 1 = r / ((N : ℝ) - r) := by rw [ha]; field_simp; ring
      rw [this, div_le_div_iff₀ hpos hNr]
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hr2 : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    refine ⟨by nlinarith, by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) r], ?_⟩
    have e : κ * a - 1 = (κ - 1) * a + (a - 1) := by ring
    rw [e]
    have h4 : (κ - 1) * a ≤ ((r : ℝ) * 2 ^ r / N) * 2 :=
      mul_le_mul h3 ha2 (by linarith) (by positivity)
    have e2 : ((r : ℝ) * 2 ^ r / N) * 2 + 2 * r / N = (r * 2 ^ (r + 1) + 2 * r) / N := by
      rw [pow_succ]; ring
    have h5 : ((r : ℝ) * 2 ^ (r + 1) + 2 * r) ≤ ((r + 1 : ℕ) : ℝ) * 2 ^ (r + 1) := by
      push_cast
      have e3 : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
      nlinarith [e3, hr2]
    have h6 := div_le_div_of_nonneg_right h5 hNr.le
    linarith

end Rhone.Coalescent.MohleSagitov.XiExpansion
