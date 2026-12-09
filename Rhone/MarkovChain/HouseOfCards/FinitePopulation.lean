/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.OptimumTail
public import Rhone.MarkovChain.ClosedHitting
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Optimum loss in finite-individual Wright–Fisher house-of-cards populations -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix MeasureTheory

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

abbrev CensusRoster (N : ℕ) (A : Type*) := Fin N → Option A

def censusFrequency (x : CensusRoster N A) (j : Option A) : ℝ :=
  (∑ i : Fin N, if x i = j then 1 else 0) / (N : ℝ)

omit [Fintype A] in
theorem censusFrequency_nonneg (x : CensusRoster N A) (j : Option A) :
    0 ≤ censusFrequency x j :=
  div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg N)

theorem censusFrequency_sum (hN : 0 < N) (x : CensusRoster N A) :
    ∑ j, censusFrequency x j = 1 := by
  unfold censusFrequency
  rw [← sum_div, sum_comm]
  simp [Nat.cast_ne_zero.mpr hN.ne']

omit [Fintype A] [DecidableEq A] in
theorem fitness_pos (a : A → ℝ) (S : ℝ) (j : Option A) : 0 < fitness a S j := by
  cases j
  · exact zero_lt_one
  · exact Real.exp_pos _

omit [Fintype A] [DecidableEq A] in
theorem fitness_le_one (a : A → ℝ) (S : ℝ) (hS : 0 < S) (j : Option A) :
    fitness a S j ≤ 1 := by
  cases j
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sq_nonneg _)) (by positivity))

omit [DecidableEq A] in
theorem meanFitness_pos (a p : Option A → ℝ)
    (ha : ∀ j, 0 < a j) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) :
    0 < ∑ j, p j * a j := by
  obtain ⟨j, -, hj⟩ := (sum_pos_iff_of_nonneg (fun j (_ : j ∈ univ) => hp₀ j)).1
    (hp ▸ zero_lt_one)
  exact sum_pos' (fun j _ => mul_nonneg (hp₀ j) (ha j).le) ⟨j, mem_univ _, mul_pos hj (ha j)⟩

theorem mutationSelection_apply_eq (ν a : A → ℝ) (S u : ℝ) (p : Option A → ℝ)
    (hm : (∑ i, p i * fitness a S i) ≠ 0) (j : Option A) :
    mutationSelection ν a S u p j =
      (1 - u) * (p j * fitness a S j / (∑ i, p i * fitness a S i)) + u * redraw ν j := by
  unfold mutationSelection
  simp only [Rhone.Dynamics.MutationModels.pimTransition, mul_add, sum_add_distrib]
  have hsum : (∑ i, p i * fitness a S i / (∑ k, p k * fitness a S k)) = 1 := by
    rw [← sum_div, div_self hm]
  rw [← sum_mul, hsum, one_mul]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

theorem mutationSelection_prob (ν a : A → ℝ) (S u : ℝ) (p : Option A → ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) :
    (∀ j, 0 ≤ mutationSelection ν a S u p j) ∧ ∑ j, mutationSelection ν a S u p j = 1 := by
  have hm := meanFitness_pos (fitness a S) p (fitness_pos a S) hp₀ hp
  have hr₀ : ∀ j, 0 ≤ redraw ν j := by
    intro j
    cases j with
    | none => exact le_rfl
    | some i => exact hν₀ i
  have hr : ∑ j, redraw ν j = 1 := by simpa [Fintype.sum_option, redraw] using hν
  constructor
  · intro j
    rw [mutationSelection_apply_eq ν a S u p hm.ne']
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu₁)
      (div_nonneg (mul_nonneg (hp₀ j) (fitness_pos a S j).le) hm.le))
      (mul_nonneg hu₀ (hr₀ j))
  · simp_rw [mutationSelection_apply_eq ν a S u p hm.ne']
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hr, ← sum_div, div_self hm.ne']
    ring

variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

def censusChain : FinChain (CensusRoster N A) where
  P x y := ∏ i : Fin N, mutationSelection ν a S u (censusFrequency x) (y i)
  nonneg x _ := prod_nonneg fun _ _ => (mutationSelection_prob ν a S u (censusFrequency x)
    hν₀ hν hu₀ hu₁ (censusFrequency_nonneg x) (censusFrequency_sum hN x)).1 _
  row_sum x := by
    rw [← Fintype.prod_sum]
    simp only [(mutationSelection_prob ν a S u (censusFrequency x)
      hν₀ hν hu₀ hu₁ (censusFrequency_nonneg x) (censusFrequency_sum hN x)).2, prod_const_one]

def optimumFree (N : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    Finset (CensusRoster N A) :=
  univ.filter fun x => ∀ i, x i ≠ none

theorem mem_optimumFree_iff (x : CensusRoster N A) :
    x ∈ optimumFree N A ↔ ∀ i, x i ≠ none := by
  simp [optimumFree]

theorem censusFrequency_none_of_mem_optimumFree {x : CensusRoster N A}
    (hx : x ∈ optimumFree N A) : censusFrequency x none = 0 := by
  simp [censusFrequency, (mem_optimumFree_iff x).1 hx]

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "q" x => mutationSelection ν a S u (censusFrequency x)

include hN hu₁ in
theorem censusChild_optimum_le (x : CensusRoster N A) : (q x) none ≤ 1 - u := by
  have hm := meanFitness_pos (fitness a S) (censusFrequency x) (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  rw [mutationSelection_apply_eq ν a S u (censusFrequency x) hm.ne']
  change (1 - u) * (censusFrequency x none * 1 /
    (∑ i, censusFrequency x i * fitness a S i)) + u * 0 ≤ 1 - u
  rw [mul_one, mul_zero, add_zero]
  apply mul_le_of_le_one_right (sub_nonneg.mpr hu₁)
  apply (div_le_one hm).2
  simpa only [fitness, mul_one] using
    (single_le_sum (f := fun j => censusFrequency x j * fitness a S j)
      (fun j _ => mul_nonneg (censusFrequency_nonneg x j) (fitness_pos a S j).le)
      (mem_univ (none : Option A)))

theorem census_optimumFree_closed : (C).IsClosedSet (optimumFree N A) := by
  intro x hx y hy
  have hm := meanFitness_pos (fitness a S) (censusFrequency x) (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hq : (q x) none = 0 := by
    rw [mutationSelection_apply_eq ν a S u (censusFrequency x) hm.ne',
      censusFrequency_none_of_mem_optimumFree hx]
    simp [redraw]
  rw [mem_optimumFree_iff, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  change (∏ j, (q x) (y j)) = 0
  exact prod_eq_zero (mem_univ i) (by simpa only [not_not.mp hi] using hq)

theorem census_optimumFree_row (x : CensusRoster N A) :
    ∑ y ∈ optimumFree N A, (C).P x y = (1 - (q x) none) ^ N := by
  have hrow := (mutationSelection_prob ν a S u (censusFrequency x) hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)).2
  let f (j : Option A) : ℝ := if j = none then 0 else (q x) j
  have hf : (∑ j, f j) = 1 - (q x) none := by
    rw [Fintype.sum_option] at hrow ⊢
    simpa [f] using (show (∑ j : A, (q x) (some j)) = 1 - (q x) none by linarith)
  unfold optimumFree
  rw [sum_filter]
  calc
    _ = ∑ y : CensusRoster N A, ∏ i : Fin N, f (y i) := by
      apply sum_congr rfl
      intro y _
      by_cases hy : ∀ i, y i ≠ none
      · simp only [ite_eq_left hy]
        change (∏ i : Fin N, (q x) (y i)) = ∏ i : Fin N, f (y i)
        apply prod_congr rfl
        intro i _
        exact (ite_eq_right (hy i)).symm
      · rw [ite_eq_right hy]
        rw [not_forall] at hy
        obtain ⟨i, hi⟩ := hy
        have hz : (∏ j : Fin N, f (y j)) = 0 :=
          prod_eq_zero (f := fun j : Fin N => f (y j)) (mem_univ i)
            (by simp [f, not_not.mp hi])
        exact hz.symm
    _ = ∏ _ : Fin N, ∑ j, f j := (Fintype.prod_sum (fun (_ : Fin N) => f)).symm
    _ = _ := by simp [hf]

theorem census_optimumFree_row_lower (x : CensusRoster N A) :
    u ^ N ≤ ∑ y ∈ optimumFree N A, (C).P x y := by
  rw [census_optimumFree_row]
  exact pow_le_pow_left₀ hu₀ (by linarith [censusChild_optimum_le ν a S u hN hu₁ x]) _

theorem census_optimumFree_reaches (hu : 0 < u) : (C).Reaches (optimumFree N A) := by
  intro x
  have h := (pow_pos hu N).trans_le (census_optimumFree_row_lower ν a S u hN hν₀ hν hu₀ hu₁ x)
  obtain ⟨y, hy, hpos⟩ := (sum_pos_iff_of_nonneg fun y _ => (C).nonneg x y).1 h
  exact ⟨1, y, hy, by simpa only [FinChain.stepN_one] using hpos⟩

theorem census_optimumFree_entry_pos (hu : 0 < u) (hνpos : ∀ i, 0 < ν i)
    (x y : CensusRoster N A) (hy : y ∈ optimumFree N A) : 0 < (C).P x y := by
  have hm := meanFitness_pos (fitness a S) (censusFrequency x) (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  change 0 < ∏ j : Fin N, (q x) (y j)
  apply prod_pos
  intro j _
  have he : ∃ i, y j = some i := by
    cases hj : y j with
    | none => exact ((mem_optimumFree_iff y).1 hy j hj).elim
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := he
  rw [hi, mutationSelection_apply_eq ν a S u (censusFrequency x) hm.ne']
  apply add_pos_of_nonneg_of_pos
  · exact mul_nonneg (sub_nonneg.mpr hu₁)
      (div_nonneg (mul_nonneg (censusFrequency_nonneg x _) (fitness_pos a S _).le) hm.le)
  · exact mul_pos hu (hνpos i)

theorem census_optimumFree_subset_of_closed_nonempty (hu : 0 < u) (hνpos : ∀ i, 0 < ν i)
    (B : Finset (CensusRoster N A)) (hB : (C).IsClosedSet B) (hBn : B.Nonempty) :
    optimumFree N A ⊆ B := by
  obtain ⟨x, hx⟩ := hBn
  intro y hy
  by_contra hb
  exact (census_optimumFree_entry_pos ν a S u hN hν₀ hν hu₀ hu₁ hu hνpos x y hy).ne'
    (hB x hx y hb)

theorem census_optimum_survival_le_pow (t : ℕ) (x : CensusRoster N A) :
    (C).survival (optimumFree N A) t x ≤ (1 - u ^ N) ^ t := by
  have huN : u ^ N ≤ 1 := pow_le_one₀ hu₀ hu₁
  have hstep (r : CensusRoster N A) : (C).survival (optimumFree N A) 1 r ≤ 1 - u ^ N := by
    have h := (C).survival_add_sum (optimumFree N A) 1 r
    rw [FinChain.stepN_one] at h
    linarith [census_optimumFree_row_lower ν a S u hN hν₀ hν hu₀ hu₁ r]
  simpa using (census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁).survival_le_pow
    (sub_nonneg.mpr huN) hstep t 0 x

theorem census_stationary_eq_zero_of_not_mem_optimumFree (hu : 0 < u)
    (π : CensusRoster N A → ℝ) (hπ₀ : ∀ x, 0 ≤ π x) (hπ : π ᵥ* (C).P = π)
    (x : CensusRoster N A) (hx : x ∉ optimumFree N A) : π x = 0 := by
  let B := optimumFree N A
  let m := ∑ y ∈ Bᶜ, π y
  have hm₀ : 0 ≤ m := sum_nonneg fun y _ => hπ₀ y
  have hA := census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁
  have hid : m = ∑ y, π y * (C).survival B 1 y := by
    calc
      m = ∑ y ∈ Bᶜ, (π ᵥ* (C).P) y := by rw [hπ]
      _ = _ := by
        simp only [Matrix.vecMul, dotProduct, FinChain.survival, FinChain.stepN_one, mul_sum]
        exact sum_comm
  have hzero : ∑ y ∈ B, π y * (C).survival B 1 y = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [hA.survival_of_mem hy, mul_zero]
  rw [← sum_add_sum_compl B, hzero, zero_add] at hid
  have hdecay : m ≤ m * (1 - u ^ N) := by
    calc
      m = ∑ y ∈ Bᶜ, π y * (C).survival B 1 y := hid
      _ ≤ ∑ y ∈ Bᶜ, π y * (1 - u ^ N) := by
        apply sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hπ₀ y)
        simpa only [pow_one] using census_optimum_survival_le_pow ν a S u hN hν₀ hν hu₀ hu₁ 1 y
      _ = m * (1 - u ^ N) := by rw [← sum_mul]
  have hm : m = 0 := by
    by_contra h
    have hmp : 0 < m := lt_of_le_of_ne hm₀ (Ne.symm h)
    nlinarith [mul_pos hmp (pow_pos hu N)]
  apply le_antisymm _ (hπ₀ x)
  exact (single_le_sum (fun y _ => hπ₀ y) (mem_compl.2 hx)).trans_eq hm

variable [MeasurableSpace (CensusRoster N A)] [DiscreteMeasurableSpace (CensusRoster N A)]

theorem census_ae_eventually_optimumFree (hu : 0 < u) (x : CensusRoster N A) :
    ∀ᵐ ω ∂(C).pathLaw x, ∃ t, ∀ s, t ≤ s → ω s ∈ optimumFree N A :=
  (census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁).ae_eventually_mem
    (census_optimumFree_reaches ν a S u hN hν₀ hν hu₀ hu₁ hu) x

end Rhone.MarkovChain.HouseOfCards
