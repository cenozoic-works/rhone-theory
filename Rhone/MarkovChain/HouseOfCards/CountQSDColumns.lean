/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.SubcriticalMomentLimit

/-! # Exact count columns of the finite live census eigenlaw -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁

def censusOptimumCountRow (x : CensusRoster N A) (j : ℕ) : ℝ :=
  ∑ y with censusCount y none = j, (C).P x y

theorem censusOptimumCountRow_bounds (x : CensusRoster N A) (j : ℕ) :
    0 ≤ censusOptimumCountRow ν a S u hν₀ hν hu₀ hu₁ hN x j ∧
      censusOptimumCountRow ν a S u hν₀ hν hu₀ hu₁ hN x j ≤ 1 := by
  unfold censusOptimumCountRow
  refine ⟨sum_nonneg fun y _ => (C).nonneg x y, ?_⟩
  calc
    _ ≤ ∑ y, (C).P x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (C).nonneg x y
    _ = 1 := (C).row_sum x

def censusQSDCountJoint (π : LiveCensus N A → ℝ) (i j : ℕ) : ℝ :=
  ∑ x with censusCount x.val none = i,
    π x * censusOptimumCountRow ν a S u hν₀ hν hu₀ hu₁ hN x.val j

theorem censusQSDCountJoint_bounds {π : LiveCensus N A → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (i j : ℕ) :
    0 ≤ censusQSDCountJoint ν a S u hν₀ hν hu₀ hu₁ hN π i j ∧
      censusQSDCountJoint ν a S u hν₀ hν hu₀ hu₁ hN π i j ≤ censusQSDCountWeight π i := by
  unfold censusQSDCountJoint censusQSDCountWeight
  refine ⟨sum_nonneg fun x _ => mul_nonneg (hπ x) ?_, sum_le_sum fun x _ => ?_⟩
  · exact (censusOptimumCountRow_bounds ν a S u hν₀ hν hu₀ hu₁ hN x.val j).1
  · exact mul_le_of_le_one_right (hπ x)
      (censusOptimumCountRow_bounds ν a S u hν₀ hν hu₀ hu₁ hN x.val j).2

omit hν₀ hν hu₀ hu₁ hN in
theorem censusQSDCountWeight_zero (π : LiveCensus N A → ℝ) : censusQSDCountWeight π 0 = 0 := by
  unfold censusQSDCountWeight
  apply sum_eq_zero
  intro x hx
  have hzero := (mem_filter.1 hx).2
  have hfree := mem_compl.1 x.property
  rw [mem_optimumFree_iff, not_forall] at hfree
  obtain ⟨i, hi⟩ := hfree
  have hpos : 0 < censusCount x.val none := by
    unfold censusCount
    exact card_pos.mpr ⟨i, mem_filter.2 ⟨mem_univ _, not_not.mp hi⟩⟩
  simp [hzero] at hpos

private theorem live_count_of_pos (y : CensusRoster N A) {j : ℕ}
    (hj : 0 < j) (hcount : censusCount y none = j) : y ∈ (optimumFree N A)ᶜ := by
  apply mem_compl.2
  intro hy
  have hnone := (mem_optimumFree_iff y).1 hy
  have hz : censusCount y none = 0 := by
    unfold censusCount
    have hempty : (univ.filter (fun i : Fin N => y i = none)) = ∅ :=
      filter_eq_empty_iff.mpr (fun i _ => hnone i)
    rw [hempty, card_empty]
  exact hj.ne' (hcount.symm.trans hz)

private theorem censusOptimumCountRow_eq_live (x : LiveCensus N A) {j : ℕ} (hj : 0 < j) :
    censusOptimumCountRow ν a S u hν₀ hν hu₀ hu₁ hN x.val j =
      ∑ y : LiveCensus N A with censusCount y.val none = j, (K) x y := by
  unfold censusOptimumCountRow
  change _ = ∑ y : LiveCensus N A with censusCount y.val none = j, (C).P x.val y.val
  simp only [sum_filter]
  rw [← sum_subtype (optimumFree N A)ᶜ (fun _ => Iff.rfl)
    (fun y : CensusRoster N A => if censusCount y none = j then (C).P x.val y else 0)]
  apply (sum_subset (subset_univ _) ?_).symm
  intro y _ hy
  have hcount : censusCount y none ≠ j := fun he => hy (live_count_of_pos y hj he)
  simp [hcount]

theorem censusQSDCountJoint_tsum_eq {ρ : ℝ} {π : LiveCensus N A → ℝ}
    (hπ : IsPositiveMatrixEigenlaw (K) ρ π) {j : ℕ} (hj : 0 < j) :
    (∑' i, censusQSDCountJoint ν a S u hν₀ hν hu₀ hu₁ hN π i j) =
      ρ * censusQSDCountWeight π j := by
  classical
  rw [tsum_eq_sum (s := range (N + 1))]
  · unfold censusQSDCountJoint censusQSDCountWeight
    rw [sum_fiberwise_of_maps_to (fun x (_ : x ∈ univ) =>
      mem_range.mpr (Nat.lt_succ_of_le (censusCount_le x.val none)))]
    simp_rw [censusOptimumCountRow_eq_live ν a S u hν₀ hν hu₀ hu₁ hN _ hj, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    exact hπ.2.2.2 y
  · intro i hi
    have hi' : N < i := by simpa using hi
    have hh := censusQSDCountJoint_bounds ν a S u hν₀ hν hu₀ hu₁ hN
      (fun x => (hπ.2.1 x).le) i j
    exact le_antisymm (hh.2.trans_eq (censusQSDCountWeight_eq_zero π hi')) hh.1

end Rhone.MarkovChain.HouseOfCards
