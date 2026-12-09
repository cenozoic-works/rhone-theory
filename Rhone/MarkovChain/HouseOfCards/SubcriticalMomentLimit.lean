/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.DiscreteCountMomentLimit
public import Rhone.MarkovChain.HouseOfCards.SubcriticalCountHigherMoments

/-! # Moment convergence given pointwise convergence of the subcritical count law -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Filter Finset
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def censusQSDCountWeight (π : LiveCensus N A → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ univ.filter (fun x : LiveCensus N A => censusCount x.val none = j), π x

theorem censusQSDCountWeight_eq_zero (π : LiveCensus N A → ℝ) {j : ℕ} (hj : N < j) :
    censusQSDCountWeight π j = 0 := by
  classical
  unfold censusQSDCountWeight
  apply sum_eq_zero
  intro x hx
  exact (hj.not_ge ((mem_filter.1 hx).2 ▸ censusCount_le x.val none)).elim

theorem censusQSDCountWeight_tsum_pow (π : LiveCensus N A → ℝ) (k : ℕ) :
    (∑' j, censusQSDCountWeight π j * (j : ℝ) ^ k) =
      ∑ x, π x * (censusCount x.val none : ℝ) ^ k := by
  classical
  rw [tsum_eq_sum (s := range (N + 1))]
  · unfold censusQSDCountWeight
    simp_rw [sum_mul]
    calc
      _ = ∑ j ∈ range (N + 1), ∑ x ∈ univ with censusCount x.val none = j,
          π x * (censusCount x.val none : ℝ) ^ k := by
        apply sum_congr rfl
        intro j _
        exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
      _ = _ := sum_fiberwise_of_maps_to (fun x (_ : x ∈ univ) =>
        mem_range.mpr (Nat.lt_succ_of_le (censusCount_le x.val none))) _
  · intro j hj
    rw [censusQSDCountWeight_eq_zero π (by simpa using hj), zero_mul]

variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

theorem census_subcritical_quasiStationary_count_moments_tendsto
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n))
    (q : ℕ → ℝ)
    (hlim : ∀ j, Tendsto (fun n => censusQSDCountWeight (π n) j) atTop (𝓝 (q j))) (k : ℕ) :
    Summable (fun j => q j * (j : ℝ) ^ k) ∧
      Tendsto (fun n => ∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ k)
        atTop (𝓝 (∑' j, q j * (j : ℝ) ^ k)) := by
  classical
  obtain ⟨B, _, hbound⟩ := exists_subcritical_census_quasiStationary_optimum_count_pow_bound
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ (k + 2)
  have hq (n j : ℕ) : 0 ≤ censusQSDCountWeight (π n) j := sum_nonneg fun x _ =>
    ((hπ n).2.1 x).le
  have hq₀ (n : ℕ) : censusQSDCountWeight (π n) 0 ≤ 1 := by
    rw [← (hπ n).2.2.1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ((hπ n).2.1 x).le
  have hs (n : ℕ) : Summable (fun j => censusQSDCountWeight (π n) j * (j : ℝ) ^ (k + 2)) := by
    refine summable_of_ne_finset_zero (s := range (n + 2)) fun j hj => ?_
    have hj' : n + 1 < j := by
      simp only [mem_range, not_lt] at hj
      omega
    rw [censusQSDCountWeight_eq_zero (π n) hj', zero_mul]
  have hB' (n : ℕ) : (∑' j, censusQSDCountWeight (π n) j * (j : ℝ) ^ (k + 2)) ≤ B := by
    rw [censusQSDCountWeight_tsum_pow]
    exact hbound n
  obtain ⟨hfin, hconv⟩ :=
    tendsto_count_pow_moment_of_pointwise _ q hq hq₀ hlim k B hs hB'
  exact ⟨hfin, hconv.congr fun n => censusQSDCountWeight_tsum_pow (π n) k⟩

end Rhone.MarkovChain.HouseOfCards
