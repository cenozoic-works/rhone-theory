/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.SubcriticalPoissonClusters

/-! # The subcritical finite censuses converge to the Poisson count QSD -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Filter Finset
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

theorem census_subcritical_quasiStationary_poissonQSD_limit
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    let m := (1 - u) / r
    ∃ ζ : ℕ → ℝ, IsPoissonCountQSD m ζ ∧ (∀ q, IsPoissonCountQSD m q → q = ζ) ∧
      Tendsto (fun n => censusQSDCountWeight (π n)) atTop (𝓝 ζ) ∧
      ∀ k : ℕ, Summable (fun j => ζ j * (j : ℝ) ^ k) ∧
        Tendsto (fun n => ∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ k)
          atTop (𝓝 (∑' j, ζ j * (j : ℝ) ^ k)) := by
  let m := (1 - u) / r
  have hm : 0 < m := div_pos (sub_pos.mpr hu') hp.1
  obtain ⟨ζ, hζ, _⟩ := exists_census_subcritical_poissonQSD_cluster
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ
  have huniq (q : ℕ → ℝ) (hq : IsPoissonCountQSD m q) : q = ζ :=
    isPoissonCountQSD_unique hm hq hζ
  have hc := census_subcritical_poissonQSD_count_tendsto_of_unique
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ ζ huniq
  exact ⟨ζ, hζ, huniq, hc, fun k => census_subcritical_quasiStationary_count_moments_tendsto
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ ζ (tendsto_pi_nhds.1 hc) k⟩

end Rhone.MarkovChain.HouseOfCards
