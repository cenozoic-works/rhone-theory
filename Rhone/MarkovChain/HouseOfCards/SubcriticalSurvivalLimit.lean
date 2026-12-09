/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.WeightedOptimumSurvival

/-! # The leading survival multiplier in the strict subcritical regime -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

theorem census_subcritical_survival_envelope_and_limit
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n+1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n)) :
    (∃ D : ℝ, 0 ≤ D ∧ ∀ n, ((1-u)/r)/(1+D/((n+1 : ℕ) : ℝ)) ≤ ρ n ∧ ρ n ≤ (1-u)/r) ∧
      Tendsto ρ atTop (𝓝 ((1-u)/r)) := by
  classical
  have hne : (univ : Finset A).Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz, sum_empty] at hν
    norm_num at hν
  obtain ⟨i, _⟩ := hne
  let : Nonempty A := ⟨i⟩
  obtain ⟨h, hpos, hmax, heig⟩ := exists_subcritical_right_weight ν a S u
    hS hu hu' hν hνpos ha hp hcr
  obtain ⟨i₀, _, hb⟩ := exists_min_image univ h ⟨none, mem_univ _⟩
  let B := h i₀
  have hB : 0 < B := hpos _
  have hmin (j : Option A) : B ≤ h j := hb j (mem_univ j)
  have hupp (j : Option A) : h j ≤ h none := by
    cases j with
    | none => exact le_rfl
    | some i => exact (hmax i).le
  let D := (h none - B) / B
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (hmin none)) hB.le
  let m := (1-u)/r
  have he (n : ℕ) : m/(1+D/((n+1 : ℕ):ℝ)) ≤ ρ n ∧ ρ n ≤ m := by
    have hbounds := census_quasiStationary_weighted_rate_sandwich ν a S u (Nat.zero_lt_succ n)
      hν₀ hν hu₀ hu₁ h B hB hmin hupp hp.1 heig (hπ n)
    have hh : D / ((n+1 : ℕ):ℝ) = (h none - B) / (((n+1 : ℕ):ℝ) * B) := by
      unfold D
      rw [div_div, mul_comm]
    rw [hh]
    exact hbounds
  refine ⟨⟨D, hD, he⟩, ?_⟩
  have hsmall : Tendsto (fun n : ℕ => D / ((n+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat D).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ => 1 + D / ((n+1 : ℕ):ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hsmall.const_add 1
  have hLower : Tendsto (fun n : ℕ => m / (1 + D / ((n+1 : ℕ):ℝ))) atTop (𝓝 m) := by
    have hh := (tendsto_const_nhds (x := m)).div hden one_ne_zero
    rw [div_one] at hh
    exact hh.congr (fun _ => rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds
    (fun n => (he n).1) (fun n => (he n).2)

end Rhone.MarkovChain.HouseOfCards
