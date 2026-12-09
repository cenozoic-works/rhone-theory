/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError
public import Rhone.MarkovChain.HouseOfCards.EffectFaceAttraction
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! # The rare-optimum one-generation Poisson limit -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" n => censusChain ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁

theorem census_optimumCount_child_intensity {N : ℕ} (hN : 0 < N) (x : CensusRoster N A) :
    (N : ℝ) * mutationSelection ν a S u (censusFrequency x) none =
      ((1-u) * (censusCount x none : ℝ)) / ∑ i, censusFrequency x i * fitness a S i := by
  have hm := meanFitness_pos (fitness a S) (censusFrequency x) (fitness_pos a S)
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  rw [mutationSelection_apply_eq ν a S u (censusFrequency x) hm.ne' none]
  simp only [fitness, mul_one, redraw, mul_zero, add_zero, censusFrequency_eq_count x none]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp [hN', hm.ne']

private theorem tendsto_binomRow_succ_of_intensity {q : ℕ → ℝ} {m : ℝ} (j : ℕ)
    (h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) * q n) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => binomRow (n+1) (q n) j)
      atTop (𝓝 (Real.exp (-m) * m ^ j / (j.factorial : ℝ))) := by
  let p (n : ℕ) := q (n-1)
  have h' : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 m) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa [p, Function.comp_def] using h
  have hlim := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j h'
  have hshift := hlim.comp (tendsto_add_atTop_nat 1)
  simpa [p, binomRow, Function.comp_def] using hshift

theorem tendsto_census_optimumCount_row_of_mean_fitness
    (x : ∀ n : ℕ, CensusRoster (n+1) A) (k j : ℕ) {m : ℝ} (hm : 0 < m)
    (hcount : ∀ᶠ n in atTop, censusCount (x n) none = k)
    (hmean : Tendsto (fun n => ∑ i, censusFrequency (x n) i * fitness a S i) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => ∑ y with censusCount y none = j, (C n).P (x n) y)
      atTop (𝓝 (Real.exp (-((1-u)*(k:ℝ)/m)) *
        (((1-u)*(k:ℝ)/m) ^ j) / (j.factorial : ℝ))) := by
  simp_rw [censusCount_row_eq_binom ν a S u _ hν₀ hν hu₀ hu₁]
  apply tendsto_binomRow_succ_of_intensity
  simp_rw [census_optimumCount_child_intensity ν a S u (Nat.zero_lt_succ _)]
  have hdiv := (tendsto_const_nhds (x := (1-u)*(k:ℝ))).div hmean hm.ne'
  refine hdiv.congr' ?_
  filter_upwards [hcount] with n hn
  rw [hn]
  rfl

theorem tendsto_census_optimumCount_row_of_effect_equilibrium
    (x : ∀ n : ℕ, CensusRoster (n+1) A) (k j : ℕ)
    {r : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p)
    (hcount : ∀ᶠ n in atTop, censusCount (x n) none = k)
    (hfreq : Tendsto (fun n => censusFrequency (x n)) atTop (𝓝 (Option.elim' 0 p))) :
    Tendsto (fun n : ℕ => ∑ y with censusCount y none = j, (C n).P (x n) y)
      atTop (𝓝 (Real.exp (-((1-u)*(k:ℝ)/r)) *
        (((1-u)*(k:ℝ)/r) ^ j) / (j.factorial : ℝ))) := by
  have hr : r = ∑ i, p i * fitness a S (some i) := calc
    r = ∑ j, r * p j := by rw [← mul_sum, hp.2.2.1, mul_one]
    _ = ∑ j, ∑ i, p i * effectFaceMatrix ν a S u i j :=
      sum_congr rfl fun j _ => (hp.2.2.2 j).symm
    _ = ∑ i, p i * fitness a S (some i) := by
      rw [sum_comm]
      simp_rw [← mul_sum, effectFaceMatrix_sum_row ν a S u hν₀ hν hu₀ hu₁]
  have hlim : Tendsto (fun n => ∑ i, censusFrequency (x n) i * fitness a S i) atTop
      (𝓝 (∑ i, (Option.elim' 0 p) i * fitness a S i)) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 hfreq) i).mul_const _
  rw [Fintype.sum_option, Option.elim'_none, zero_mul, zero_add] at hlim
  simp only [Option.elim'_some, ← hr] at hlim
  exact tendsto_census_optimumCount_row_of_mean_fitness ν a S u hν₀ hν hu₀ hu₁
    x k j hp.1 hcount hlim

end Rhone.MarkovChain.HouseOfCards
