/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryTracking
public import Rhone.MarkovChain.HouseOfCards.CensusUniformSurvival
public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1

/-! # Quasi-stationary transfer with bounded deterministic tracking bias -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁
local notation "D" => mutationSelection ν a S u

theorem census_quasiStationary_l1_le_bias_add_tracking
    (hS : 0 < S) (hu : u < 1) {r : ℝ} {π : LiveCensus N A → ℝ}
    (hπ : IsPositiveMatrixEigenlaw (K) r π) (p : Option A → ℝ) (t : ℕ) (B E : ℝ)
    (hclose : ∀ x : LiveCensus N A, finiteArrayL1 ((D^[t]) (censusFrequency x.val)) p ≤ B)
    (htrack : ∀ x : LiveCensus N A, (C).expectN t (fun y =>
      finiteArrayL1 (censusFrequency y) ((D^[t]) (censusFrequency x.val))) x.val ≤ E) :
    (∑ x : LiveCensus N A, π x * finiteArrayL1 (censusFrequency x.val) p) ≤
      B + E / (1 - Real.exp (-(1-u))) ^ t := by
  let g (x : CensusRoster N A) := finiteArrayL1 (censusFrequency x) p
  let e (x : CensusRoster N A) := max 0 (g x - B)
  let r₀ := 1 - Real.exp (-(1-u))
  have hr₀ : 0 < r₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hre : r₀ ≤ r := census_quasiStationary_rate_ge_uniform ν a S u hN hν₀ hν hu₀ hu₁ hS hπ
  have hpoint (x : LiveCensus N A) : (C).expectN t e x.val ≤ E := by
    apply LE.le.trans _ (htrack x)
    apply (C).expectN_mono
    intro y
    apply max_le
    · exact sum_nonneg (fun _ _ => abs_nonneg _)
    · dsimp [g]
      linarith [finiteArrayL1_triangle (censusFrequency y)
        ((D^[t]) (censusFrequency x.val)) p, hclose x]
  have hsum : r ^ t * (∑ x : LiveCensus N A, π x * e x.val) ≤ E := calc
    _ ≤ ∑ x : LiveCensus N A, π x * (C).expectN t e x.val :=
      census_quasiStationary_expectN_ge_alive ν a S u hN hν₀ hν hu₀ hu₁ hπ t e
        (fun _ => le_max_left _ _)
    _ ≤ ∑ x : LiveCensus N A, π x * E := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hpoint x) (hπ.2.1 x).le
    _ = _ := by rw [← sum_mul, hπ.2.2.1, one_mul]
  have hs : 0 ≤ ∑ x : LiveCensus N A, π x * e x.val :=
    sum_nonneg fun x _ => mul_nonneg (hπ.2.1 x).le (le_max_left _ _)
  have hrate : r₀ ^ t * (∑ x : LiveCensus N A, π x * e x.val) ≤ E :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le hre t) hs).trans hsum
  calc
    _ ≤ ∑ x : LiveCensus N A, π x * (B + e x.val) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
        have he : g x.val - B ≤ e x.val := le_max_right _ _
        change g x.val ≤ _
        linarith) (hπ.2.1 x).le
    _ = B + ∑ x : LiveCensus N A, π x * e x.val := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hπ.2.2.1, one_mul]
    _ ≤ _ := add_le_add le_rfl ((le_div_iff₀ (pow_pos hr₀ _)).2 (by
      rw [mul_comm]
      exact hrate))

end Rhone.MarkovChain.HouseOfCards
