/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.FullTransport
public import Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError
public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1
public import Rhone.MarkovChain.JumpProcesses.FiniteStationaryIterationTracking

/-! # Uniform finite-horizon tracking of the full deterministic census update -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "D" => mutationSelection ν a S u

theorem census_expectN_full_tracking_le (hS : 0 < S) (b : ℝ) (hb : 0 < b)
    (hfitness : ∀ j, b ≤ fitness a S j) (t : ℕ) (x : CensusRoster N A) :
    (C).expectN t (fun y => finiteArrayL1 (censusFrequency y) ((D^[t]) (censusFrequency x))) x ≤
      (Fintype.card (Option A) : ℝ) * Real.sqrt (1 / (4 * (N : ℝ))) *
        ∑ j ∈ range t, (2 / b) ^ j := by
  let E := {p : Option A → ℝ // (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}
  let F (x : CensusRoster N A) : E :=
    ⟨censusFrequency x, censusFrequency_nonneg x, censusFrequency_sum hN x⟩
  let U (p : E) : E := ⟨D p.val,
    mutationSelection_prob ν a S u p.val hν₀ hν hu₀ hu₁ p.property.1 p.property.2⟩
  let dist (p q : E) := finiteArrayL1 p.val q.val
  let M := optimumEffectMatrix (1-u) (fun j => u * ν j) (effectFaceMatrix ν a S u)
  have hνredraw₀ (j : Option A) : 0 ≤ redraw ν j := by
    cases j with
    | none => exact le_rfl
    | some i => exact hν₀ i
  have hνredraw : ∑ j, redraw ν j = 1 := by simpa [Fintype.sum_option, redraw] using hν
  have hmarkov := Dynamics.MutationModels.pim_markov u (redraw ν) hνredraw₀ hνredraw hu₀ hu₁
  have hrow (i : Option A) : ∑ j, M i j = fitness a S i := by
    unfold M
    simp_rw [optimumEffectMatrix_eq_fitness_mul_pim]
    rw [← mul_sum, hmarkov.2 i, mul_one]
  have hM (i j : Option A) : 0 ≤ M i j := by
    unfold M
    rw [optimumEffectMatrix_eq_fitness_mul_pim]
    exact mul_nonneg (fitness_pos a S i).le (hmarkov.1 i j)
  have hNstep (p : E) : D p.val = normalizedPositiveMatrixStep M p.val := by
    simpa only [M, Function.iterate_one, pow_one] using
      mutationSelection_iterate_eq_optimumEffectPower ν a S u hν₀ hν hu₀ hu₁
        p.val p.property.1 p.property.2 1
  have hlip (p q : E) : dist (U p) (U q) ≤ (2 / b) * dist p q := by
    change finiteArrayL1 (D p.val) (D q.val) ≤ _
    rw [hNstep, hNstep]
    exact normalizedMatrixStep_l1_le M hM b hb (fun i => (hrow i).symm ▸ hfitness i)
      (fun i => (hrow i).symm ▸ fitness_le_one a S hS i)
      p.val q.val p.property.1 q.property.1 p.property.2 q.property.2
  let η := (Fintype.card (Option A) : ℝ) * Real.sqrt (1 / (4 * (N : ℝ)))
  have hη (z : CensusRoster N A) : (C).expect (fun y => dist (F y) (U (F z))) z ≤ η := by
    simpa only [dist, F, U, η, finiteArrayL1, card_univ] using
      censusFrequency_expect_sum_abs_le ν a S u hN hν₀ hν hu₀ hu₁ z univ
  have hiter (n : ℕ) : (((U^[n]) (F x)).val) = (D^[n]) (censusFrequency x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      change D (((U^[n]) (F x)).val) = _
      rw [ih]
  have htrack := FinChain.expectN_iteration_tracking_le (C) F U dist
    (fun p => finiteArrayL1_self p.val) (fun p q r => finiteArrayL1_triangle p.val q.val r.val)
    (2 / b) η (by positivity) hlip hη t x
  simpa only [dist, F, η, hiter] using htrack

end Rhone.MarkovChain.HouseOfCards
