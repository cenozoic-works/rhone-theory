/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusConditionalAttraction

/-! # Unconditioned finite-horizon bounds for live quasi-stationary laws -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Matrix

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁
local notation "K" => censusKilledMatrix ν a S u hN hν₀ hν hu₀ hu₁

theorem census_quasiStationary_live_marginal {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) (t : ℕ) (y : LiveCensus N A) :
    (∑ x : LiveCensus N A, p x * (C).stepN t x.val y.val) = r ^ t * p y := by
  have hK : ∀ i j, 0 ≤ (K) i j := fun i j => (C).nonneg i.val j.val
  have hd : (fun x => p x / p x) = (fun _ => (1 : ℝ)) := by
    funext x
    exact div_self (hp.2.1 x).ne'
  have h := positiveMatrix_power_density (K) hp hK p t y
  rw [hd, FinChain.expectN_const, mul_one] at h
  simpa only [Matrix.vecMul, dotProduct, censusKilledMatrix_pow_eq_stepN] using h

theorem census_quasiStationary_expectN_ge_alive {r : ℝ} {p : LiveCensus N A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (K) r p) (t : ℕ) (g : CensusRoster N A → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    r ^ t * (∑ y : LiveCensus N A, p y * g y.val) ≤
      ∑ x : LiveCensus N A, p x * (C).expectN t g x.val := by
  classical
  calc
    _ = ∑ y : LiveCensus N A, (∑ x : LiveCensus N A, p x * (C).stepN t x.val y.val) *
        g y.val := by
      simp_rw [census_quasiStationary_live_marginal ν a S u hN hν₀ hν hu₀ hu₁ hp t]
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x : LiveCensus N A, p x * ∑ y : LiveCensus N A, (C).stepN t x.val y.val *
        g y.val := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp_rw [mul_assoc, ← mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp.2.1 x).le
      unfold FinChain.expectN
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subtype (optimumFree N A)ᶜ
        (fun _ => Iff.rfl) (fun y : CensusRoster N A => (C).stepN t x.val y * g y)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg ((C).stepN_nonneg t x.val y) (hg y)

end Rhone.MarkovChain.HouseOfCards
