/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Anytime crossing bound for initialized nonnegative martingales -/

@[expose] public section
open MeasureTheory Finset Filter
open scoped Topology NNReal ENNReal
namespace Rhone.Computation.Betting

def crossingAt {Ω : Type*} (wealth : ℕ → Ω → ℝ) (threshold : ℝ) (n : ℕ) : Set Ω :=
  {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => wealth k ω}

theorem finite_crossing_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    {wealth : ℕ → Ω → ℝ} (hm : Martingale wealth filtration μ)
    (hnonneg : 0 ≤ wealth) (hinit : ∀ ω, wealth 0 ω = 1) (threshold : ℝ≥0) (n : ℕ) :
    μ (crossingAt wealth threshold n) ≤ (threshold : ENNReal)⁻¹ := by
  have htotal : ∫ ω, wealth n ω ∂μ = 1 := by
    have h := hm.setIntegral_eq (i := 0) (j := n) (Nat.zero_le n) MeasurableSet.univ
    simpa [hinit] using h.symm
  have hmax := maximal_ineq hm.submartingale hnonneg (ε := threshold) n
  have hint : (∫ ω in crossingAt wealth threshold n, wealth n ω ∂μ) ≤ 1 := by
    exact (setIntegral_le_integral (hm.integrable n) (ae_of_all μ (hnonneg n))).trans_eq htotal
  apply ENNReal.le_inv_iff_mul_le.mpr
  rw [mul_comm]
  exact hmax.trans ((ENNReal.ofReal_le_ofReal hint).trans_eq ENNReal.ofReal_one)

theorem crossingAt_monotone {Ω : Type*} (wealth : ℕ → Ω → ℝ) (threshold : ℝ) :
    Monotone (crossingAt wealth threshold) := by
  intro n m hnm ω hω
  change threshold ≤ _ at hω ⊢
  apply le_trans hω
  apply sup'_le
  intro k hk
  exact le_sup' (fun j => wealth j ω) (mem_range.mpr
    (lt_of_lt_of_le (mem_range.mp hk) (Nat.add_le_add_right hnm 1)))

theorem anytime_crossing_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    {wealth : ℕ → Ω → ℝ} (hm : Martingale wealth filtration μ)
    (hnonneg : 0 ≤ wealth) (hinit : ∀ ω, wealth 0 ω = 1) (threshold : ℝ≥0) :
    μ (⋃ n, crossingAt wealth threshold n) ≤ (threshold : ENNReal)⁻¹ := by
  exact le_of_tendsto (tendsto_measure_iUnion_atTop (crossingAt_monotone wealth threshold))
    (Eventually.of_forall (finite_crossing_bound hm hnonneg hinit threshold))

end Rhone.Computation.Betting
