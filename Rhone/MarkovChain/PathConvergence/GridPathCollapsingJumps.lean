/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.Probability.Skorokhod.CollapsingJumps

/-! # Consecutive discrete changes obstruct a continuous-time J1 limit -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod MeasureTheory Filter Topology
open scoped ENNReal

theorem integerGridPath_hasTwoChanges_of_adjacent {T c : ℝ} {S : Type*} [MetricSpace S]
    (hc : 0 < c) (hT : 0 < T) (w : ℕ → S) {i : ℕ} (hi : i + 2 ≤ ⌊T / c⌋₊)
    (h₁ : w i ≠ w (i + 1)) (h₂ : w (i + 1) ≠ w (i + 2)) :
    HasTwoChanges (2 * c) (integerGridPath c hT w) := by
  let tick (j : ℕ) (hj : j ≤ ⌊T / c⌋₊) : Set.Icc (0 : ℝ) T :=
    ⟨(j : ℝ) * c, mul_nonneg (Nat.cast_nonneg _) hc.le,
      (le_div_iff₀ hc).1 ((Nat.cast_le.mpr hj).trans (Nat.floor_le (div_nonneg hT.le hc.le)))⟩
  have ht (j : ℕ) (hj : j ≤ ⌊T / c⌋₊) : integerGridPath c hT w (tick j hj) = w j := by
    rw [integerGridPath_apply hc hT]
    change w ⌊(j : ℝ) * c / c⌋₊ = w j
    rw [mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast]
  refine ⟨tick i (by omega), tick (i + 1) (by omega), tick (i + 2) hi, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hc.le
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hc.le
  · change ((i + 2 : ℕ) : ℝ) * c - (i : ℝ) * c ≤ 2 * c
    push_cast
    linarith
  · simpa only [ht] using h₁
  · simpa only [ht] using h₂

theorem not_tendsto_integerGridPath_of_frequently_adjacentChanges
    {T : ℝ} {S : Type*} [MetricSpace S] [Finite S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (hT : 0 < T) (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hc0 : Tendsto c atTop (𝓝 0)) (μ : ℕ → ProbabilityMeasure (ℕ → S))
    {p : ℝ≥0∞} (hp : 0 < p)
    (hprob : ∃ᶠ N in atTop, p ≤ (μ N : Measure (ℕ → S))
      {w | ∃ i : ℕ, i + 2 ≤ ⌊T / c N⌋₊ ∧ w i ≠ w (i + 1) ∧ w (i + 1) ≠ w (i + 2)})
    (ν : ProbabilityMeasure (D T S)) :
    ¬ Tendsto (fun N => (μ N).map (integerGridPath (c N) hT)) atTop (𝓝 ν) := by
  have hd : Tendsto (fun N => 2 * c N) atTop (𝓝 0) := by simpa using hc0.const_mul 2
  refine not_tendsto_probabilityMeasure_j1_of_frequently_twoChanges
    (fun N => (μ N).map (integerGridPath (c N) hT)) hd hp ?_ ν
  refine (hprob.and_eventually hc).mono ?_
  rintro N ⟨hN, hcN⟩
  refine hN.trans ((measure_mono ?_).trans
    (Measure.le_map_apply (measurable_integerGridPath (c N) hT).aemeasurable _))
  rintro w ⟨i, hi, h₁, h₂⟩
  exact integerGridPath_hasTwoChanges_of_adjacent hcN hT w hi h₁ h₂

end Rhone.MarkovChain
