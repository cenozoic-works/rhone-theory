/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Samplers.FairBitCostProof
public import Mathlib.Probability.Distributions.Bernoulli

/-! # Distribution of the ideal fair-bit Bernoulli output -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace Rhone.Computation.FairPrefix

noncomputable def output (μ : Measure (ℕ → Bool))
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) : (ℕ → Bool) → ℕ :=
  (⋃ n, successAt (bitsSource μ hfair) p n).indicator (fun _ => 1)

theorem measurable_success {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) :
    MeasurableSet (⋃ n, successAt (bitsSource μ hfair) p n) := by
  apply MeasurableSet.iUnion
  intro n
  exact (SamplerLimit.trueTickets n p).measurableSet.preimage (measurable_binaryTicket n)

theorem output_hasLaw {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : Set.Icc (0 : ℝ) 1) :
    HasLaw (output μ hfair p) (bernoulliMeasure (1 : ℕ) 0 p) μ := by
  have hm := measurable_success hfair p
  have h := hasLaw_indicator_bernoulliMeasure (P := μ) (1 : ℕ) hm.nullMeasurableSet
  have hp : μ.real (⋃ n, successAt (bitsSource μ hfair) p n) = (p : ℝ) := by
    rw [measureReal_def, fair_bits_bernoulli hfair p.2.1 p.2.2,
      ENNReal.toReal_ofReal p.2.1]
  have hparam : (⟨μ.real (⋃ n, successAt (bitsSource μ hfair) p n), by simp⟩ :
      Set.Icc (0 : ℝ) 1) = p := Subtype.ext hp
  simpa only [output, hparam] using h

end Rhone.Computation.FairPrefix
