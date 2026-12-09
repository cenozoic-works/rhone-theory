/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedSimplexCentralPowers
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Probability weak limits on the compact ranked simplex -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Filter TopologicalSpace
open scoped Topology

/-- Source: schweinsberg2000, p. 32. -/
instance rankedSimplexMeasurableSpace : MeasurableSpace RankedSimplex := borel RankedSimplex

/-- Source: schweinsberg2000, p. 32. -/
instance rankedSimplexBorelSpace : BorelSpace RankedSimplex := ⟨rfl⟩

/-- Source: schweinsberg2000, p. 32. -/
instance rankedSimplexT2Space : T2Space RankedSimplex :=
  inferInstanceAs (T2Space ↥rankedSimplexSet)

/-- Source: schweinsberg2000, p. 32. -/
instance rankedSimplexSecondCountableTopology : SecondCountableTopology RankedSimplex :=
  inferInstanceAs (SecondCountableTopology ↥rankedSimplexSet)

/-- Source: schweinsberg2000, p. 32. -/
instance rankedSimplexMetrizableSpace : MetrizableSpace RankedSimplex :=
  inferInstanceAs (MetrizableSpace ↥rankedSimplexSet)

/-- Source: schweinsberg2000, Lemma 26, pp. 32–34. -/
theorem rankedSimplex_probability_subsequence (μ : ℕ → ProbabilityMeasure RankedSimplex) :
    ∃ (ν : ProbabilityMeasure RankedSimplex) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) :=
  SeqCompactSpace.tendsto_subseq μ

/-- Source: schweinsberg2000, Lemma 26, pp. 32–34. -/
theorem rankedSimplex_central_integral_tendsto {μ : ℕ → ProbabilityMeasure RankedSimplex}
    {ν : ProbabilityMeasure RankedSimplex} (hμ : Tendsto μ atTop (𝓝 ν))
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n => ∫ x, rankedSimplexCentralPower k x ∂(μ n : Measure RankedSimplex))
      atTop (𝓝 (∫ x, rankedSimplexCentralPower k x ∂(ν : Measure RankedSimplex))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_rankedSimplexCentralPower hk⟩)

/-- Source: schweinsberg2000, Lemma 26, pp. 32–34. -/
theorem rankedSimplex_probability_subsequence_central
    (μ : ℕ → ProbabilityMeasure RankedSimplex) :
    ∃ (ν : ProbabilityMeasure RankedSimplex) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧ ∀ k : ℕ, 2 ≤ k →
        Tendsto (fun n => ∫ x, rankedSimplexCentralPower k x ∂(μ (φ n) : Measure RankedSimplex))
          atTop (𝓝 (∫ x, rankedSimplexCentralPower k x ∂(ν : Measure RankedSimplex))) := by
  obtain ⟨ν, φ, hφ, hν⟩ := rankedSimplex_probability_subsequence μ
  exact ⟨ν, φ, hφ, hν, fun _ hk => rankedSimplex_central_integral_tendsto hν hk⟩

/-- Source: schweinsberg2000, Lemma 26, pp. 32–34. -/
theorem rankedSimplex_central_moments_represented_of_tendsto
    (μ : ℕ → ProbabilityMeasure RankedSimplex) (L : ℕ → ℝ)
    (hL : ∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n => ∫ x, rankedSimplexCentralPower k x ∂(μ n : Measure RankedSimplex))
      atTop (𝓝 (L k))) :
    ∃ ν : ProbabilityMeasure RankedSimplex, ∀ k : ℕ, 2 ≤ k →
      ∫ x, rankedSimplexCentralPower k x ∂(ν : Measure RankedSimplex) = L k := by
  obtain ⟨ν, φ, hφ, _, hν⟩ := rankedSimplex_probability_subsequence_central μ
  refine ⟨ν, fun k hk => ?_⟩
  exact tendsto_nhds_unique (hν k hk) ((hL k hk).comp hφ.tendsto_atTop)

end Rhone.Coalescent
