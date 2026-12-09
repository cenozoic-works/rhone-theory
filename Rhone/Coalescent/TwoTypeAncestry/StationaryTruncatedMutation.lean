/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryBranchLengths
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit

/-! # Poisson-marked descendant counts on the stationary truncated trees -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory ProbabilityTheory Rhone.Probability
open Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

theorem finitePoissonCountKernel_truncatedBranchLengthBins [TopologicalSpace Parts] {T : ℝ}
    (θ : ℝ≥0) (p : D T Parts) :
    finitePoissonCountKernel θ (truncatedBranchLengthBins p) =
      Measure.pi (fun i => poissonMeasure (θ * Real.toNNReal (truncatedBranchLengthBins p i))) :=
  rfl

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

theorem tendsto_twoTypeStationary_truncatedMutationCounts
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
    (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)
    (husum : ∀ N, ∑ i, u N i = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ)))
    (hT : 0 < T) (θ : ℝ≥0) :
    let P := twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT
    let ν := (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
      |>.pathProbabilityMeasure ⊥ hT
    Tendsto (fun N => finitePoissonCountMixture θ ((P N).map truncatedBranchLengthBins)) atTop
      (𝓝 (finitePoissonCountMixture θ (ν.map truncatedBranchLengthBins))) := by
  intro P ν
  apply tendsto_finitePoissonCountMixture θ
  exact tendsto_twoTypeStationary_truncatedBranchLengthBins
    (α := α) w ρ ε hw hρ hε u hu₀ hu husum hφ hr hwlim hρlim hc hεpos η hη hT

end Rhone.Coalescent
