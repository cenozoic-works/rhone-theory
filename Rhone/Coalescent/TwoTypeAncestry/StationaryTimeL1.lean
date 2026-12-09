/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridFDD
public import Rhone.Probability.Skorokhod.TimeL1

/-! # Time L1 limits of stationary two-type genealogies -/

@[expose] public section

namespace Rhone.Coalescent

noncomputable section

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

variable (κ : Measure (Set.Icc (0 : ℝ) T)) [IsFiniteMeasure κ]

local instance : MeasurableSpace (Lp ℝ 1 κ) := borel _
local instance : BorelSpace (Lp ℝ 1 κ) := ⟨rfl⟩

theorem tendsto_twoTypeStationary_pathTimeL1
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
    (hT : 0 < T) (g : Parts → ℝ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    let P := twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT
    let ν := (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
      |>.pathProbabilityMeasure ⊥ hT
    let F := pathTimeL1 hT.le κ g C hC
    Tendsto (fun N => (P N).map F) atTop (𝓝 (ν.map F)) := by
  intro P ν F
  refine tendsto_pathTimeL1_of_orderedFDD hT.le κ g C hC P ν ?_
  intro m t ht y
  exact tendsto_twoTypeStationaryGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu husum
    hφ hr hwlim hρlim hc hεpos η hη hT t ht y

end

end Rhone.Coalescent
