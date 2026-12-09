/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ZeroHereditySkorokhod
public import Rhone.Coalescent.TwoTypeAncestry.ThreeLineageStationary

/-! # The J1 convergence criterion for the stationary three-lineage genealogy -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

local notation "Part3" => Finpartition (univ : Finset (Fin 3))

theorem exists_twoTypeStationaryThreeGrid_weak_limit_iff_zero_heredity
    [MetricSpace Part3] [SecondCountableTopology Part3] [BorelSpace Part3]
    {T : ℝ} [MeasurableSpace (D T Part3)] [BorelSpace (D T Part3)] (hT : 0 < T)
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i) (husum : ∀ N, ∑ i, u N i = 1)
    (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ))) :
    (∃ ν : ProbabilityMeasure (D T Part3),
      Tendsto (twoTypeStationaryGridProbability (α := Fin 3) w ρ ε hw hρ hε u hu₀ husum hu hT)
        atTop (𝓝 ν)) ↔ r = 0 := by
  constructor
  · rintro ⟨ν, hν⟩
    by_contra hr0
    have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    exact not_tendsto_twoTypeStationaryPhysicalThree_integerGridPath w ρ ε hw hρ hε u hu₀ husum hu
      hφ hp η.property hT hwlim hρlim hc hεpos hη ν hν
  · intro hr0
    subst r
    exact ⟨_, tendsto_twoTypeStationaryGridProbability_zeroHeredity (α := Fin 3)
      w ρ ε hw hρ hε u hu₀ hu hT hφ husum hwlim hρlim hc hεpos η hη⟩

end Rhone.Coalescent
