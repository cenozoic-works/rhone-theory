/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.TypedGridFDD
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridTransfer
public import Rhone.Coalescent.TwoTypeAncestry.ZeroHeredityTightness
public import Rhone.MarkovChain.PathConvergence.SkorokhodTightFDD

/-! # Stationary J1 convergence at zero limiting heredity -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "c" => fun N : ℕ => (N : ℝ) * ε N
local notation "μ" => twoTypeQuietGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu

theorem tendsto_twoTypeQuietGridProbability_zeroHeredity
    (hT : 0 < T) {φ : ℝ} (hφ : 0 < φ) (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    Tendsto (μ hT) atTop
      (𝓝 ((lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ 0 hφ le_rfl)))
        |>.pathProbabilityMeasure ⊥ hT)) := by
  let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ 0 hφ le_rfl))
  let ν : ProbabilityMeasure (D T Parts) := R.pathProbabilityMeasure ⊥ hT
  refine tendsto_skorokhod_probabilityMeasure_of_tight_fdd hT.le (μ hT) ν ?_ ?_ ?_ ?_ ?_
  · exact isTight_twoTypeQuietGridProbability_zeroHeredity w ρ ε hw hρ hε u hu₀ hu
      hT hφ husum hwlim hρlim hc hεpos hη
  · intro ζ hζ
    obtain ⟨K, hK, hsub, hmass⟩ := twoTypeQuietGridProbability_compact_mesh
      (α := α) w ρ ε hw hρ hε u hu₀ hu hT hφ husum hwlim hρlim hc hεpos hη ζ hζ
    exact ⟨K, hK, hsub, Eventually.of_forall hmass⟩
  · exact R.pathProbabilityMeasure_ae_finiteMesh ⊥ hT
  · exact eventually_twoTypeQuietGridProbability_oscillation_small
      (α := α) w ρ ε hw hρ hε u hu₀ hu hT hφ husum hwlim hρlim hc hεpos hη
  · intro I z
    refine tendsto_skorokhodEvalMarginals_of_monotoneFDD hT.le
      (fun N => (μ hT N).toMeasure) ν.toMeasure ?_ I z
    intro m t ht y
    exact tendsto_twoTypeQuietGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu husum
      hφ (le_refl 0) hwlim hρlim hc hεpos η hη hT t ht y

theorem tendsto_twoTypeStationaryGridProbability_zeroHeredity
    (hT : 0 < T) {φ : ℝ} (hφ : 0 < φ) (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    Tendsto (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT)
      atTop (𝓝 ((lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ 0 hφ le_rfl)))
        |>.pathProbabilityMeasure ⊥ hT)) :=
  tendsto_twoTypeStationaryGridProbability_of_quiet w ρ ε hw hρ hε u hu₀ husum hu
    hT hφ (le_refl 0) hwlim hρlim hc hεpos _
    (tendsto_twoTypeQuietGridProbability_zeroHeredity w ρ ε hw hρ hε u hu₀ hu
      hT hφ husum hwlim hρlim hc hεpos η hη)

end Rhone.Coalescent
