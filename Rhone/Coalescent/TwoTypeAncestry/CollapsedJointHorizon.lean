/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.CollapsedSkorokhod
public import Rhone.MarkovChain.PathConvergence.GridHorizonJointLimit

/-! # Joint compact-horizon limits of one physical collapsed genealogy -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.DiscreteProcess TwoTypeAugmented
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]

omit [SecondCountableTopology Parts] [BorelSpace Parts] in
theorem twoTypeStationaryCollapsedPartitionProbability_map_grid {T : ℝ}
    [MeasurableSpace (D T Parts)] [BorelSpace (D T Parts)] (hT : 0 < T) (N : ℕ) :
    ProbabilityMeasure.map (twoTypeStationaryCollapsedPartitionProbability w ρ ε
      hw hρ hε u hu₀ husum hu N) (integerGridPath (c N) hT) =
      twoTypeStationaryCollapsedGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT N := by
  let v : (ℕ → TwoTypeLineageState N α) → ℕ → Parts :=
    FinChain.collapseQuietExcursions count 0 partition
  have hv : Measurable v :=
    FinChain.measurable_collapseQuietExcursions _ _ _ MeasurableSet.of_discrete
      Measurable.of_discrete
  have hg := measurable_integerGridPath (S := Parts) (c N) hT
  unfold twoTypeStationaryCollapsedPartitionProbability twoTypeStationaryCollapsedGridProbability
    twoTypeStationaryCollapsedPathProbability
  split_ifs with h
  · let f (ω : ℕ → PhysicalState N α) i := projectPhysicalLineages (ω i).1 (ω i).2
    have hf : Measurable f := Measurable.of_eval fun i =>
      (Measurable.of_discrete (f := fun x : PhysicalState N α =>
        projectPhysicalLineages x.1 x.2)).comp (measurable_pi_apply i)
    apply Subtype.ext
    exact Measure.map_map hg (hv.comp hf)
  · apply Subtype.ext
    exact Measure.map_map hg hv

theorem tendstoInDistribution_twoTypeStationaryCollapsedHorizonFamily
    {H : Type*} [Countable H] (T : H → ℝ) (hT : ∀ j, 0 < T j)
    [MeasurableSpace (∀ j, D (T j) Parts)] [BorelSpace (∀ j, D (T j) Parts)]
    {U : ℝ} (hU : 0 < U) (hTU : ∀ j, T j < U)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
    TendstoInDistribution (fun N w j => integerGridPath (c N) (hT j) w) atTop
      (fun p j => R.uncappedJumpHoldPath (hT j) id p)
      (fun N => (twoTypeStationaryCollapsedPartitionProbability w ρ ε hw hρ hε
        u hu₀ husum hu N).toMeasure) (R.jumpHoldLaw ⊥) := by
  let : MeasurableSpace (D U Parts) := borel _
  let : BorelSpace (D U Parts) := ⟨rfl⟩
  let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
  let μ (N : ℕ) := (twoTypeStationaryCollapsedPartitionProbability (α := α)
    w ρ ε hw hρ hε u hu₀ husum hu N).toMeasure
  have hlim := tendsto_twoTypeStationaryCollapsedGridProbability (α := α)
    w ρ ε hw hρ hε u hu₀ hu hU husum hφ hr hwlim hρlim hc hεpos η hη
  have hConv : TendstoInDistribution (fun N => integerGridPath (c N) hU) atTop
      (R.uncappedJumpHoldPath hU id) μ (R.jumpHoldLaw ⊥) := by
    refine ⟨fun N => (measurable_integerGridPath _ _).aemeasurable,
      (R.measurable_uncappedJumpHoldPath hU id).aemeasurable, ?_⟩
    exact hlim.congr fun N =>
      (twoTypeStationaryCollapsedPartitionProbability_map_grid
        w ρ ε hw hρ hε u hu₀ husum hu hU N).symm
  exact tendstoInDistribution_integerGridPath_family_of_larger_horizon hU
    T hT hTU R ⊥ c (fun _ => id) (fun _ => measurable_id) hConv

end Rhone.Coalescent
