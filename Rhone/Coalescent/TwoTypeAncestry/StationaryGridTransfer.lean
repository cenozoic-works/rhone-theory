/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryPathEvents
public import Rhone.Coalescent.TwoTypeAncestry.ZeroHeredityOscillation
public import Rhone.Probability.WeakConvergence.WeakProbabilityEventTransfer

/-! # Stationary transfer for compact-horizon weak convergence -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain
  TwoTypeLineageState TwoTypeAugmented External.RandomTrees.Skorokhod
open scoped Topology ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "μ" =>
  twoTypeStationaryPhysicalPartitionLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu

theorem twoTypeStationaryPhysicalPartitionLaw_probability (N : ℕ) : IsProbabilityMeasure (μ N) := by
  classical
  unfold twoTypeStationaryPhysicalPartitionLaw
  split_ifs with h
  · let ρN : unitInterval := ⟨ρ N, hρ N⟩
    let εN : unitInterval := ⟨ε N, hε N⟩
    let P : DiscreteProcess (PhysicalState N α) :=
      (physicalBackwardChain h.1 (w N) (hw N) ρN εN
        ((twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
          (twoTypeStationaryRosterWeight N (u N))
          (twoTypeStationaryRosterWeight_nonneg N (u N) (hu₀ N))
          (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN (u N) (hu N)))).toProcess
    let init : Measure (PhysicalState N α) :=
      stationaryPhysicalInitialLaw h.2.1 (u N) (hu₀ N) (husum N)
    let f (ω : ℕ → PhysicalState N α) (i : ℕ) := (projectPhysicalLineages (ω i).1 (ω i).2).partition
    have hf : Measurable f := Measurable.of_eval fun i =>
      (Measurable.of_discrete (f := fun x : PhysicalState N α =>
        (projectPhysicalLineages x.1 x.2).partition)).comp (measurable_pi_apply i)
    change IsProbabilityMeasure ((P.law init).map f)
    constructor
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, DiscreteProcess.law,
      Measure.bind_apply MeasurableSet.univ P.traj.aemeasurable]
    simp
  · infer_instance

variable {T : ℝ}
  [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

noncomputable def twoTypeStationaryGridProbability (hT : 0 < T) (N : ℕ) :
    ProbabilityMeasure (D T Parts) :=
  ProbabilityMeasure.map
    (⟨μ N, twoTypeStationaryPhysicalPartitionLaw_probability w ρ ε hw hρ hε u hu₀ husum hu N⟩ :
      ProbabilityMeasure (ℕ → Parts)) (integerGridPath ((N : ℝ) * ε N) hT)

theorem tendsto_twoTypeStationaryGridProbability_of_quiet
    (hT : 0 < T) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (ν : ProbabilityMeasure (D T Parts))
    (hquiet : Tendsto (twoTypeQuietGridProbability w ρ ε hw hρ hε u hu₀ hu hT) atTop (𝓝 ν)) :
    Tendsto (twoTypeStationaryGridProbability w ρ ε hw hρ hε u hu₀ husum hu hT)
      atTop (𝓝 ν) := by
  apply tendsto_probabilityMeasure_of_event_difference hquiet
  intro F hF
  let E (N : ℕ) := (integerGridPath (S := Parts) ((N : ℝ) * ε N) hT) ⁻¹' F
  have hm (N : ℕ) : Measurable (integerGridPath (S := Parts) ((N : ℝ) * ε N) hT) :=
    measurable_integerGridPath ((N : ℝ) * ε N) hT
  have h := tendsto_twoTypeStationaryPath_event_difference_zero w ρ ε hw hρ hε u hu₀ husum hu
    hφ hr hwlim hρlim hc hεpos E (fun N => hm N hF.measurableSet)
  apply h.congr
  intro N
  have h₁ := twoTypeQuietGridProbability_apply (α := α)
    w ρ ε hw hρ hε u hu₀ hu hT N F hF.measurableSet
  have h₂ : (twoTypeStationaryGridProbability (α := α)
      w ρ ε hw hρ hε u hu₀ husum hu hT N).toMeasure F = (μ N) (E N) := by
    change ((μ N).map (integerGridPath ((N : ℝ) * ε N) hT)) F = _
    rw [Measure.map_apply (hm N) hF.measurableSet]
  simp only [measureReal_def, h₁, h₂]
  rfl

end Rhone.Coalescent
