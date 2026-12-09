/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.CollapsedGridFDD
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridTransfer

/-! # The excursion-collapsed law for a physical stationary sample -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.DiscreteProcess TwoTypeAugmented
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

noncomputable def twoTypeStationaryCollapsedPathProbability
    {E : Type*} [MeasurableSpace E] (F : (ℕ → Parts) → E) (N : ℕ) : ProbabilityMeasure E :=
  if h : 0 < N ∧ Fintype.card α ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1 then
    let ρN : unitInterval := ⟨ρ N, hρ N⟩
    let εN : unitInterval := ⟨ε N, hε N⟩
    let R := (twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
      (twoTypeStationaryRosterWeight N (u N))
      (twoTypeStationaryRosterWeight_nonneg N (u N) (hu₀ N))
      (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN (u N) (hu N))
    let P := (physicalBackwardChain h.1 (w N) (hw N) ρN εN R).toProcess
    let init := stationaryPhysicalInitialLaw h.2.1 (u N) (hu₀ N) (husum N)
    let f (ω : ℕ → PhysicalState N α) i := projectPhysicalLineages (ω i).1 (ω i).2
    let μ : ProbabilityMeasure (ℕ → PhysicalState N α) := ⟨P.law init, by
      constructor
      rw [DiscreteProcess.law, Measure.bind_apply MeasurableSet.univ P.traj.aemeasurable]
      simp⟩
    ProbabilityMeasure.map μ (F ∘ FinChain.collapseQuietExcursions count 0 partition ∘ f)
  else
    ProbabilityMeasure.map
      (⟨(A N).pathLaw (quiet ⊥), inferInstance⟩ :
        ProbabilityMeasure (ℕ → TwoTypeLineageState N α))
      (F ∘ FinChain.collapseQuietExcursions count 0 partition)

noncomputable def twoTypeStationaryCollapsedPartitionProbability (N : ℕ) :
    ProbabilityMeasure (ℕ → Parts) :=
  twoTypeStationaryCollapsedPathProbability w ρ ε hw hρ hε u hu₀ husum hu id N

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

noncomputable def twoTypeStationaryCollapsedGridProbability (hT : 0 < T) (N : ℕ) :
    ProbabilityMeasure (D T Parts) :=
  twoTypeStationaryCollapsedPathProbability w ρ ε hw hρ hε u hu₀ husum hu
    (integerGridPath (c N) hT) N

theorem tendsto_twoTypeStationaryCollapsedGridProbability_of_quiet
    (hT : 0 < T) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (ν : ProbabilityMeasure (D T Parts))
    (hquiet : Tendsto (twoTypeQuietCollapsedGridProbability w ρ ε hw hρ hε u hu₀ hu hT)
      atTop (𝓝 ν)) :
    Tendsto (twoTypeStationaryCollapsedGridProbability w ρ ε hw hρ hε u hu₀ husum hu hT)
      atTop (𝓝 ν) := by
  apply tendsto_probabilityMeasure_of_event_difference hquiet
  intro E hE
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε u hu₀ hu hr husum hρlim hc)
  filter_upwards [eventually_physicalParameters_admissible w ρ ε (Fintype.card α)
    hφ hwlim hρlim hc hεpos] with N hN
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  let init := (stationaryPhysicalInitialLaw hN.2.1 (u N) (hu₀ N) (husum N)).map
    (fun x => projectPhysicalLineages x.1 x.2)
  let P := (A N).toProcess
  let f (ω : ℕ → PhysicalState N α) i := projectPhysicalLineages (ω i).1 (ω i).2
  let g : (ℕ → TwoTypeLineageState N α) → D T Parts :=
    integerGridPath (c N) hT ∘ FinChain.collapseQuietExcursions count 0 partition
  have hf : Measurable f := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := fun x : PhysicalState N α =>
      projectPhysicalLineages x.1 x.2)).comp (measurable_pi_apply i)
  have hg : Measurable g := (measurable_integerGridPath _ _).comp
    (FinChain.measurable_collapseQuietExcursions _ _ _ MeasurableSet.of_discrete
      Measurable.of_discrete)
  have hpos := twoTypeStationaryCountWeight_pos (w N) (hw N) ρN εN (u N)
    (hu₀ N) (husum N) (hu N) hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2
  have hpath := stationaryPhysical_pathLaw_map_lineages hN.1 hN.2.1 (w N) (hw N) ρN εN
    (u N) hpos (husum N) (hu N)
  let reverse := (twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
    (twoTypeStationaryRosterWeight N (u N))
    (twoTypeStationaryRosterWeight_nonneg N (u N) (hu₀ N))
    (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN (u N) (hu N))
  let μ := (physicalBackwardChain hN.1 (w N) (hw N) ρN εN reverse).toProcess.law
    (stationaryPhysicalInitialLaw (α := α) hN.2.1 (u N) (hu₀ N) (husum N))
  have hmap : μ.map f = P.law init := by
    unfold P twoTypeAugmentedChain TwoTypeAugmented.chainForAll
    rw [dite_eq_left hN.1]
    exact hpath
  have hp : (twoTypeStationaryCollapsedGridProbability w ρ ε hw hρ hε u hu₀ husum hu
      hT N).toMeasure.real E = (P.law init).real (g ⁻¹' E) := by
    rw [twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
      dite_eq_left hN]
    change (μ.map (g ∘ f)).real E = _
    rw [← Measure.map_map hg hf, hmap, map_measureReal_apply hg hE.measurableSet]
  have hq : (twoTypeQuietCollapsedGridProbability w ρ ε hw hρ hε u hu₀ hu hT N).toMeasure.real E =
      (P.pathLaw (quiet ⊥)).real (g ⁻¹' E) :=
    map_measureReal_apply hg hE.measurableSet
  have hinit : init.real {quiet (⊥ : Parts)} = u N 0 := by
    unfold init
    rw [measureReal_def, stationaryPhysicalInitialLaw_project_quiet,
      ENNReal.toReal_ofReal (hu₀ N 0)]
  rw [hp, hq, ← hinit]
  exact P.abs_law_real_sub_pathLaw_real_le init (quiet ⊥) (hg hE.measurableSet)

end Rhone.Coalescent
