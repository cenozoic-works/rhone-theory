/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryGenealogyLimit
public import Rhone.Coalescent.TwoTypeAncestry.ThreeLineageHorizon
public import Rhone.MarkovChain.PathConvergence.GridPathCollapsingJumps

/-! # Two consecutive mergers in the stationary physical three-lineage genealogy -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain
  TwoTypeAugmented TwoTypeLineageState External.RandomTrees.Skorokhod
open scoped Topology ENNReal

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := Fin 3) w ρ ε hw hρ hε u hu₀ hu
local notation "μ" =>
  twoTypeStationaryPhysicalPartitionLaw (α := Fin 3) w ρ ε hw hρ hε u hu₀ husum hu
local notation "Part3" => Finpartition (univ : Finset (Fin 3))
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

theorem threeLineageStationary_positive_horizon
    {φ r η T : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hη₀ : 0 ≤ η) (hT : 0 < T)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η)) :
    ∃ p > 0, ∀ᶠ N in atTop, p ≤ (μ N).real (threeLineageChangesBy ⌊T / c N⌋₊) := by
  classical
  have hεbounds : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1 :=
    hεpos.mono fun N hN => ⟨hN, (hε N).2⟩
  obtain ⟨p, hp, hquiet⟩ := threeLineageChangesBy_positive_horizon w ρ ε hw hρ hε u hu₀ hu
    husum hφ hr hη₀ hT hwlim hρlim hc hεbounds hη
  have huLim := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε u hu₀ hu
    hr.le husum hρlim hc
  have hx := eventually_physicalParameters_admissible w ρ ε (Fintype.card (Fin 3))
    hφ hwlim hρlim hc hεpos
  refine ⟨p / 2, by positivity, ?_⟩
  filter_upwards [hquiet, huLim.eventually_lt_const (half_pos hp), hx] with N hquiet hclose hN
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  let P := (A N).toProcess
  let hCard := hN.2.1
  let init := (stationaryPhysicalInitialLaw hCard (u N) (hu₀ N) (husum N)).map
    (fun x => projectPhysicalLineages x.1 x.2)
  let G := fun (ω : ℕ → TwoTypeLineageState N (Fin 3)) i => (ω i).partition
  let F := fun (ω : ℕ → PhysicalState N (Fin 3)) i =>
    projectPhysicalLineages (ω i).1 (ω i).2
  let E : Set (ℕ → Part3) := threeLineageChangesBy ⌊T / c N⌋₊
  have hG : Measurable G := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := partition)).comp (measurable_pi_apply i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := fun x : PhysicalState N (Fin 3) =>
      projectPhysicalLineages x.1 x.2)).comp (measurable_pi_apply i)
  have hmE : MeasurableSet E := measurableSet_threeLineageChangesBy _
  have hpos := twoTypeStationaryCountWeight_pos (w N) (hw N) ρN εN (u N)
    (hu₀ N) (husum N) (hu N) hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2
  have hpath := stationaryPhysical_pathLaw_map_lineages hN.1 hCard (w N) (hw N) ρN εN
    (u N) hpos (husum N) (hu N)
  dsimp at hpath
  have heq : (μ N).real E = (P.law init).real (G ⁻¹' E) := by
    unfold P init
    rw [twoTypeStationaryPhysicalPartitionLaw, dite_eq_left hN, twoTypeAugmentedChain,
      TwoTypeAugmented.chainForAll, dite_eq_left hN.1]
    change (Measure.map (G ∘ F) _).real E = _
    rw [← Measure.map_map hG hF, hpath, map_measureReal_apply hG hmE]
  have hinit : init.real {initialThree} = u N 0 := by
    unfold init
    rw [measureReal_def, stationaryPhysicalInitialLaw_project_quiet,
      ENNReal.toReal_ofReal (hu₀ N 0)]
  have h := P.abs_law_real_sub_pathLaw_real_le init initialThree (hG hmE)
  rw [← heq, hinit, abs_le] at h
  change p ≤ (P.pathLaw initialThree).real (G ⁻¹' E) at hquiet
  change 1 - u N 0 < p / 2 at hclose
  change p / 2 ≤ (μ N).real E
  linarith [h.1]

instance stationaryPhysicalThreePartitionLaw_probability (N : ℕ) : IsProbabilityMeasure (μ N) := by
  classical
  unfold twoTypeStationaryPhysicalPartitionLaw
  split_ifs with h
  · let ρN : unitInterval := ⟨ρ N, hρ N⟩
    let εN : unitInterval := ⟨ε N, hε N⟩
    let P : DiscreteProcess (PhysicalState N (Fin 3)) :=
      (physicalBackwardChain h.1 (w N) (hw N) ρN εN
      ((twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
        (twoTypeStationaryRosterWeight N (u N))
        (twoTypeStationaryRosterWeight_nonneg N (u N) (hu₀ N))
        (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN
          (u N) (hu N)))).toProcess
    let init : Measure (PhysicalState N (Fin 3)) :=
      stationaryPhysicalInitialLaw h.2.1 (u N) (hu₀ N) (husum N)
    let f (ω : ℕ → PhysicalState N (Fin 3)) (i : ℕ) :=
      (projectPhysicalLineages (ω i).1 (ω i).2).partition
    have hf : Measurable f := Measurable.of_eval fun i =>
      (Measurable.of_discrete (f := fun x : PhysicalState N (Fin 3) =>
        (projectPhysicalLineages x.1 x.2).partition)).comp (measurable_pi_apply i)
    change IsProbabilityMeasure ((P.law init).map f)
    constructor
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, DiscreteProcess.law,
      Measure.bind_apply MeasurableSet.univ P.traj.aemeasurable]
    simp
  · infer_instance

noncomputable def stationaryPhysicalThreePartitionProbability (N : ℕ) :
    ProbabilityMeasure (ℕ → Part3) :=
  ⟨μ N, inferInstance⟩

theorem not_tendsto_twoTypeStationaryPhysicalThree_integerGridPath
    [MetricSpace Part3] [SecondCountableTopology Part3] [BorelSpace Part3]
    {φ r η T : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hη₀ : 0 ≤ η) (hT : 0 < T)
    [MeasurableSpace (D T Part3)] [BorelSpace (D T Part3)]
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η))
    (ν : ProbabilityMeasure (D T Part3)) :
    ¬ Tendsto (fun N => (stationaryPhysicalThreePartitionProbability w ρ ε hw hρ hε u hu₀ husum hu
      N).map (integerGridPath (c N) hT)) atTop (𝓝 ν) := by
  have hcpos : ∀ᶠ N : ℕ in atTop, 0 < c N := by
    filter_upwards [eventually_ge_atTop 1, hεpos] with N hN he
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  obtain ⟨p, hp, hpL⟩ := threeLineageStationary_positive_horizon w ρ ε hw hρ hε u hu₀ husum hu
    hφ hr hη₀ hT hwlim hρlim hc hεpos hη
  apply not_tendsto_integerGridPath_of_frequently_adjacentChanges hT c hcpos hc _
    (ENNReal.ofReal_pos.mpr hp) _ ν
  refine (hpL.mono fun N hn => ?_).frequently
  change ENNReal.ofReal p ≤ (μ N) (threeLineageChangesBy ⌊T / c N⌋₊)
  refine (ENNReal.ofReal_le_ofReal hn).trans ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Rhone.Coalescent
