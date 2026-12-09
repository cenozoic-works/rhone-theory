/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationarySampleRestriction
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridTransfer
public import Rhone.Coalescent.TwoTypeAncestry.ThreeLineageStationary
public import Rhone.MarkovChain.PathConvergence.SkorokhodStateMap

/-! # Restriction and the stationary (J_1) obstruction for larger samples -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain
  TwoTypeAugmented TwoTypeLineageState External.RandomTrees.Skorokhod
open scoped Topology

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
local notation "Parts" A => Finpartition (univ : Finset A)
local notation "Part3" => Finpartition (univ : Finset (Fin 3))

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "μ" A =>
  twoTypeStationaryPhysicalPartitionLaw (α := A) w ρ ε hw hρ hε u hu₀ husum hu
local notation "Π" A => twoTypeStationaryGridProbability (α := A) w ρ ε hw hρ hε u hu₀ husum hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

variable {T : ℝ}
  [MetricSpace (Parts α)] [SecondCountableTopology (Parts α)] [BorelSpace (Parts α)]
  [MeasurableSpace (D T (Parts α))] [BorelSpace (D T (Parts α))]
  [MetricSpace (Parts β)] [SecondCountableTopology (Parts β)] [BorelSpace (Parts β)]
  [MeasurableSpace (D T (Parts β))] [BorelSpace (D T (Parts β))]

theorem twoTypeStationaryGridProbability_map_restrict (e : α ↪ β) (hT : 0 < T) (N : ℕ)
    (hβ : 0 < N ∧ Fintype.card β ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1) :
    ((Π β) hT N).map (skorokhodStateMap (T := T)
      (continuous_of_discreteTopology : Continuous (restrictAlong e))) = (Π α) hT N := by
  let g : (Parts β) → Parts α := restrictAlong e
  let G (ω : ℕ → Parts β) (t : ℕ) := g (ω t)
  let H := skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)
  have hH : Continuous H := continuous_skorokhodStateMap_finite hT.le g
  have hG : Measurable G := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := g)).comp (measurable_pi_apply t)
  have hc : 0 < c N := mul_pos (by exact_mod_cast hβ.1) hβ.2.2.2.1
  have hcomm : H ∘ integerGridPath (c N) hT = integerGridPath (c N) hT ∘ G := by
    funext ω
    apply External.RandomTrees.Skorokhod.ext
    intro t
    simp only [H, Function.comp_apply, skorokhodStateMap_apply, integerGridPath_apply hc hT, G]
  apply Subtype.ext
  change (((μ β) N).map (integerGridPath (c N) hT)).map H =
    ((μ α) N).map (integerGridPath (c N) hT)
  rw [Measure.map_map hH.measurable (measurable_integerGridPath (c N) hT), hcomm,
    ← Measure.map_map (measurable_integerGridPath (c N) hT) hG]
  rw [show ((μ β) N).map G = (μ α) N from
    twoTypeStationaryPhysicalPartitionLaw_map_restrict w ρ ε hw hρ hε u hu₀ husum hu e N hβ]

theorem not_tendsto_twoTypeStationaryGridProbability_of_card_ge_three
    [MetricSpace Part3] [SecondCountableTopology Part3]
    [BorelSpace Part3]
    [MeasurableSpace (D T Part3)] [BorelSpace (D T Part3)]
    {φ r η : ℝ} (hφ : 0 < φ) (hr : 0 < r) (hη₀ : 0 ≤ η) (hT : 0 < T)
    (hcard : 3 ≤ Fintype.card β)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η))
    (ν : ProbabilityMeasure (D T (Parts β))) :
    ¬ Tendsto ((Π β) hT) atTop (𝓝 ν) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card β by simpa using hcard)
  let g : (Parts β) → Part3 := restrictAlong e
  let H := skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)
  have hH : Continuous H := continuous_skorokhodStateMap_finite hT.le g
  intro hlim
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hH
  have hadm := eventually_physicalParameters_admissible w ρ ε (Fintype.card β)
    hφ hwlim hρlim hc hεpos
  have h3 : Tendsto ((Π (Fin 3)) hT) atTop (𝓝 (ν.map H)) := h.congr'
    (hadm.mono fun N hN =>
      twoTypeStationaryGridProbability_map_restrict w ρ ε hw hρ hε u hu₀ husum hu e hT N hN)
  exact not_tendsto_twoTypeStationaryPhysicalThree_integerGridPath w ρ ε hw hρ hε u hu₀ husum hu
    hφ hr hη₀ hT hwlim hρlim hc hεpos hη (ν.map H) h3

end Rhone.Coalescent
