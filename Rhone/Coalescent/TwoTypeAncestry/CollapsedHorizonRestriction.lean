/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryCollapsedGrid
public import Rhone.MarkovChain.PathConvergence.IntegerGridHorizonRestriction

/-! # Horizon restriction for stationary excursion-collapsed paths -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
  External.RandomTrees.Skorokhod
open Rhone.MarkovChain.TwoTypeAugmented

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "c" => fun N : ℕ => (N : ℝ) * ε N

variable {T U : ℝ}
  [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]
  [MeasurableSpace (D U (Finpartition (univ : Finset α)))]
  [BorelSpace (D U (Finpartition (univ : Finset α)))]

theorem twoTypeStationaryCollapsedGridProbability_map_horizonRestrict
    (hT : 0 < T) (hTU : T ≤ U) (N : ℕ) :
    (twoTypeStationaryCollapsedGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu
      (hT.trans_le hTU) N).map (skorokhodHorizonRestrict hTU) =
    twoTypeStationaryCollapsedGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT N := by
  let v := FinChain.collapseQuietExcursions
    (count : TwoTypeLineageState N α → Fin (N + 1)) 0 partition
  have hv : Measurable v :=
    FinChain.measurable_collapseQuietExcursions _ _ _ MeasurableSet.of_discrete
      Measurable.of_discrete
  by_cases h : 0 < N ∧ Fintype.card α ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1
  · rw [twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_left h,
      twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_left h]
    let f (ω : ℕ → PhysicalState N α) i := projectPhysicalLineages (ω i).1 (ω i).2
    have hf : Measurable f := Measurable.of_eval fun i =>
      (Measurable.of_discrete (f := fun x : PhysicalState N α =>
        projectPhysicalLineages x.1 x.2)).comp (measurable_pi_apply i)
    apply Subtype.ext
    exact map_integerGridPath_horizonRestrict hT hTU (c N) _ (v ∘ f) (hv.comp hf)
  · rw [twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_right h,
      twoTypeStationaryCollapsedGridProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_right h]
    apply Subtype.ext
    exact map_integerGridPath_horizonRestrict hT hTU (c N) _ v hv

end Rhone.Coalescent
