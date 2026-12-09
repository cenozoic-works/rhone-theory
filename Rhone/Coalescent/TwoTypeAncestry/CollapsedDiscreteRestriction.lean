/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.CollapsedSampleRestriction
public import Rhone.Coalescent.TwoTypeAncestry.CollapsedJointHorizon

/-! # Sample restriction on the entire collapsed generation word -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.TwoTypeAugmented

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
local notation "Parts" A => Finpartition (univ : Finset A)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "P" A =>
  twoTypeStationaryCollapsedPartitionProbability (α := A) w ρ ε hw hρ hε u hu₀ husum hu

theorem twoTypeStationaryCollapsedPartitionProbability_map_restrict
    (e : α ↪ β) (N : ℕ)
    (hβ : 0 < N ∧ Fintype.card β ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1) :
    ((P β) N).map (fun p j => restrictAlong e (p j)) = (P α) N := by
  have hαcard := (Fintype.card_le_of_injective e e.injective).trans hβ.2.1
  have hα : 0 < N ∧ Fintype.card α ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1 :=
    ⟨hβ.1, hαcard, hβ.2.2⟩
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  let R := (twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
    (twoTypeStationaryRosterWeight N (u N))
    (twoTypeStationaryRosterWeight_nonneg N (u N) (hu₀ N))
    (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN (u N) (hu N))
  let C := physicalBackwardChain (α := β) hβ.1 (w N) (hw N) ρN εN R
  let D := physicalBackwardChain (α := α) hβ.1 (w N) (hw N) ρN εN R
  let mβ := stationaryPhysicalInitialLaw hβ.2.1 (u N) (hu₀ N) (husum N)
  let mα := stationaryPhysicalInitialLaw hαcard (u N) (hu₀ N) (husum N)
  let F (ω : ℕ → PhysicalState N β) (j : ℕ) := restrictPhysicalState e (ω j)
  let G (p : ℕ → Parts β) j := restrictAlong e (p j)
  have hF : Measurable F := Measurable.of_eval fun j =>
    (Measurable.of_discrete (f := restrictPhysicalState e)).comp (measurable_pi_apply j)
  have hG : Measurable G := Measurable.of_eval fun j =>
    (Measurable.of_discrete (f := restrictAlong e)).comp (measurable_pi_apply j)
  have he : G ∘ collapsePhysicalQuiet = collapsePhysicalQuiet ∘ F := by
    funext ω j
    exact (collapseQuietExcursions_restrictPhysicalState e ω j).symm
  rw [twoTypeStationaryCollapsedPartitionProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_left hβ,
    twoTypeStationaryCollapsedPartitionProbability, twoTypeStationaryCollapsedPathProbability,
    dite_eq_left hα]
  apply Subtype.ext
  change (((C.toProcess.law mβ).map collapsePhysicalQuiet).map G) =
    (D.toProcess.law mα).map collapsePhysicalQuiet
  rw [Measure.map_map hG measurable_collapsePhysicalQuiet, he,
    ← Measure.map_map measurable_collapsePhysicalQuiet hF]
  have hL := physicalBackwardChain_lumps_restrict hβ.1 (w N) (hw N) ρN εN e R
  have hm := stationaryPhysicalInitialLaw_map_restrict e hαcard hβ.2.1 (u N) (hu₀ N) (husum N)
  rw [map_law_of_finChain_lumps C D (restrictPhysicalState e) hL mβ, hm]

end Rhone.Coalescent
