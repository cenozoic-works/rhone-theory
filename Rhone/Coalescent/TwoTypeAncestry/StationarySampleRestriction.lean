/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.UniformSampleRestriction
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGenealogyLimit

/-! # Exact restriction of the stationary two-type genealogy -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Filter Finset Matrix Rhone.MarkovChain TwoTypeAugmented TwoTypeLineageState
open scoped Topology

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "μ" A => twoTypeStationaryPhysicalPartitionLaw (α := A) w ρ ε hw hρ hε u hu₀ husum hu

theorem twoTypeStationaryPhysicalPartitionLaw_map_restrict (e : α ↪ β) (N : ℕ)
    (hβ : 0 < N ∧ Fintype.card β ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1) :
    ((μ β) N).map (fun ω t => restrictAlong e (ω t)) = (μ α) N := by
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
  let F (ω : ℕ → PhysicalState N β) (t : ℕ) := restrictPhysicalState e (ω t)
  let Pβ (ω : ℕ → PhysicalState N β) (t : ℕ) := (projectPhysicalLineages (ω t).1 (ω t).2).partition
  let Pα (ω : ℕ → PhysicalState N α) (t : ℕ) := (projectPhysicalLineages (ω t).1 (ω t).2).partition
  let G (ω : ℕ → Finpartition (univ : Finset β)) (t : ℕ) := restrictAlong e (ω t)
  have hF : Measurable F := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := restrictPhysicalState e)).comp (measurable_pi_apply t)
  have hPβ : Measurable Pβ := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := fun x : PhysicalState N β =>
      (projectPhysicalLineages x.1 x.2).partition)).comp (measurable_pi_apply t)
  have hPα : Measurable Pα := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := fun x : PhysicalState N α =>
      (projectPhysicalLineages x.1 x.2).partition)).comp (measurable_pi_apply t)
  have hG : Measurable G := Measurable.of_eval fun t =>
    (Measurable.of_discrete (f := restrictAlong e)).comp (measurable_pi_apply t)
  have he : G ∘ Pβ = Pα ∘ F := by
    funext ω t
    exact (restrictPhysicalState_partition e (ω t)).symm
  rw [twoTypeStationaryPhysicalPartitionLaw, dite_eq_left hβ,
    twoTypeStationaryPhysicalPartitionLaw, dite_eq_left hα]
  change (((C.toProcess.law mβ).map Pβ).map G) = (D.toProcess.law mα).map Pα
  rw [Measure.map_map hG hPβ, he, ← Measure.map_map hPα hF]
  have hL : C.Lumps (restrictPhysicalState e) D :=
    physicalBackwardChain_lumps_restrict hβ.1 (w N) (hw N) ρN εN e R
  have hm : mβ.map (restrictPhysicalState e) = mα :=
    stationaryPhysicalInitialLaw_map_restrict e hαcard hβ.2.1 (u N) (hu₀ N) (husum N)
  rw [map_law_of_finChain_lumps C D (restrictPhysicalState e) hL mβ, hm]

end Rhone.Coalescent
