/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryGenealogyLimit

/-! # Uniform event transfer to the stationary physical partition law -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain TwoTypeLineageState TwoTypeAugmented
open scoped Topology ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (husum : ∀ N, ∑ i, u N i = 1)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "μ" =>
  twoTypeStationaryPhysicalPartitionLaw (α := α) w ρ ε hw hρ hε u hu₀ husum hu

theorem eventually_twoTypeStationaryPath_event_difference_le
    {φ r : ℝ} (hφ : 0 < φ)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) :
    ∀ᶠ N in atTop, ∀ E : Set (ℕ → Parts), MeasurableSet E →
      |(μ N).real E - ((A N).pathLaw (quiet ⊥)).real
        ((fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition) ⁻¹' E)| ≤ 1 - u N 0 := by
  filter_upwards [eventually_physicalParameters_admissible w ρ ε (Fintype.card α)
    hφ hwlim hρlim hc hεpos] with N hN
  intro E hmE
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  let P := (A N).toProcess
  let init := (stationaryPhysicalInitialLaw hN.2.1 (u N) (hu₀ N) (husum N)).map
    (fun x => projectPhysicalLineages x.1 x.2)
  let G := fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition
  let F := fun (ω : ℕ → PhysicalState N α) i => projectPhysicalLineages (ω i).1 (ω i).2
  have hG : Measurable G := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := partition)).comp (measurable_pi_apply i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := fun x : PhysicalState N α =>
      projectPhysicalLineages x.1 x.2)).comp (measurable_pi_apply i)
  have hpos := twoTypeStationaryCountWeight_pos (w N) (hw N) ρN εN (u N)
    (hu₀ N) (husum N) (hu N) hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2
  have hpath := stationaryPhysical_pathLaw_map_lineages hN.1 hN.2.1 (w N) (hw N) ρN εN
    (u N) hpos (husum N) (hu N)
  dsimp at hpath
  have heq : (μ N).real E = (P.law init).real (G ⁻¹' E) := by
    unfold P init
    rw [twoTypeStationaryPhysicalPartitionLaw, dite_eq_left hN, twoTypeAugmentedChain,
      TwoTypeAugmented.chainForAll, dite_eq_left hN.1]
    change (Measure.map (G ∘ F) _).real E = _
    rw [← Measure.map_map hG hF, hpath, map_measureReal_apply hG hmE]
  have hinit : init.real {quiet (⊥ : Parts)} = u N 0 := by
    unfold init
    rw [measureReal_def, stationaryPhysicalInitialLaw_project_quiet,
      ENNReal.toReal_ofReal (hu₀ N 0)]
  have h := P.abs_law_real_sub_pathLaw_real_le init (quiet ⊥) (hG hmE)
  rw [← heq, hinit] at h
  exact h

theorem tendsto_twoTypeStationaryPath_event_difference_zero
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (E : ℕ → Set (ℕ → Parts)) (hE : ∀ N, MeasurableSet (E N)) :
    Tendsto (fun N => |(μ N).real (E N) - ((A N).pathLaw (quiet ⊥)).real
      ((fun (ω : ℕ → TwoTypeLineageState N α) i => (ω i).partition) ⁻¹' E N)|)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε u hu₀ hu hr husum hρlim hc)
  refine (eventually_twoTypeStationaryPath_event_difference_le w ρ ε hw hρ hε u hu₀ husum hu
    hφ hwlim hρlim hc hεpos).mono fun N h => h (E N) (hE N)

end Rhone.Coalescent
