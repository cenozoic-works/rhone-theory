/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CountWordReversal

/-! # Support of stationary backward count excursion words -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset Matrix MeasureTheory ProbabilityTheory DiscreteProcess
open scoped Topology ENNReal

theorem twoType_count_reverse_word_mass_ne_zero
    {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {N : ℕ} (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw hρ hε).P = π) (hπpos : π 0 ≠ 0)
    {A : FinChain S} {count : S → Fin (N + 1)}
    (hL : A.Lumps count ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse π hπ₀ hπ))
    (x : S) (hx : count x = 0) (v : ExcursionWord)
    (hword : 0 < (twoTypeCountProcess N w ρ ε hw hρ hε).departureWordLaw.real {v}) :
    (A.pathLaw x).real (shiftedCount (fun s => (count s).val) ⁻¹' v.reverse.event) ≠ 0 := by
  let D := finiteCountProcess ((twoTypeCountChain N w ρ ε hw hρ hε).stationaryReverse π hπ₀ hπ)
  let F : (ℕ → S) → (ℕ → ℕ) := fun ω i => (count (ω i)).val
  let B := shiftOne ⁻¹' v.reverse.event
  have hmF : Measurable F := measurable_pi_iff.2 fun i =>
    (Measurable.of_discrete (f := fun s : S => (count s).val)).comp (measurable_pi_apply i)
  have hB : MeasurableSet B := v.reverse.measurableSet_event.preimage
    (show Measurable shiftOne from measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1))
  have hpath : (A.pathLaw x).map F = D.pathLaw 0 := by
    rw [hL.map_pathLaw_finiteCountProcess x, hx]
    rfl
  have hword' : 0 < D.departureWordLaw.real {v.reverse} := by
    rw [← twoTypeCount_reverse_departureWordLaw N w ρ ε hw hρ hε π hπ₀ hπ hπpos,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)] at hword
    have he : ExcursionWord.reverse ⁻¹' ({v} : Set ExcursionWord) = {v.reverse} := by
      ext u
      change u.reverse = v ↔ u = v.reverse
      exact ⟨fun h => (ExcursionWord.reverse_involutive u).symm.trans
        (congrArg ExcursionWord.reverse h), fun h => h ▸ ExcursionWord.reverse_involutive v⟩
    rw [he] at hword
    exact hword
  intro hz
  have hzR : (D.pathLaw 0).real B = 0 := by
    rw [← hpath, map_measureReal_apply hmF hB]
    exact hz
  have hzM : D.pathLaw 0 B = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzR
    exact hzR.resolve_right (measure_ne_top _ _)
  have hsub : B ⊆ departure := fun ω hω hz =>
    v.reverse.trajectory_zero_pos ((hω 0 (Nat.zero_le _)).symm.trans hz)
  have hAtom : D.departureWordLaw {v.reverse} = 0 := by
    rw [departureWordLaw, ExcursionWord.law_apply_singleton, Measure.map_apply
      (show Measurable shiftOne from measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1))
      v.reverse.measurableSet_event, cond_apply' hB, Set.inter_eq_right.2 hsub, hzM, mul_zero]
  exact hword'.ne' (by rw [measureReal_def, hAtom, ENNReal.toReal_zero])

theorem ExcursionWord.eventually_journey_le (v : ExcursionWord) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ v.length + 1, v.journey k ≤ N := by
  let B := ∑ i ∈ range (v.length + 2), v.journey i
  filter_upwards [eventually_ge_atTop B] with N hN k hk
  exact (single_le_sum (f := v.journey) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : k < v.length + 2))).trans hN

end Rhone.MarkovChain
