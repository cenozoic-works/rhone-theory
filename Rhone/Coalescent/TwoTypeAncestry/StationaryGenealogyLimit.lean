/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.QuietStartConvergence
public import Rhone.Coalescent.TwoTypeAncestry.StationaryPhysicalInitialization
public import Rhone.MarkovChain.SamplingLaws.InitialLawConcentration

/-! # Transfer from the quiet-start typed law to stationary physical samples -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain
open Rhone.MarkovChain.DiscreteProcess Rhone.MarkovChain.TwoTypeLineageState
open Rhone.MarkovChain.TwoTypeAugmented
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Partitions" => Finpartition (univ : Finset α)

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (π₀ : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π₀ N j)
  (hπsum : ∀ N, ∑ j, π₀ N j = 1)
  (hπ : ∀ N, π₀ N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N)
    (hw N) (hρ N) (hε N)).P = π₀ N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε π₀ hπ₀ hπ

def twoTypeStationaryPhysicalPartitionLaw (N : ℕ) : Measure (ℕ → Partitions) :=
  if h : 0 < N ∧ Fintype.card α ≤ N ∧ 0 < w N ∧ 0 < ε N ∧ ε N < 1 ∧ ρ N < 1 then
    let ρN : unitInterval := ⟨ρ N, hρ N⟩
    let εN : unitInterval := ⟨ε N, hε N⟩
    let q := (twoTypeRosterChain N (w N) (hw N) ρN εN).stationaryReverse
      (twoTypeStationaryRosterWeight N (π₀ N))
      (twoTypeStationaryRosterWeight_nonneg N (π₀ N) (hπ₀ N))
      (twoTypeStationaryRosterWeight_stationary N (w N) (hw N) ρN εN (π₀ N) (hπ N))
    let μ := stationaryPhysicalInitialLaw h.2.1 (π₀ N) (hπ₀ N) (hπsum N)
    ((physicalBackwardChain h.1 (w N) (hw N) ρN εN q).toProcess.law μ).map
      (fun ω t => (projectPhysicalLineages (ω t).1 (ω t).2).partition)
  else Measure.dirac (fun _ => ⊥)

theorem tendsto_twoTypeStationaryPhysical_genealogy_fdd_of_quiet
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Partitions) {L : ℝ}
    (hquiet : Tendsto (fun N => ((A N).pathLaw (quiet ⊥)).real
      {ω | ∀ i, (ω ⌊t i / ((N : ℝ) * ε N)⌋₊).partition = y i}) atTop (𝓝 L)) :
    Tendsto (fun N =>
      (twoTypeStationaryPhysicalPartitionLaw w ρ ε hw hρ hε π₀ hπ₀ hπsum hπ N).real
        {ω | ∀ i, ω ⌊t i / ((N : ℝ) * ε N)⌋₊ = y i}) atTop (𝓝 L) := by
  classical
  let μ (N : ℕ) : Measure (TwoTypeLineageState N α) :=
    if h : Fintype.card α ≤ N then
      (stationaryPhysicalInitialLaw h (π₀ N) (hπ₀ N) (hπsum N)).map
        (fun x => projectPhysicalLineages x.1 x.2)
    else Measure.dirac (quiet ⊥)
  let _ (N : ℕ) : IsProbabilityMeasure (μ N) := by
    dsimp [μ]
    split <;> infer_instance
  let E (N : ℕ) : Set (ℕ → TwoTypeLineageState N α) :=
    {ω | ∀ i, (ω ⌊t i / ((N : ℝ) * ε N)⌋₊).partition = y i}
  have hE (N : ℕ) : MeasurableSet (E N) := by
    change MeasurableSet {ω : ℕ → TwoTypeLineageState N α |
      ∀ i, (ω ⌊t i / ((N : ℝ) * ε N)⌋₊).partition = y i}
    rw [show {ω : ℕ → TwoTypeLineageState N α |
        ∀ i, (ω ⌊t i / ((N : ℝ) * ε N)⌋₊).partition = y i} =
      ⋂ i, (fun ω : ℕ → TwoTypeLineageState N α =>
        ω ⌊t i / ((N : ℝ) * ε N)⌋₊) ⁻¹' {z | z.partition = y i} from by ext ω; simp]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ MeasurableSet.of_discrete
  have hπlim := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε π₀ hπ₀ hπ
    hr hπsum hρlim hc
  have hπ₁ : Tendsto (fun N => π₀ N 0) atTop (𝓝 1) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hπlim
  have hμ : Tendsto (fun N => (μ N).real {quiet ⊥}) atTop (𝓝 1) := by
    apply hπ₁.congr'
    filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
    dsimp [μ]
    rw [dite_eq_left hN, measureReal_def, stationaryPhysicalInitialLaw_project_quiet,
      ENNReal.toReal_ofReal (hπ₀ N 0)]
  have hmix := tendsto_law_real_of_concentrating_start (fun N => (A N).toProcess) μ
    (fun _ => quiet ⊥) E hE hμ hquiet
  apply hmix.congr'
  filter_upwards [eventually_physicalParameters_admissible w ρ ε (Fintype.card α)
    hφ hwlim hρlim hc hεpos] with N hN
  let ρN : unitInterval := ⟨ρ N, hρ N⟩
  let εN : unitInterval := ⟨ε N, hε N⟩
  have hpos := twoTypeStationaryCountWeight_pos (w N) (hw N) ρN εN (π₀ N)
    (hπ₀ N) (hπsum N) (hπ N) hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2
  have hpath := stationaryPhysical_pathLaw_map_lineages hN.1 hN.2.1 (w N) (hw N) ρN εN
    (π₀ N) hpos (hπsum N) (hπ N)
  dsimp at hpath
  dsimp [μ]
  rw [twoTypeStationaryPhysicalPartitionLaw, dite_eq_left hN, dite_eq_left hN.2.1,
    twoTypeAugmentedChain, TwoTypeAugmented.chainForAll, dite_eq_left hN.1]
  let F := fun (p : ℕ → PhysicalState N α) t => projectPhysicalLineages (p t).1 (p t).2
  let G := fun (p : ℕ → TwoTypeLineageState N α) t => (p t).partition
  have hf : Measurable (fun x : PhysicalState N α => projectPhysicalLineages x.1 x.2) :=
    Measurable.of_discrete
  have hF : Measurable F := Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hg : Measurable (fun x : TwoTypeLineageState N α => x.partition) := Measurable.of_discrete
  have hG : Measurable G := Measurable.of_eval (fun i => hg.comp (measurable_pi_apply i))
  have hobs : MeasurableSet {ω : ℕ → Partitions | ∀ i, ω ⌊t i / ((N : ℝ) * ε N)⌋₊ = y i} := by
    rw [show {ω : ℕ → Partitions | ∀ i, ω ⌊t i / ((N : ℝ) * ε N)⌋₊ = y i} =
      ⋂ i, (fun ω : ℕ → Partitions => ω ⌊t i / ((N : ℝ) * ε N)⌋₊) ⁻¹' {y i} from by ext ω; simp]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton (y i))
  change _ = (Measure.map (G ∘ F) _).real _
  rw [← Measure.map_map hG hF, hpath, map_measureReal_apply hG hobs]
  rfl

theorem tendsto_twoTypeStationaryPhysical_genealogy_fdd
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ)))
    {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t) (ht₀ : ∀ i, 0 ≤ t i)
    (y : Fin m → Partitions) :
    Tendsto (fun N =>
      (twoTypeStationaryPhysicalPartitionLaw w ρ ε hw hρ hε π₀ hπ₀ hπsum hπ N).real
        {ω | ∀ i, ω ⌊t i / ((N : ℝ) * ε N)⌋₊ = y i}) atTop
      (𝓝 ((lambdaPartitionChain α (excursionLambda η
        (founderCaptureLaw φ r hφ hr))).fddMass ⊥ t y)) :=
  tendsto_twoTypeStationaryPhysical_genealogy_fdd_of_quiet w ρ ε hw hρ hε π₀ hπ₀ hπsum hπ
    hφ hr hwlim hρlim hc hεpos t y
    (tendsto_twoTypeAugmented_genealogy_fdd w ρ ε hw hρ hε π₀ hπ₀ hπ hπsum
      hφ hr hwlim hρlim hc hεpos η hη t ht ht₀ ⊥ y)

end Rhone.Coalescent
