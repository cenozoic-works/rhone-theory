/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryCollapsedGrid
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Monotone
public import Rhone.MarkovChain.PathConvergence.MarkedGridPathTightness
public import Rhone.MarkovChain.PathConvergence.MarkedGridPathOscillation
public import Rhone.MarkovChain.PathConvergence.SkorokhodTightFDD

/-! # Compact J₁ convergence of the excursion-collapsed two-type genealogy -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N
local notation "Q" => twoTypeQuietCollapsedGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu

theorem tendsto_twoTypeQuietCollapsedGridProbability
    (hT : 0 < T) (husum : ∀ N, ∑ i, u N i = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    Tendsto (Q hT) atTop
      (𝓝 ((lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
        |>.pathProbabilityMeasure ⊥ hT)) := by
  let R := lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr))
  let ν : ProbabilityMeasure (D T Parts) := R.pathProbabilityMeasure ⊥ hT
  let x (N : ℕ) : TwoTypeLineageState N α := quiet ⊥
  let v (N : ℕ) : (ℕ → TwoTypeLineageState N α) → (ℕ → Parts) :=
    FinChain.collapseQuietExcursions count 0 partition
  let J (N : ℕ) : TwoTypeLineageState N α → TwoTypeLineageState N α → Prop :=
    FinChain.quietVisibleChange count 0 (fun s => (s.count, s.partition))
  have hv (N : ℕ) : Measurable (v N) :=
    FinChain.measurable_collapseQuietExcursions _ _ _ MeasurableSet.of_discrete
      Measurable.of_discrete
  have hmono (N : ℕ) : ∀ᵐ ω ∂(A N).pathLaw (x N), Monotone (v N ω) := by
    let C := (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).stationaryReverse
      (u N) (hu₀ N) (hu N)
    have h := TwoTypeAugmented.chainForAll_ae_monotone_partition (w N) (ρ N) (ε N)
      (hw N) (hρ N) (hε N) C (x N)
    exact h.mono fun ω hω => FinChain.monotone_collapseQuietExcursions count 0 partition ω hω
  have hmark (N : ℕ) : ∀ᵐ ω ∂(A N).pathLaw (x N),
      ∀ i, v N ω i ≠ v N ω (i + 1) → J N (ω i) (ω (i + 1)) :=
    Eventually.of_forall fun ω i hi =>
      FinChain.quietVisibleChange_of_collapseQuietExcursions_ne count 0 partition ω hi
  have hcpos : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [hεpos, eventually_ge_atTop 1] with N he hn
    exact mul_pos (by exact_mod_cast hn) he
  obtain ⟨B, hB, hrare⟩ :=
    eventually_twoType_quietCountOrPartitionChange_le_clock (α := α)
      w ρ ε hw hρ hε u hu₀ hu hc hεpos hη
  have hcompact (ζ : ℝ≥0∞) (hζ : 0 < ζ) :
      ∃ K : Set (D T Parts), IsCompact K ∧ K ⊆ finiteMeshPaths T Parts ∧
        ∀ N, (Q hT N).toMeasure Kᶜ ≤ ζ :=
    FinChain.compact_mesh_gridObservation_of_rare A x c hT J v hv hmono hmark
      hc hcpos hB hrare hζ
  refine tendsto_skorokhod_probabilityMeasure_of_tight_fdd hT.le (Q hT) ν ?_ ?_ ?_ ?_ ?_
  · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
    intro ζ hζ
    obtain ⟨K, hK, _, hmass⟩ := hcompact ζ hζ
    exact ⟨K, hK, by rintro _ ⟨N, rfl⟩; exact hmass N⟩
  · intro ζ hζ
    obtain ⟨K, hK, hsub, hmass⟩ := hcompact ζ hζ
    exact ⟨K, hK, hsub, Eventually.of_forall hmass⟩
  · exact R.pathProbabilityMeasure_ae_finiteMesh ⊥ hT
  · intro t ht _ ζ hζ
    exact FinChain.eventually_gridObservation_oscillation_small_of_rare
      A x c hT J v hv hmark hc hcpos hB hrare t ht hζ
  · intro I z
    refine tendsto_skorokhodEvalMarginals_of_monotoneFDD hT.le
      (fun N => (Q hT N).toMeasure) ν.toMeasure ?_ I z
    intro m t ht y
    exact tendsto_twoTypeQuietCollapsedGridProbability_real_cylinder w ρ ε hw hρ hε
      u hu₀ hu husum hφ hr hwlim hρlim hc hεpos η hη hT t ht y

theorem tendsto_twoTypeStationaryCollapsedGridProbability
    (hT : 0 < T) (husum : ∀ N, ∑ i, u N i = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 (η : ℝ))) :
    Tendsto (twoTypeStationaryCollapsedGridProbability (α := α)
      w ρ ε hw hρ hε u hu₀ husum hu hT) atTop
      (𝓝 ((lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
        |>.pathProbabilityMeasure ⊥ hT)) :=
  tendsto_twoTypeStationaryCollapsedGridProbability_of_quiet w ρ ε hw hρ hε u hu₀ husum hu
    hT hφ hr hwlim hρlim hc hεpos _
    (tendsto_twoTypeQuietCollapsedGridProbability w ρ ε hw hρ hε u hu₀ hu
      hT husum hφ hr hwlim hρlim hc hεpos η hη)

end Rhone.Coalescent
