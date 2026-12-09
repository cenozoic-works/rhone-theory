/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.TypedGridFDD
public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridTransfer

/-! # Stationary cylinder convergence on the generation grid -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

theorem tendsto_twoTypeStationaryGridProbability_real_cylinder
    (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
    (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
    (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)
    (husum : ∀ N, ∑ i, u N i = 1) {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (η : ℝ≥0) (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * ((N : ℝ) * ε N)))
      atTop (𝓝 (η : ℝ)))
    (hT : 0 < T) {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T) (ht : Monotone t)
    (y : Fin m → Parts) :
    Tendsto (fun N =>
      (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT N).toMeasure.real
        {p | ∀ i, p (t i) = y i}) atTop
      (𝓝 ((RateChain.pathProbabilityMeasure
        (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
        ⊥ hT).toMeasure.real {p | ∀ i, p (t i) = y i})) := by
  let B : Set (D T Parts) := {p | ∀ i, p (t i) = y i}
  have hB : MeasurableSet B := by
    have he : B = ⋂ i : Fin m, (fun p : D T Parts => p (t i)) ⁻¹' {y i} := by
      ext p
      simp [B]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurable_skorokhod_eval_finite (t i) (measurableSet_singleton _)
  let g (N : ℕ) := integerGridPath (S := Parts) ((N : ℝ) * ε N) hT
  have hg (N : ℕ) : Measurable (g N) := measurable_integerGridPath _ _
  let P (N : ℕ) :=
    (twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT N).toMeasure
  let Q (N : ℕ) := (twoTypeQuietGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu hT N).toMeasure
  have hdiff := tendsto_twoTypeStationaryPath_event_difference_zero w ρ ε hw hρ hε u hu₀ husum hu
    hφ hr hwlim hρlim hc hεpos (fun N => g N ⁻¹' B) (fun N => hg N hB)
  have hdiff' : Tendsto (fun N => |(P N).real B - (Q N).real B|) atTop (𝓝 0) := by
    apply hdiff.congr
    intro N
    have hP : (P N) B = (twoTypeStationaryPhysicalPartitionLaw
        w ρ ε hw hρ hε u hu₀ husum hu N) (g N ⁻¹' B) := by
      unfold P twoTypeStationaryGridProbability
      exact Measure.map_apply (hg N) hB
    have hQ := twoTypeQuietGridProbability_apply w ρ ε hw hρ hε u hu₀ hu hT N B hB
    simp only [measureReal_def, hP, Q, hQ]
    rfl
  have hzero : Tendsto (fun N => (P N).real B - (Q N).real B) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa [Real.dist_eq] using hdiff'
  have hquiet := tendsto_twoTypeQuietGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu
    husum hφ hr hwlim hρlim hc hεpos η hη hT t ht y
  simpa only [zero_add, sub_add_cancel, Q, P, B] using hzero.add hquiet

end Rhone.Coalescent
