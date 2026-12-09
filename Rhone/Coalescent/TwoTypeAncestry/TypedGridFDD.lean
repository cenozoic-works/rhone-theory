/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.QuietStartConvergence
public import Rhone.Coalescent.TwoTypeAncestry.ZeroHeredityOscillation
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw

/-! # The typed grid cylinders and the Lambda path law -/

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

theorem tendsto_twoTypeQuietGridProbability_real_cylinder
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
      (twoTypeQuietGridProbability w ρ ε hw hρ hε u hu₀ hu hT N).toMeasure.real
        {p | ∀ i, p (t i) = y i}) atTop
      (𝓝 ((RateChain.pathProbabilityMeasure
        (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
        ⊥ hT).toMeasure.real {p | ∀ i, p (t i) = y i})) := by
  rw [RateChain.pathProbabilityMeasure_real_cylinder _ _ hT t ht y]
  refine (tendsto_twoTypeAugmented_genealogy_fdd w ρ ε hw hρ hε u hu₀ hu husum
    hφ hr hwlim hρlim hc hεpos η hη (fun i => (t i : ℝ)) (fun _ _ h => ht h)
    (fun i => (t i).property.1) ⊥ y).congr' ?_
  have hE : MeasurableSet {p : D T Parts | ∀ i, p (t i) = y i} := by
    rw [show {p : D T Parts | ∀ i, p (t i) = y i} =
      ⋂ i : Fin m, (fun p : D T Parts => p (t i)) ⁻¹' {y i} by ext p; simp]
    exact MeasurableSet.iInter fun i =>
      measurable_skorokhod_eval_finite (t i) (measurableSet_singleton (y i))
  filter_upwards [eventually_ge_atTop 1, hεpos] with N hN hεN
  have hclock : 0 < (N : ℝ) * ε N := mul_pos (by exact_mod_cast (show 0 < N by omega)) hεN
  simp only [measureReal_def]
  rw [twoTypeQuietGridProbability_apply _ _ _ _ _ _ _ _ _ hT N _ hE]
  refine congrArg (fun E => ((twoTypeAugmentedChain (α := α)
    w ρ ε hw hρ hε u hu₀ hu N).pathLaw (quiet ⊥) E).toReal) ?_
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, integerGridPath_apply hclock hT]

end Rhone.Coalescent
