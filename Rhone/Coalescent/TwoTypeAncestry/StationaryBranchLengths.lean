/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryPairMergerTimes

/-! # Joint limits of truncated branch length by descendant count -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

noncomputable def branchBinCount (i : Fin (Fintype.card α + 1)) (π : Parts) : ℝ :=
  ((π.parts.filter (fun B => B.card = i.val)).card : ℝ)

theorem branchBinCount_nonneg (i : Fin (Fintype.card α + 1)) (π : Parts) :
    0 ≤ branchBinCount i π := Nat.cast_nonneg _

theorem norm_branchBinCount_le (i : Fin (Fintype.card α + 1)) (π : Parts) :
    ‖branchBinCount i π‖ ≤ Fintype.card α := by
  rw [Real.norm_of_nonneg (branchBinCount_nonneg i π)]
  unfold branchBinCount
  exact_mod_cast (card_filter_le π.parts (fun B : Finset α => B.card = i.val)).trans
    (π.card_parts_le_card.trans_eq card_univ)

noncomputable def truncatedBranchLengthBins [TopologicalSpace Parts] {T : ℝ}
    (p : D T Parts) (i : Fin (Fintype.card α + 1)) : ℝ :=
  ∫ t : Set.Icc (0 : ℝ) T, branchBinCount i (p t) ∂compactTimeVolume T

theorem truncatedBranchLengthBins_nonneg [TopologicalSpace Parts] {T : ℝ}
    (p : D T Parts) (i : Fin (Fintype.card α + 1)) : 0 ≤ truncatedBranchLengthBins p i :=
  integral_nonneg fun t => branchBinCount_nonneg i (p t)

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

private theorem compactTimeVolume_isFinite (T : ℝ) : IsFiniteMeasure (compactTimeVolume T) := by
  constructor
  rw [compactTimeVolume, comap_subtype_coe_apply measurableSet_Icc,
    Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem tendsto_twoTypeStationary_truncatedBranchLengthBins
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
    (hT : 0 < T) :
    let P := twoTypeStationaryGridProbability (α := α) w ρ ε hw hρ hε u hu₀ husum hu hT
    let ν := (lambdaPartitionChain α (excursionLambda η (founderCaptureLaw φ r hφ hr)))
      |>.pathProbabilityMeasure ⊥ hT
    Tendsto (fun N => (P N).map truncatedBranchLengthBins) atTop
      (𝓝 (ν.map truncatedBranchLengthBins)) := by
  intro P ν
  let : IsFiniteMeasure (compactTimeVolume T) := compactTimeVolume_isFinite T
  refine tendsto_integrated_pathVector_of_orderedFDD hT.le (compactTimeVolume T) branchBinCount
    (Fintype.card α) norm_branchBinCount_le P ν ?_
  intro m t ht y
  exact tendsto_twoTypeStationaryGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu husum
    hφ hr hwlim hρlim hc hεpos η hη hT t ht y

end Rhone.Coalescent
