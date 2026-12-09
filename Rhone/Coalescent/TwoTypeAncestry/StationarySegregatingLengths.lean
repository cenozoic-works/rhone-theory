/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryBranchLengths

/-! # Segregating branch lengths and stability after sample absorption -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)


abbrev SegregatingBins (α : Type*) [Fintype α] := Fin (Fintype.card α - 1)

noncomputable def segregatingBranchBinCount (i : SegregatingBins α) (p : Parts) : ℝ :=
  branchBinCount ⟨i.val + 1, by have := i.isLt; omega⟩ p

theorem segregatingBranchBinCount_top (i : SegregatingBins α) :
    segregatingBranchBinCount i (⊤ : Parts) = 0 := by
  unfold segregatingBranchBinCount branchBinCount
  suffices h : ((⊤ : Parts).parts.filter (fun B => B.card = i.val + 1)) = ∅ by simp [h]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨hb, hs⟩ := mem_filter.mp hB
  have h := Finpartition.parts_top_subset (univ : Finset α) hb
  rw [mem_singleton.mp h, card_univ] at hs
  have := i.isLt
  omega

noncomputable def truncatedSegregatingLengths [TopologicalSpace Parts] {T : ℝ}
    (p : D T Parts) (i : SegregatingBins α) : ℝ :=
  ∫ t : Set.Icc (0 : ℝ) T, segregatingBranchBinCount i (p t) ∂compactTimeVolume T

theorem truncatedSegregatingLengths_eq_of_overlap [TopologicalSpace Parts]
    {T U : ℝ} (hTU : T ≤ U) (p : D T Parts) (q : D U Parts)
    (he : ∀ (t : Set.Icc (0 : ℝ) T) (u : Set.Icc (0 : ℝ) U), (t : ℝ) = u → p t = q u)
    (htop : ∀ u : Set.Icc (0 : ℝ) U, T < (u : ℝ) → q u = ⊤) :
    truncatedSegregatingLengths p = truncatedSegregatingLengths q := by
  classical
  funext i
  let f (x : ℝ) := if h : x ∈ Set.Icc (0 : ℝ) U then
    segregatingBranchBinCount i (q ⟨x, h⟩) else 0
  have hp : (fun t : Set.Icc (0 : ℝ) T => segregatingBranchBinCount i (p t)) =
      fun (t : Set.Icc (0 : ℝ) T) => f (t : ℝ) := by
    funext t
    have hu : (t : ℝ) ∈ Set.Icc (0 : ℝ) U := ⟨t.property.1, t.property.2.trans hTU⟩
    simp only [f, dite_eq_left hu, he t ⟨t, hu⟩ rfl]
  have hq : (fun t : Set.Icc (0 : ℝ) U => segregatingBranchBinCount i (q t)) =
      fun (t : Set.Icc (0 : ℝ) U) => f (t : ℝ) := by
    funext t
    simp only [f, dite_eq_left t.property]
  unfold truncatedSegregatingLengths compactTimeVolume
  rw [hp, hq, integral_subtype_comap measurableSet_Icc f,
    integral_subtype_comap measurableSet_Icc f]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Set.Icc_subset_Icc le_rfl hTU) ?_
  rintro x ⟨hx, hn⟩
  have hxT : T < x := lt_of_not_ge (fun h => hn ⟨hx.1, h⟩)
  simp only [f, dite_eq_left hx, htop ⟨x, hx⟩ hxT, segregatingBranchBinCount_top]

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


omit [SecondCountableTopology (Finpartition (univ : Finset α))] in
theorem measurable_truncatedSegregatingLengths (hT : 0 ≤ T) :
    Measurable (truncatedSegregatingLengths (α := α) (T := T)) := by
  let : IsFiniteMeasure (compactTimeVolume T) := compactTimeVolume_isFinite T
  apply measurable_pi_iff.mpr
  intro i
  have hm : Measurable (fun x : D T Parts × Set.Icc (0 : ℝ) T =>
      segregatingBranchBinCount i (x.1 x.2)) :=
    Measurable.of_discrete.comp (measurable_skorokhod_jointEval_finite hT)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem tendsto_twoTypeStationary_truncatedSegregatingLengths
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
    Tendsto (fun N => (P N).map truncatedSegregatingLengths) atTop
      (𝓝 (ν.map truncatedSegregatingLengths)) := by
  intro P ν
  let : IsFiniteMeasure (compactTimeVolume T) := compactTimeVolume_isFinite T
  refine tendsto_integrated_pathVector_of_orderedFDD hT.le (compactTimeVolume T)
    segregatingBranchBinCount
    (Fintype.card α)
    (fun i => norm_branchBinCount_le ⟨i.val + 1, by have := i.isLt; omega⟩) P ν ?_
  intro m t ht y
  exact tendsto_twoTypeStationaryGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu husum
    hφ hr hwlim hρlim hc hεpos η hη hT t ht y

end Rhone.Coalescent
