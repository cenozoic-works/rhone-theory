/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryGridFDD
public import Rhone.Probability.Skorokhod.ObservationVector
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Joint limits of clipped pair merger times in stationary two-type genealogies -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeLineageState
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology NNReal ENNReal

noncomputable def compactTimeVolume (T : ℝ) : Measure (Set.Icc (0 : ℝ) T) :=
  (volume : Measure ℝ).comap Subtype.val

private theorem isFiniteMeasure_compactTimeVolume (T : ℝ) :
    IsFiniteMeasure (compactTimeVolume T) := by
  constructor
  rw [compactTimeVolume, comap_subtype_coe_apply measurableSet_Icc,
    Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem integral_unentered_eq_sInf {T : ℝ} (hT : 0 ≤ T)
    (B : Set (Set.Icc (0 : ℝ) T)) (hB : IsUpperSet B) :
    (∫ t : Set.Icc (0 : ℝ) T, Bᶜ.indicator (fun _ => (1 : ℝ)) t ∂compactTimeVolume T) =
      sInf (insert T (Subtype.val '' B)) := by
  classical
  let I := Set.Icc (0 : ℝ) T
  let U : Set ℝ := insert T (Subtype.val '' B)
  let b := sInf U
  have hU₀ : U.Nonempty := ⟨T, Set.mem_insert _ _⟩
  have h0 (v : ℝ) (hv : v ∈ U) : 0 ≤ v := by
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨s, _, rfl⟩
    · exact hT
    · exact s.property.1
  have hU₁ : BddBelow U := ⟨0, h0⟩
  have hb₀ : 0 ≤ b := le_csInf hU₀ h0
  have hb₁ : b ≤ T := csInf_le hU₁ (Set.mem_insert _ _)
  let A : Set I := {t | (t : ℝ) < b}
  have hA : MeasurableSet A := measurableSet_lt measurable_subtype_coe measurable_const
  have hlt (t : I) (ht : (t : ℝ) < b) : t ∉ B := by
    intro htB
    exact (not_le_of_gt ht) (csInf_le hU₁ (Set.mem_insert_of_mem _ ⟨t, htB, rfl⟩))
  have hgt (t : I) (ht : b < (t : ℝ)) : t ∈ B := by
    obtain ⟨v, hv, hvt⟩ := exists_lt_of_csInf_lt hU₀ ht
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨s, hs, rfl⟩
    · exact (not_lt_of_ge t.property.2 hvt).elim
    · exact hB hvt.le hs
  have hbnull : (compactTimeVolume T) {t | (t : ℝ) = b} = 0 := by
    rw [compactTimeVolume, comap_subtype_coe_apply measurableSet_Icc]
    apply measure_mono_null _ (measure_singleton b)
    intro v hv
    obtain ⟨t, ht, he⟩ := hv
    exact he.symm.trans ht
  have he : (Bᶜ.indicator (fun _ => (1 : ℝ))) =ᵐ[(compactTimeVolume T)] A.indicator 1 := by
    have hbne : ∀ᵐ t : I ∂(compactTimeVolume T), (t : ℝ) ≠ b := ae_iff.mpr (by simpa using hbnull)
    filter_upwards [hbne] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [Set.indicator_of_mem (Set.mem_compl (hlt t h)), Set.indicator_of_mem (show t ∈ A from h)]
      rfl
    · rw [Set.indicator_of_notMem (by simpa using hgt t h),
        Set.indicator_of_notMem (show t ∉ A from not_lt_of_ge h.le)]
  have himage : (Subtype.val : I → ℝ) '' A = Set.Ico 0 b := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.property.1, hs⟩
    · intro ht
      exact ⟨⟨t, ht.1, ht.2.le.trans hb₁⟩, ht.2, rfl⟩
  change (∫ t : I, Bᶜ.indicator (fun _ => (1 : ℝ)) t ∂compactTimeVolume T) = b
  rw [integral_congr_ae he, integral_indicator_one hA, measureReal_def, compactTimeVolume,
    comap_subtype_coe_apply measurableSet_Icc, himage, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hb₀]

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

noncomputable section

def pairUnmerged (ij : α × α) (π : Parts) : ℝ :=
  if π.part ij.1 = π.part ij.2 then 0 else 1

def clippedPairMergerTimeVector [TopologicalSpace Parts] {T : ℝ} (p : D T Parts) (ij : α × α) : ℝ :=
  ∫ t : Set.Icc (0 : ℝ) T, pairUnmerged ij (p t) ∂compactTimeVolume T

private theorem part_preserved_of_refinement {π σ : Parts} (h : π ≤ σ) (a b : α)
    (hab : π.part a = π.part b) : σ.part a = σ.part b := by
  obtain ⟨B, hB, hsub⟩ := h (π.part_mem.mpr (mem_univ a))
  have ha := hsub (π.mem_part (mem_univ a))
  have hb : b ∈ B := hsub (by rw [hab]; exact π.mem_part (mem_univ b))
  exact (σ.part_eq_of_mem hB ha).trans (σ.part_eq_of_mem hB hb).symm

theorem clippedPairMergerTimeVector_eq_sInf [TopologicalSpace Parts] {T : ℝ}
    (hT : 0 ≤ T) (p : D T Parts)
    (hp : Monotone (fun t : Set.Icc (0 : ℝ) T => p t)) (ij : α × α) :
    clippedPairMergerTimeVector p ij = sInf (insert T
      (Subtype.val '' {t : Set.Icc (0 : ℝ) T | (p t).part ij.1 = (p t).part ij.2})) := by
  classical
  let B : Set (Set.Icc (0 : ℝ) T) := {t | (p t).part ij.1 = (p t).part ij.2}
  have hB : IsUpperSet B := fun _ _ hst hs =>
    part_preserved_of_refinement (hp hst) _ _ hs
  have he (t : Set.Icc (0 : ℝ) T) :
      pairUnmerged ij (p t) = Bᶜ.indicator (fun _ => (1 : ℝ)) t := by
    by_cases h : (p t).part ij.1 = (p t).part ij.2 <;> simp [pairUnmerged, B, h]
  simp_rw [clippedPairMergerTimeVector, he]
  exact integral_unentered_eq_sInf hT B hB

variable [MetricSpace (Finpartition (univ : Finset α))]
  [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  {T : ℝ} [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

theorem tendsto_twoTypeStationary_clippedPairMergerTimeVector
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
    Tendsto (fun N => (P N).map clippedPairMergerTimeVector) atTop
      (𝓝 (ν.map clippedPairMergerTimeVector)) := by
  intro P ν
  let κ := compactTimeVolume T
  let : IsFiniteMeasure κ := isFiniteMeasure_compactTimeVolume T
  change Tendsto (fun N => (P N).map (fun (p : D T Parts) ij =>
      ∫ t, pairUnmerged ij (p t) ∂κ)) atTop
    (𝓝 (ν.map (fun (p : D T Parts) ij => ∫ t, pairUnmerged ij (p t) ∂κ)))
  refine tendsto_integrated_pathVector_of_orderedFDD hT.le κ pairUnmerged 1 ?_ P ν ?_
  · intro ij π
    unfold pairUnmerged
    split <;> simp
  · intro m t ht y
    exact tendsto_twoTypeStationaryGridProbability_real_cylinder w ρ ε hw hρ hε u hu₀ hu husum
      hφ hr hwlim hρlim hc hεpos η hη hT t ht y

end

end Rhone.Coalescent
