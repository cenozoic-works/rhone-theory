/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Monotone
public import Rhone.Coalescent.TwoTypeAncestry.ZeroHeredityOscillation
public import Rhone.MarkovChain.PathConvergence.IntegerGridSeparatedMesh
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath
public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Compact containment of quiet-start paths when limiting heredity is zero -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset MeasureTheory Matrix Rhone.MarkovChain TwoTypeLineageState
  External.RandomTrees.Skorokhod
open scoped Topology ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Parts" => Finpartition (univ : Finset α)

variable [MetricSpace (Finpartition (univ : Finset α))] {T : ℝ}

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "μ" => twoTypeQuietGridProbability (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

private theorem integerGridPath_range_subset_finiteMeshPaths {S : Type*} [TopologicalSpace S]
    (hT : 0 < T) (a : ℝ) : Set.range (integerGridPath (S := S) a hT) ⊆ finiteMeshPaths T S := by
  rintro _ ⟨f, rfl⟩
  unfold integerGridPath
  exact finiteArrivalPath_mem_finiteMeshPaths hT _ _

private def separatedMeshSet (δ : ℝ) : Set (D T Parts) :=
  {f | ∃ n ≤ Fintype.card Parts, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → Parts,
    (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z}

private theorem separatedMeshSet_subset (δ : ℝ) :
    separatedMeshSet (α := α) (T := T) δ ⊆ finiteMeshPaths T Parts := by
  rintro _ ⟨n, _, a, z, _, rfl⟩
  exact Set.mem_iUnion.2 ⟨n, (a, z), rfl⟩

private theorem integerGridPath_mem_separatedMeshSet {N : ℕ} {step δ : ℝ}
    (hs : 0 < step) (hT : 0 < T) (hδ : 0 < δ) (hδT : δ ≤ T)
    (ω : ℕ → TwoTypeLineageState N α) (hmono : Monotone (fun i => (ω i).partition))
    (hgood : ω ∉ FinChain.gridTransitionSpacingFailure
      (fun x y : TwoTypeLineageState N α => x.partition ≠ y.partition) T step δ) :
    integerGridPath step hT (fun i => (ω i).partition) ∈ separatedMeshSet δ := by
  let f := fun i => (ω i).partition
  let m := ⌊T / step⌋₊
  have hborder (i : ℕ) (hi : i ∈ gridChangeIndices f m) :
      δ ≤ ((i + 1 : ℕ) : ℝ) * step ∧ ((i + 1 : ℕ) : ℝ) * step + δ ≤ T := by
    obtain ⟨hi, hne⟩ := mem_gridChangeIndices.1 hi
    have ha : ¬ ((i + 1 : ℕ) : ℝ) * step < δ := fun h =>
      hgood (Or.inl ⟨i, hi, h, hne⟩)
    have hb : ¬ T - ((i + 1 : ℕ) : ℝ) * step < δ := fun h =>
      hgood (Or.inr (Or.inl ⟨i, hi, h, hne⟩))
    exact ⟨le_of_not_gt ha, by linarith [le_of_not_gt hb]⟩
  have hgap (i : ℕ) (hi : i ∈ gridChangeIndices f m) (j : ℕ) (hj : j ∈ gridChangeIndices f m)
      (hij : i < j) : ((i + 1 : ℕ) : ℝ) * step + δ ≤ ((j + 1 : ℕ) : ℝ) * step := by
    obtain ⟨_, hi⟩ := mem_gridChangeIndices.1 hi
    obtain ⟨hj, hne⟩ := mem_gridChangeIndices.1 hj
    have h : δ ≤ ((j - i : ℕ) : ℝ) * step := le_of_not_gt fun h =>
      hgood (Or.inr (Or.inr ⟨i, j, hij, hj, h, hi, hne⟩))
    rw [Nat.cast_sub hij.le, sub_mul] at h
    push_cast
    linarith
  exact integerGridPath_has_separated_timeMesh hs hT hδ hδT f _
    (gridChangeIndices_card_le_of_monotone hmono m) hborder hgap

variable [SecondCountableTopology (Finpartition (univ : Finset α))]
  [BorelSpace (Finpartition (univ : Finset α))]
  [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
  [BorelSpace (D T (Finpartition (univ : Finset α)))]

theorem twoTypeQuietGridProbability_compact_mesh {φ η : ℝ}
    (hT : 0 < T) (hφ : 0 < φ) (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η))
    (ζ : ℝ≥0∞) (hζ : 0 < ζ) :
    ∃ K : Set (D T Parts), IsCompact K ∧ K ⊆ finiteMeshPaths T Parts ∧
      ∀ N, (μ hT N).toMeasure Kᶜ ≤ ζ := by
  obtain ⟨b, hb, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨δ, hδ, hδT, hsmall⟩ :=
    eventually_twoType_visibleGridSpacing_zeroHeredity (α := α) w ρ ε hw hρ hε u hu₀ hu
      hφ hT husum hwlim hρlim hc hεpos hη (fun _ => quiet ⊥) (fun _ => rfl) hbr
  have hcpos : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [hεpos, eventually_ge_atTop 1] with N he hn
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsmall.and hcpos)
  let E (N : Fin N₀) : Set (D T Parts) := Set.range (integerGridPath (c N.val) hT)
  let K₀ := separatedMeshSet (α := α) (T := T) δ
  have hK₀ : IsCompact K₀ := isCompact_separated_timeMeshPaths hδ _
  let K := K₀ ∪ ⋃ N : Fin N₀, E N
  have hK : IsCompact K := hK₀.union (isCompact_iUnion fun _ =>
    (finite_integerGridPath_range hT _).isCompact)
  have hKmem : K ⊆ finiteMeshPaths T Parts := Set.union_subset (separatedMeshSet_subset δ)
    (Set.iUnion_subset fun _ => integerGridPath_range_subset_finiteMeshPaths hT _)
  refine ⟨K, hK, hKmem, ?_⟩
  intro N
  rw [twoTypeQuietGridProbability_apply w ρ ε hw hρ hε u hu₀ hu hT N Kᶜ
    hK.isClosed.measurableSet.compl]
  let P := (A N).pathLaw (quiet (⊥ : Parts))
  let f (ω : ℕ → TwoTypeLineageState N α) :=
    integerGridPath (c N) hT (fun i => (ω i).partition)
  change P (f ⁻¹' Kᶜ) ≤ ζ
  by_cases hn : N < N₀
  · have he : f ⁻¹' Kᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro ω hω
      exact hω (Or.inr (Set.mem_iUnion.2 ⟨⟨N, hn⟩, ⟨fun i => (ω i).partition, rfl⟩⟩))
    rw [he, measure_empty]
    exact hζ.le
  · obtain ⟨hsmallN, hcN⟩ := hN₀ N (le_of_not_gt hn)
    let B := FinChain.gridTransitionSpacingFailure
      (fun x y : TwoTypeLineageState N α => x.partition ≠ y.partition) T (c N) δ
    have hmono : ∀ᵐ ω ∂P, Monotone (fun i => (ω i).partition) :=
      TwoTypeAugmented.chainForAll_ae_monotone_partition (w N) (ρ N) (ε N)
        (hw N) (hρ N) (hε N) _ (quiet ⊥)
    have hs : ∀ᵐ ω ∂P, ω ∈ f ⁻¹' Kᶜ → ω ∈ B := by
      filter_upwards [hmono] with ω hm ho
      by_contra hg
      exact ho (Or.inl (integerGridPath_mem_separatedMeshSet hcN hT hδ hδT ω hm hg))
    have hbN : P B ≤ ζ := by
      have he := ENNReal.ofReal_le_ofReal hsmallN.le
      change ENNReal.ofReal (P.real B) ≤ ENNReal.ofReal (b : ℝ) at he
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
      exact he.trans (by simpa using hbζ.le)
    exact (measure_mono_ae hs).trans hbN

theorem isTight_twoTypeQuietGridProbability_zeroHeredity {φ η : ℝ}
    (hT : 0 < T) (hφ : 0 < φ) (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η)) :
    IsTightMeasureSet (Set.range fun N => (μ hT N).toMeasure) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ζ hζ
  obtain ⟨K, hK, _, hmass⟩ :=
    twoTypeQuietGridProbability_compact_mesh (α := α) w ρ ε hw hρ hε u hu₀ hu
      hT hφ husum hwlim hρlim hc hεpos hη ζ hζ
  exact ⟨K, hK, by rintro _ ⟨N, rfl⟩; exact hmass N⟩

end Rhone.Coalescent
