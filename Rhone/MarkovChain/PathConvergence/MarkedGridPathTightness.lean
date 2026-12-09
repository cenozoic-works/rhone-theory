/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.GridTransitionSpacing
public import Rhone.MarkovChain.PathConvergence.IntegerGridSeparatedMesh
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath
public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Tightness of monotone grid observations whose jumps require marked transitions -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open Filter MeasureTheory External.RandomTrees.Skorokhod
open scoped ENNReal Topology

variable {O : Type*} [Fintype O] [MetricSpace O] {T : ℝ}

private def separatedMarkedMeshSet (δ : ℝ) : Set (D T O) :=
  {f | ∃ n ≤ Fintype.card O, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → O,
    (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ f = timeMeshPath a z}

private theorem separatedMarkedMeshSet_subset (δ : ℝ) :
    separatedMarkedMeshSet (O := O) (T := T) δ ⊆ finiteMeshPaths T O := by
  rintro _ ⟨n, _, a, z, _, rfl⟩
  exact Set.mem_iUnion.2 ⟨n, (a, z), rfl⟩

omit [Fintype O] in
private theorem integerGridPath_range_subset_finiteMeshPaths (hT : 0 < T) (step : ℝ) :
    Set.range (integerGridPath (S := O) step hT) ⊆ finiteMeshPaths T O := by
  rintro _ ⟨f, rfl⟩
  unfold integerGridPath
  exact finiteArrivalPath_mem_finiteMeshPaths hT _ _

private theorem integerGridPath_mem_separatedMarkedMeshSet
    {S : Type*} [PartialOrder O] {step δ : ℝ} (hs : 0 < step) (hT : 0 < T)
    (hδ : 0 < δ) (hδT : δ ≤ T) (J : S → S → Prop) (ω : ℕ → S)
    (v : ℕ → O) (hmono : Monotone v)
    (hmark : ∀ i, v i ≠ v (i + 1) → J (ω i) (ω (i + 1)))
    (hgood : ω ∉ gridTransitionSpacingFailure J T step δ) :
    integerGridPath step hT v ∈ separatedMarkedMeshSet δ := by
  let m := ⌊T / step⌋₊
  have hborder (i : ℕ) (hi : i ∈ gridChangeIndices v m) :
      δ ≤ ((i + 1 : ℕ) : ℝ) * step ∧ ((i + 1 : ℕ) : ℝ) * step + δ ≤ T := by
    obtain ⟨hi, hne⟩ := mem_gridChangeIndices.1 hi
    have ha : ¬ ((i + 1 : ℕ) : ℝ) * step < δ := fun h =>
      hgood (Or.inl ⟨i, hi, h, hmark i hne⟩)
    have hb : ¬ T - ((i + 1 : ℕ) : ℝ) * step < δ := fun h =>
      hgood (Or.inr (Or.inl ⟨i, hi, h, hmark i hne⟩))
    exact ⟨le_of_not_gt ha, by linarith [le_of_not_gt hb]⟩
  have hgap (i : ℕ) (hi : i ∈ gridChangeIndices v m) (j : ℕ) (hj : j ∈ gridChangeIndices v m)
      (hij : i < j) : ((i + 1 : ℕ) : ℝ) * step + δ ≤ ((j + 1 : ℕ) : ℝ) * step := by
    obtain ⟨_, hi⟩ := mem_gridChangeIndices.1 hi
    obtain ⟨hj, hne⟩ := mem_gridChangeIndices.1 hj
    have h : δ ≤ ((j - i : ℕ) : ℝ) * step := le_of_not_gt fun h =>
      hgood (Or.inr (Or.inr ⟨i, j, hij, hj, h, hmark i hi, hmark j hne⟩))
    rw [Nat.cast_sub hij.le, sub_mul] at h
    push_cast
    linarith
  exact integerGridPath_has_separated_timeMesh hs hT hδ hδT v _
    (gridChangeIndices_card_le_of_monotone hmono m) hborder hgap

variable {S : ℕ → Type*} [∀ N, Fintype (S N)] [∀ N, MeasurableSpace (S N)]
  [∀ N, DiscreteMeasurableSpace (S N)] [PartialOrder O]
  [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
  [MeasurableSpace (D T O)] [BorelSpace (D T O)]

omit [Fintype O] in
theorem compact_mesh_gridObservation_of_rare [Finite O]
    (A : ∀ N, FinChain (S N)) (x : ∀ N, S N) (step : ℕ → ℝ) (hT : 0 < T)
    (J : ∀ N, S N → S N → Prop) (v : ∀ N, (ℕ → S N) → (ℕ → O))
    (hv : ∀ N, Measurable (v N))
    (hmono : ∀ N, ∀ᵐ ω ∂(A N).pathLaw (x N), Monotone (v N ω))
    (hmark : ∀ N, ∀ᵐ ω ∂(A N).pathLaw (x N),
      ∀ i, v N ω i ≠ v N ω (i + 1) → J N (ω i) (ω (i + 1)))
    (hs : Tendsto step atTop (𝓝 0)) (hspos : ∀ᶠ N in atTop, 0 < step N)
    {B : ℝ} (hB : 0 < B)
    (hrare : ∀ᶠ N in atTop, ∀ y, ((A N).kernel y).real {z | J N y z} ≤ B * step N)
    {ζ : ℝ≥0∞} (hζ : 0 < ζ) :
    ∃ K : Set (D T O), IsCompact K ∧ K ⊆ finiteMeshPaths T O ∧ ∀ N,
      (((A N).pathLaw (x N)).map (integerGridPath (step N) hT ∘ v N)) Kᶜ ≤ ζ := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  obtain ⟨b, hb, hbζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  let M := 2 * B + T * B ^ 2
  let δ := min T (b / (2 * M))
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := lt_min hT (div_pos hbr (by positivity))
  have hδT : δ ≤ T := min_le_left _ _
  have hMδ : M * δ ≤ b / 2 := by
    calc
      _ ≤ M * (b / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = _ := by field_simp
  have hsmall : ∀ᶠ N in atTop, B * step N < b / 2 :=
    (by simpa using hs.const_mul B : Tendsto (fun N => B * step N) atTop (𝓝 0)).eventually_lt_const
      (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hspos.and (hrare.and hsmall))
  let E (N : Fin N₀) : Set (D T O) := Set.range (integerGridPath (step N.val) hT)
  let K₀ := separatedMarkedMeshSet (O := O) (T := T) δ
  have hK₀ : IsCompact K₀ := isCompact_separated_timeMeshPaths hδ _
  let K := K₀ ∪ ⋃ N : Fin N₀, E N
  have hK : IsCompact K := hK₀.union (isCompact_iUnion fun _ =>
    (finite_integerGridPath_range hT _).isCompact)
  have hKmem : K ⊆ finiteMeshPaths T O := Set.union_subset (separatedMarkedMeshSet_subset δ)
    (Set.iUnion_subset fun _ => integerGridPath_range_subset_finiteMeshPaths hT _)
  refine ⟨K, hK, hKmem, fun N => ?_⟩
  let P := (A N).pathLaw (x N)
  let f := integerGridPath (step N) hT ∘ v N
  have hf : Measurable f := (measurable_integerGridPath (step N) hT).comp (hv N)
  change (P.map f) Kᶜ ≤ ζ
  rw [Measure.map_apply hf hK.isClosed.measurableSet.compl]
  by_cases hn : N < N₀
  · have he : f ⁻¹' Kᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro ω hω
      exact hω (Or.inr (Set.mem_iUnion.2 ⟨⟨N, hn⟩, ⟨v N ω, rfl⟩⟩))
    rw [he, measure_empty]
    exact hζ.le
  · obtain ⟨hsN, hrareN, hsmallN⟩ := hN₀ N (le_of_not_gt hn)
    let bad := gridTransitionSpacingFailure (J N) T (step N) δ
    have hsub : ∀ᵐ ω ∂P, ω ∈ f ⁻¹' Kᶜ → ω ∈ bad := by
      filter_upwards [hmono N, hmark N] with ω hm hJ ho
      by_contra hg
      exact ho (Or.inl (integerGridPath_mem_separatedMarkedMeshSet hsN hT hδ hδT
        (J N) ω (v N ω) hm hJ hg))
    have hbound : P.real bad ≤ (b : ℝ) := by
      have hp := (A N).pathLaw_real_gridTransitionSpacingFailure_clock_le (x N)
        (J N) B hB.le hT.le hsN hδ.le hrareN
      exact hp.trans ((add_le_add hMδ hsmallN.le).trans_eq (by ring))
    have hbad : P bad ≤ ζ := by
      have he := ENNReal.ofReal_le_ofReal hbound
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
      exact he.trans (by simpa using hbζ.le)
    exact (measure_mono_ae hsub).trans hbad

end Rhone.MarkovChain.FinChain
