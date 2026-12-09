/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw
public import Rhone.Probability.Skorokhod.WindowRegularity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Finite-dimensional identification of tight compact-horizon laws -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory External.RandomTrees.Skorokhod
open scoped ENNReal

private theorem not_mem_frontier_preimage_singleton_of_continuousAt {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y] {e : X → Y} {x : X}
    (h : ContinuousAt e x) (z : Y) : x ∉ frontier (e ⁻¹' {z}) := by
  have hnear : ∀ᶠ y in 𝓝 x, e y = e x := by
    have ht := h.tendsto
    rw [nhds_discrete Y, tendsto_pure] at ht
    exact ht
  rw [frontier_eq_inter_compl_interior]
  rintro ⟨h₀, h₁⟩
  by_cases hx : e x = z
  · exact h₀ (mem_interior_iff_mem_nhds.2 (hnear.mono fun _ he => he.trans hx))
  · exact h₁ (mem_interior_iff_mem_nhds.2 (hnear.mono fun _ he hz => hx (he.symm.trans hz)))

private theorem limit_ae_finiteMeshPaths {T : ℝ} {S : Type*} [MetricSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    {ι : Type*} {L : Filter ι} [L.NeBot]
    {μ : ι → ProbabilityMeasure (D T S)} {ν : ProbabilityMeasure (D T S)}
    (h : Tendsto μ L (𝓝 ν))
    (hmesh : ∀ ζ : ℝ≥0∞, 0 < ζ → ∃ K : Set (D T S),
      IsCompact K ∧ K ⊆ finiteMeshPaths T S ∧ ∀ᶠ i in L, (μ i : Measure (D T S)) Kᶜ ≤ ζ) :
    ∀ᵐ f ∂(ν : Measure (D T S)), f ∈ finiteMeshPaths T S := by
  rw [ae_iff]
  apply le_antisymm _ zero_le
  by_contra! hn
  obtain ⟨ζ, hζ, hbound⟩ := exists_between hn
  obtain ⟨K, hK, hsub, hμ⟩ := hmesh ζ hζ
  have hν : (ν : Measure (D T S)) Kᶜ ≤ ζ := by
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hK.isClosed.isOpen_compl).trans
    exact liminf_le_of_le ⟨⊥, Eventually.of_forall fun _ => bot_le⟩ (fun _ ha =>
      let ⟨_, h₁, h₂⟩ := (ha.and hμ).exists
      h₁.trans h₂)
  exact (not_le_of_gt hbound) ((measure_mono (Set.compl_subset_compl.2 hsub)).trans hν)

variable {T : ℝ} {S : Type*} [MetricSpace S] [Finite S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

theorem tendsto_skorokhod_probabilityMeasure_of_tight_fdd (hT : 0 ≤ T)
    (μ : ℕ → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (htight : IsTightMeasureSet (Set.range fun i => (μ i : Measure (D T S))))
    (hmesh : ∀ ζ : ℝ≥0∞, 0 < ζ → ∃ K : Set (D T S),
      IsCompact K ∧ K ⊆ finiteMeshPaths T S ∧ ∀ᶠ i in atTop, (μ i : Measure (D T S)) Kᶜ ≤ ζ)
    (hν : ∀ᵐ f ∂(ν : Measure (D T S)), f ∈ finiteMeshPaths T S)
    (hwindow : ∀ t : ℝ, 0 < t → t < T → ∀ ζ : ℝ≥0∞, 0 < ζ →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ i in atTop, (μ i : Measure (D T S)) (pathOscillatesOn (t - δ) (t + δ)) ≤ ζ)
    (hFDD : ∀ (I : Finset (SkorokhodEvalIndex T)) (z : I → S), Tendsto
      (fun n => (μ n : Measure (D T S)).real
        {f | ∀ i : I, f (skorokhodEvalTime hT i.val) = z i}) atTop
      (𝓝 ((ν : Measure (D T S)).real {f | ∀ i : I, f (skorokhodEvalTime hT i.val) = z i}))) :
    Tendsto μ atTop (𝓝 ν) := by
  let K := closure (Set.range μ)
  have hset : {((m : ProbabilityMeasure (D T S)) : Measure (D T S)) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure (D T S))) := by
    ext m
    exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
      by rintro ⟨i, rfl⟩; exact ⟨μ i, ⟨i, rfl⟩, rfl⟩⟩
  have hK : IsCompact K := isCompact_closure_of_isTightMeasureSet (hset.symm ▸ htight)
  apply hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun i => subset_closure (Set.mem_range_self i))
  intro ν₀ _ hc
  let L := atTop ⊓ comap μ (𝓝 ν₀)
  let : L.NeBot := neBot_inf_comap_iff_map.2 (by
    rw [inf_comm]
    exact hc)
  have hL : L ≤ atTop := inf_le_left
  have hν₀ : Tendsto μ L (𝓝 ν₀) := tendsto_iff_comap.2 inf_le_right
  have hν₀Mesh := limit_ae_finiteMeshPaths hν₀ (fun ζ hζ => by
    obtain ⟨K, hK, hK', hmass⟩ := hmesh ζ hζ
    exact ⟨K, hK, hK', hmass.filter_mono hL⟩)
  apply Subtype.ext
  change (ν₀ : Measure (D T S)) = (ν : Measure (D T S))
  refine measure_eq_of_skorokhodEvalMarginals (μ := (ν₀ : Measure (D T S)))
    (ν := (ν : Measure (D T S))) hT hν₀Mesh hν ?_
  intro I
  let E (f : D T S) (i : I) : S := f (skorokhodEvalTime hT i.val)
  have hE : Measurable E := Measurable.of_eval fun i => measurable_skorokhod_eval_finite _
  have hcont (i : I) : ∀ᵐ f ∂(ν₀ : Measure (D T S)),
      ContinuousAt (fun g => g (skorokhodEvalTime hT i.val)) f := by
    refine ae_continuousAt_skorokhod_eval_of_oscillation_bound hν₀ _ fun ha hb ζ hζ => ?_
    obtain ⟨δ, hδ, hw⟩ := hwindow _ ha hb ζ hζ
    exact ⟨δ, hδ, hw.filter_mono hL⟩
  have hae : ∀ᵐ f ∂(ν₀ : Measure (D T S)), ContinuousAt E f := by
    filter_upwards [ae_all_iff.2 hcont] with f hf
    exact continuousAt_pi.2 hf
  apply Measure.ext_of_singleton
  intro z
  let B := E ⁻¹' ({z} : Set (I → S))
  have hnull : (ν₀ : Measure (D T S)) (frontier B) = 0 := by
    simpa only [B, not_not, Set.ofPred_mem_eq] using
      ae_iff.1 (hae.mono fun _ hf => not_mem_frontier_preimage_singleton_of_continuousAt hf z)
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν₀ hnull
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (ν₀ : Measure (D T S)) B)).comp hmass
  have hr' := (hFDD I z).mono_left hL
  have heq : B = {f | ∀ i : I, f (skorokhodEvalTime hT i.val) = z i} := by
    ext f
    simp [B, E, funext_iff]
  change Tendsto (fun n => (μ n : Measure (D T S)).real B) L
    (𝓝 ((ν₀ : Measure (D T S)).real B)) at hr
  rw [← heq] at hr'
  have hreal := tendsto_nhds_unique hr hr'
  rw [Measure.map_apply hE (measurableSet_singleton _),
    Measure.map_apply hE (measurableSet_singleton _)]
  change (ν₀ : Measure (D T S)) B = (ν : Measure (D T S)) B
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ν₀ : Measure (D T S)) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure (D T S)) B)]
  exact congrArg ENNReal.ofReal hreal

omit [Finite S] [MeasurableSpace S] [BorelSpace S] [BorelSpace (D T S)] in
theorem tendsto_skorokhodEvalMarginals_of_monotoneFDD
    {ι : Type*} {l : Filter ι} (hT : 0 ≤ T)
    (μ : ι → Measure (D T S)) (ν : Measure (D T S))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ y : Fin m → S,
      Tendsto (fun i => (μ i).real {f | ∀ j, f (t j) = y j}) l
        (𝓝 (ν.real {f | ∀ j, f (t j) = y j})))
    (I : Finset (SkorokhodEvalIndex T)) (z : I → S) :
    Tendsto (fun i => (μ i).real {f | ∀ j : I, f (skorokhodEvalTime hT j.val) = z j}) l
      (𝓝 (ν.real {f | ∀ j : I, f (skorokhodEvalTime hT j.val) = z j})) := by
  let e := (Fintype.equivFin I).symm
  let time (j : Fin (Fintype.card I)) := skorokhodEvalTime hT (e j).val
  let p := (Tuple.sort time).trans e
  have hmono : Monotone (fun j => skorokhodEvalTime hT (p j).val) := Tuple.monotone_sort time
  have hset : {f : D T S | ∀ j, f (skorokhodEvalTime hT (p j).val) = z (p j)} =
      {f | ∀ j : I, f (skorokhodEvalTime hT j.val) = z j} := by
    ext f
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := p.surjective i
      exact h j
    · exact fun h j => h (p j)
  have h := hfdd (fun j => skorokhodEvalTime hT (p j).val) hmono (fun j => z (p j))
  rwa [hset] at h

end Rhone.MarkovChain
