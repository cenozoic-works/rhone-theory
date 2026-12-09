/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.Evaluation
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Evaluation continuity from small-window oscillation bounds -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory External.RandomTrees.Skorokhod
open scoped ENNReal

variable {T : ℝ} {S : Type*} [MetricSpace S]

def pathOscillatesOn (l u : ℝ) : Set (D T S) :=
  {f | ∃ t s : Set.Icc (0 : ℝ) T, l < (t : ℝ) ∧ (t : ℝ) < u ∧
    l < (s : ℝ) ∧ (s : ℝ) < u ∧ f t ≠ f s}

theorem isOpen_pathOscillatesOn [DiscreteTopology S] (l u : ℝ) :
    IsOpen (pathOscillatesOn (T := T) (S := S) l u) := by
  have he : pathOscillatesOn (T := T) (S := S) l u =
      ⋃ x : S, ⋃ y : S, ⋃ (_ : x ≠ y),
        {f : D T S | ∃ t : Set.Icc (0 : ℝ) T, l < (t : ℝ) ∧ (t : ℝ) < u ∧ f t = x} ∩
          {f : D T S | ∃ t : Set.Icc (0 : ℝ) T, l < (t : ℝ) ∧ (t : ℝ) < u ∧ f t = y} := by
    ext f
    simp only [pathOscillatesOn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, s, ht₁, ht₂, hs₁, hs₂, hf⟩
      exact ⟨f t, f s, hf, ⟨t, ht₁, ht₂, rfl⟩, ⟨s, hs₁, hs₂, rfl⟩⟩
    · rintro ⟨x, y, hxy, ⟨t, ht₁, ht₂, hxt⟩, ⟨s, hs₁, hs₂, hys⟩⟩
      exact ⟨t, s, ht₁, ht₂, hs₁, hs₂, fun hf => hxy (hxt.symm.trans (hf.trans hys))⟩
  rw [he]
  exact isOpen_iUnion fun x => isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    (isOpen_skorokhod_occurs l u x).inter (isOpen_skorokhod_occurs l u y)

private theorem tendsto_eval_of_alignment {ι : Type*} {L : Filter ι} {g : ι → D T S}
    {f : D T S} {σ : ι → TimeChange T} (t : Set.Icc (0 : ℝ) T)
    (hv : Tendsto (fun i => ⨆ u, dist (g i (σ i u)) (f u)) L (𝓝 0))
    (he : ∀ᶠ i in L, f ((σ i).symm t) = f t) : Tendsto (fun i => g i t) L (𝓝 (f t)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [he] with i hi
  have h : BddAbove (Set.range fun u => dist (g i (σ i u)) (f u)) := by
    simpa only [dist_comm] using bddAbove_range_dist f (g i) (σ i)
  simpa only [OrderIso.apply_symm_apply, hi] using le_ciSup h ((σ i).symm t)

theorem continuousAt_skorokhod_eval_of_local_eq (f : D T S) (t : Set.Icc (0 : ℝ) T)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ u : Set.Icc (0 : ℝ) T, dist u t < δ → f u = f t) :
    ContinuousAt (fun g : D T S => g t) f := by
  obtain ⟨σ, hd, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T S → D T S) (𝓝 f) (𝓝 f))
  apply tendsto_eval_of_alignment t hv
  filter_upwards [hd.eventually_lt_const hδ] with g hg
  apply h
  have hT : 0 ≤ T := t.property.1.trans t.property.2
  have hb : BddAbove (Set.range fun u : Set.Icc (0 : ℝ) T => |(σ g u : ℝ) - u|) := by
    refine ⟨T, ?_⟩
    intro x hx
    obtain ⟨u, hu⟩ := hx
    rw [← hu]
    exact TimeChange.abs_sub_le (σ g) hT u
  have ht := (le_ciSup hb ((σ g).symm t)).trans_lt hg
  rw [OrderIso.apply_symm_apply] at ht
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact ht

theorem continuous_skorokhod_eval_zero (hT : 0 ≤ T) :
    Continuous (fun f : D T S => f ⟨0, le_rfl, hT⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, _, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T S → D T S) (𝓝 f) (𝓝 f))
  apply tendsto_eval_of_alignment ⟨0, le_rfl, hT⟩ hv
  exact Eventually.of_forall fun _ => congrArg f (TimeChange.apply_zero _ hT)

theorem ae_continuousAt_skorokhod_eval_of_oscillation_bound {ι : Type*} {L : Filter ι}
    [L.NeBot] [DiscreteTopology S] [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    {μ : ι → ProbabilityMeasure (D T S)} {ν : ProbabilityMeasure (D T S)}
    (ht : Tendsto μ L (𝓝 ν)) (t : Set.Icc (0 : ℝ) T)
    (hosc : 0 < (t : ℝ) → (t : ℝ) < T → ∀ ζ : ℝ≥0∞, 0 < ζ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in L, (μ i : Measure (D T S)) (pathOscillatesOn ((t : ℝ) - δ) ((t : ℝ) + δ)) ≤ ζ) :
    ∀ᵐ f ∂(ν : Measure (D T S)), ContinuousAt (fun g : D T S => g t) f := by
  have hT : 0 ≤ T := t.property.1.trans t.property.2
  by_cases h0 : (t : ℝ) = 0
  · have he : t = ⟨0, le_rfl, hT⟩ := Subtype.ext h0
    subst t
    exact Eventually.of_forall fun _ => (continuous_skorokhod_eval_zero hT).continuousAt
  by_cases h1 : (t : ℝ) = T
  · have he : t = ⟨T, hT, le_rfl⟩ := Subtype.ext h1
    subst t
    exact Eventually.of_forall fun _ => (continuous_skorokhod_eval_top hT).continuousAt
  rw [ae_iff]
  apply le_antisymm _ zero_le
  by_contra! hn
  obtain ⟨ζ, hζ, hbound⟩ := exists_between hn
  obtain ⟨δ, hδ, hμ⟩ := hosc (lt_of_le_of_ne t.property.1 (Ne.symm h0))
    (lt_of_le_of_ne t.property.2 h1) ζ hζ
  let U := pathOscillatesOn (T := T) (S := S) ((t : ℝ) - δ) ((t : ℝ) + δ)
  have hν : (ν : Measure (D T S)) U ≤ ζ := by
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
      (isOpen_pathOscillatesOn _ _)).trans
    exact liminf_le_of_le ⟨⊥, Eventually.of_forall fun _ => bot_le⟩ (fun _ ha =>
      let ⟨_, h₁, h₂⟩ := (ha.and hμ).exists
      h₁.trans h₂)
  have hsub : {f : D T S | ¬ ContinuousAt (fun g : D T S => g t) f} ⊆ U := by
    intro f hf
    by_contra hU
    apply hf
    apply continuousAt_skorokhod_eval_of_local_eq f t hδ
    intro u hu
    by_contra huv
    apply hU
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hu
    exact ⟨u, t, by linarith [hu.1], by linarith [hu.2], by linarith, by linarith, huv⟩
  exact (not_le_of_gt hbound) ((measure_mono hsub).trans hν)

end Rhone.MarkovChain
