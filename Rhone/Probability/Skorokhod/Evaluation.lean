/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.External.RandomTrees.Skorokhod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Borel evaluation on compact Skorokhod spaces with discrete states -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

private theorem tendsto_aligned_value {T : ℝ} {S ι : Type*} [MetricSpace S]
    {l : Filter ι} {u : ι → D T S} {f : D T S} {σ : ι → TimeChange T}
    (h : Tendsto (fun i => ⨆ t, dist (u i (σ i t)) (f t)) l (𝓝 0))
    (s : Set.Icc (0 : ℝ) T) :
    Tendsto (fun i => u i (σ i s)) l (𝓝 (f s)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have hb : BddAbove (Set.range fun t => dist (u i (σ i t)) (f t)) := by
    simpa only [dist_comm] using bddAbove_range_dist f (u i) (σ i)
  exact le_ciSup hb s

private theorem tendsto_aligned_time {T : ℝ} {ι : Type*} {l : Filter ι}
    {σ : ι → TimeChange T}
    (h : Tendsto (fun i => ⨆ t, |((σ i t : ℝ)) - t|) l (𝓝 0))
    (s : Set.Icc (0 : ℝ) T) :
    Tendsto (fun i => (σ i s : ℝ)) l (𝓝 (s : ℝ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) h
  have hT : 0 ≤ T := s.property.1.trans s.property.2
  have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T => |((σ i t : ℝ)) - t|) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact TimeChange.abs_sub_le (σ i) hT t
  exact le_ciSup hb s

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_skorokhod_eval_top {T : ℝ} {S : Type*} [MetricSpace S] (hT : 0 ≤ T) :
    Continuous (fun f : D T S => f ⟨T, hT, le_rfl⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, _, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T S → D T S) (𝓝 f) (𝓝 f))
  simpa only [ContinuousAt, TimeChange.apply_top _ hT, id_eq] using
    tendsto_aligned_value hv ⟨T, hT, le_rfl⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isOpen_skorokhod_occurs {T : ℝ} {S : Type*} [MetricSpace S] [DiscreteTopology S]
    (a b : ℝ) (x : S) :
    IsOpen {f : D T S | ∃ s : Set.Icc (0 : ℝ) T, a < (s : ℝ) ∧ (s : ℝ) < b ∧ f s = x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  obtain ⟨s, ha, hb, hx⟩ := hf
  obtain ⟨σ, ht, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T S → D T S) (𝓝 f) (𝓝 f))
  have htime := tendsto_aligned_time ht s
  have hval := tendsto_aligned_value hv s
  rw [nhds_discrete S, tendsto_pure] at hval
  filter_upwards [htime.eventually_const_lt ha, htime.eventually_lt_const hb, hval]
    with g hga hgb hg
  exact ⟨σ g s, hga, hgb, hg.trans hx⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_skorokhod_right_eq_on_interval {T : ℝ} {S : Type*} [MetricSpace S]
    [DiscreteTopology S]
    (f : D T S) (t : Set.Icc (0 : ℝ) T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : Set.Icc (0 : ℝ) T,
      (t : ℝ) < (s : ℝ) → (s : ℝ) < (t : ℝ) + ε → f s = f t := by
  have hf := (External.RandomTrees.Skorokhod.isCadlag f).isRightContinuous t
  change Tendsto (fun s : Set.Icc (0 : ℝ) T => f s) (𝓝[>] t) (𝓝 (f t)) at hf
  rw [nhds_discrete S, tendsto_pure] at hf
  have hm : {s : Set.Icc (0 : ℝ) T | f s = f t} ∈ 𝓝[Set.Ioi t] t := hf
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.mp hm
  refine ⟨ε, hε, fun s hlo hhi => hs ⟨?_, hlo⟩⟩
  change dist s t < ε
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hlo)]
  linarith

private theorem eval_eq_iInter_occurs {T : ℝ} {S : Type*} [MetricSpace S] [DiscreteTopology S]
    (t : Set.Icc (0 : ℝ) T) (ht : (t : ℝ) < T) (x : S) :
    {f : D T S | f t = x} =
      ⋂ n : ℕ, {f : D T S | ∃ s : Set.Icc (0 : ℝ) T,
        (t : ℝ) < (s : ℝ) ∧ (s : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) ∧ f s = x} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  obtain ⟨ε, hε, hconst⟩ := exists_skorokhod_right_eq_on_interval f t
  constructor
  · intro hx n
    let δ := min ε (min (T - (t : ℝ)) (1 / ((n : ℝ) + 1)))
    have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr ht) (by positivity))
    have hδε : δ ≤ ε := min_le_left _ _
    have hδT : δ ≤ T - (t : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hδn : δ ≤ 1 / ((n : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    let s : Set.Icc (0 : ℝ) T :=
      ⟨(t : ℝ) + δ / 2, by constructor <;> linarith [t.property.1]⟩
    have hs1 : (t : ℝ) < (s : ℝ) := by dsimp [s]; linarith
    have hs2 : (s : ℝ) < (t : ℝ) + ε := by dsimp [s]; linarith
    refine ⟨s, hs1, ?_, (hconst s hs1 hs2).trans hx⟩
    dsimp [s]
    linarith
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hlo, hhi, hx⟩ := h n
    have hs : (s : ℝ) < (t : ℝ) + ε := by linarith
    exact (hconst s hlo hs).symm.trans hx

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_skorokhod_eval_discrete {T : ℝ} {S : Type*} [MetricSpace S]
    [Countable S] [DiscreteTopology S] [MeasurableSpace S]
    [MeasurableSpace (D T S)] [OpensMeasurableSpace (D T S)]
    (t : Set.Icc (0 : ℝ) T) : Measurable (fun f : D T S => f t) := by
  apply measurable_to_countable'
  intro x
  change MeasurableSet {f : D T S | f t = x}
  rcases t.property.2.lt_or_eq with ht | ht
  · rw [eval_eq_iInter_occurs t ht x]
    exact MeasurableSet.iInter fun n => (isOpen_skorokhod_occurs _ _ x).measurableSet
  · have hT : 0 ≤ T := t.property.1.trans t.property.2
    have htop : t = ⟨T, hT, le_rfl⟩ := Subtype.ext ht
    rw [htop]
    exact ((isOpen_discrete ({x} : Set S)).preimage
      (continuous_skorokhod_eval_top hT)).measurableSet

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_skorokhod_eval_finite {T : ℝ} {S : Type*} [MetricSpace S] [Finite S]
    [MeasurableSpace S] [MeasurableSpace (D T S)] [OpensMeasurableSpace (D T S)]
    (t : Set.Icc (0 : ℝ) T) : Measurable (fun f : D T S => f t) :=
  measurable_skorokhod_eval_discrete t

end Rhone.MarkovChain
