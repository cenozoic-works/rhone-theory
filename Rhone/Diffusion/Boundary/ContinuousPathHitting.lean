/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Instances.Rat

/-!
# Closed-target hitting events and dense path minima -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal

def wfHitsBy (c : ℝ) (T : ℝ≥0) : Set C(ℝ≥0, ℝ) :=
  {w | ∃ u : ℝ≥0, u ≤ T ∧ w u = c}

def wfFirstOneBeforeZero : Set C(ℝ≥0, ℝ) :=
  {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0}

noncomputable def wfPathMinDist (c : ℝ) (T : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  sInf ((fun u : ℝ≥0 => |w u - c|) '' Set.Icc 0 T)

theorem continuous_wfPathMinDist (c : ℝ) (T : ℝ≥0) :
    Continuous (wfPathMinDist c T) := by
  exact isCompact_Icc.continuous_sInf ((continuous_eval.sub continuous_const).abs)

theorem wfPathMinDist_eq_zero_iff (c : ℝ) (T : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) :
    wfPathMinDist c T w = 0 ↔ w ∈ wfHitsBy c T := by
  have hc : Continuous (fun u : ℝ≥0 => |w u - c|) :=
    (w.continuous.sub continuous_const).abs
  have hne : (Icc (0 : ℝ≥0) T).Nonempty := ⟨0, bot_le, bot_le⟩
  have hK : IsCompact ((fun u : ℝ≥0 => |w u - c|) '' Icc 0 T) :=
    isCompact_Icc.image hc
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := isCompact_Icc.exists_sInf_image_eq hne hc.continuousOn
    refine ⟨u, hu.2, ?_⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (he.symm.trans h))
  · rintro ⟨u, hu, hw⟩
    apply le_antisymm
    · exact csInf_le hK.bddBelow ⟨u, ⟨bot_le, hu⟩, by simp [hw]⟩
    · exact le_csInf (hne.image _) (by rintro y ⟨v, hv, rfl⟩; exact abs_nonneg _)

theorem isClosed_wfHitsBy (c : ℝ) (T : ℝ≥0) :
    IsClosed (wfHitsBy c T) := by
  have he : wfHitsBy c T = {w | wfPathMinDist c T w = 0} :=
    Set.ext fun w => (wfPathMinDist_eq_zero_iff c T w).symm
  rw [he]
  exact isClosed_eq (continuous_wfPathMinDist c T) continuous_const

theorem measurableSet_wfFirstOneBeforeZero :
    MeasurableSet wfFirstOneBeforeZero := by
  have he : wfFirstOneBeforeZero = ⋃ q : ℚ,
      wfHitsBy 1 (Real.toNNReal (q : ℝ)) \ wfHitsBy 0 (Real.toNNReal (q : ℝ)) := by
    ext w
    constructor
    · rintro ⟨t, ht, hno⟩
      have hs : {u : ℝ≥0 | w u ≠ 0} ∈ 𝓝 t :=
        (isOpen_ne.preimage w.continuous).mem_nhds (by simp [ht])
      obtain ⟨b, htb, hb⟩ := exists_Ico_subset_of_mem_nhds hs (exists_gt t)
      obtain ⟨q, _, htq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn t b).1 htb
      refine mem_iUnion.2 ⟨q, ⟨t, htq.le, ht⟩, ?_⟩
      rintro ⟨u, hu, hw⟩
      by_cases hut : u ≤ t
      · exact hno u hut hw
      · exact hb ⟨(lt_of_not_ge hut).le, hu.trans_lt hqb⟩ hw
    · intro hw
      obtain ⟨q, hq⟩ := mem_iUnion.1 hw
      rcases hq with ⟨⟨t, ht, hw⟩, hno⟩
      exact ⟨t, hw, fun u hu hz => hno ⟨u, hu.trans ht, hz⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    (isClosed_wfHitsBy 1 (Real.toNNReal (q : ℝ))).measurableSet.diff
      (isClosed_wfHitsBy 0 (Real.toNNReal (q : ℝ))).measurableSet

noncomputable def wfDensePrefixMin {T : ℝ≥0}
    (r : ℕ → Set.Icc (0 : ℝ≥0) T) (f : ℝ≥0 → ℝ) (N : ℕ) : ℝ :=
  sInf (Set.range (fun j : Fin (N + 1) => f (r j.val)))

theorem tendsto_wfDensePrefixMin
    (T : ℝ≥0) (r : ℕ → Set.Icc (0 : ℝ≥0) T)
    (hr : DenseRange r) (f : ℝ≥0 → ℝ) (hf : Continuous f) :
    Tendsto (fun N => wfDensePrefixMin r f N) atTop
      (𝓝 (sInf (f '' Set.Icc 0 T))) := by
  have hne : (Icc (0 : ℝ≥0) T).Nonempty := ⟨0, bot_le, bot_le⟩
  have hb : BddBelow (f '' Icc (0 : ℝ≥0) T) := (isCompact_Icc.image hf).bddBelow
  have hlo : ∀ N : ℕ, sInf (f '' Icc (0 : ℝ≥0) T) ≤ wfDensePrefixMin r f N := by
    intro N
    apply le_csInf (Set.range_nonempty _)
    rintro y ⟨j, rfl⟩
    exact csInf_le hb ⟨r j.val, (r j.val).property, rfl⟩
  obtain ⟨z, hz, he⟩ := isCompact_Icc.exists_sInf_image_eq hne hf.continuousOn
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun N => ha.trans_le (hlo N)
  · intro a ha
    let U : Set (Icc (0 : ℝ≥0) T) := {u | f u < a}
    have hU : IsOpen U := isOpen_lt (hf.comp continuous_subtype_val) continuous_const
    have hUne : U.Nonempty := by
      refine ⟨⟨z, hz⟩, ?_⟩
      change f z < a
      rw [← he]
      exact ha
    obtain ⟨j, hj⟩ := hr.exists_mem_open hU hUne
    change f (r j) < a at hj
    filter_upwards [eventually_ge_atTop j] with N hN
    have hbN : BddBelow (Set.range (fun k : Fin (N + 1) => f (r k.val))) :=
      (Set.finite_range _).bddBelow
    exact (csInf_le hbN ⟨⟨j, Nat.lt_succ_of_le hN⟩, rfl⟩).trans_lt hj

end Rhone.Diffusion
