/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.BirthDeathCompactPath

/-! # The nonexplosive degree trajectory on all nonnegative times -/

public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped NNReal

noncomputable def wfDualIntegerHorizon (k : ℕ) : ℝ := (k : ℝ) + 1

theorem wfDualIntegerHorizon_pos (k : ℕ) : 0 < wfDualIntegerHorizon k := by
  unfold wfDualIntegerHorizon
  positivity

abbrev DualIntegerPaths := (k : ℕ) → D (wfDualIntegerHorizon k) ℕ

def CoherentDualIntegerPaths (p : DualIntegerPaths) : Prop :=
  ∀ (i j : ℕ) (t : ℝ≥0) (hi : (t : ℝ) ≤ wfDualIntegerHorizon i)
    (hj : (t : ℝ) ≤ wfDualIntegerHorizon j),
    p i ⟨t, t.property, hi⟩ = p j ⟨t, t.property, hj⟩

private noncomputable def timeHorizon (t : ℝ≥0) : ℕ := ⌈(t : ℝ)⌉₊

private theorem time_lt_timeHorizon (t : ℝ≥0) : (t : ℝ) < wfDualIntegerHorizon (timeHorizon t) :=
  (Nat.le_ceil (t : ℝ)).trans_lt (by
    unfold wfDualIntegerHorizon timeHorizon
    linarith)

@[instance_reducible]
private noncomputable def glueDualPath (p : DualIntegerPaths) (t : ℝ≥0) : ℕ :=
  p (timeHorizon t) ⟨t, t.property, (time_lt_timeHorizon t).le⟩

private theorem glueDualPath_eq {p : DualIntegerPaths}
    (hp : CoherentDualIntegerPaths p) (h : ℕ) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ wfDualIntegerHorizon h) :
    glueDualPath p t = p h ⟨t, t.property, ht⟩ :=
  hp _ _ t (time_lt_timeHorizon t).le ht

private noncomputable def clipDualTime (h : ℕ) (t : ℝ≥0) :
    Set.Icc (0 : ℝ) (wfDualIntegerHorizon h) :=
  ⟨min (t : ℝ) (wfDualIntegerHorizon h), le_min t.property (wfDualIntegerHorizon_pos h).le,
    min_le_right _ _⟩

private theorem continuous_clipDualTime (h : ℕ) : Continuous (clipDualTime h) :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

private theorem clipDualTime_of_le {h : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ wfDualIntegerHorizon h) :
    clipDualTime h t = ⟨t, t.property, ht⟩ := Subtype.ext (min_eq_left ht)

private theorem glueDualPath_cadlag {p : DualIntegerPaths}
    (hp : CoherentDualIntegerPaths p) : IsCadlag (glueDualPath p) := by
  constructor
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < wfDualIntegerHorizon h := time_lt_timeHorizon t
    have hn : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < wfDualIntegerHorizon h :=
      (NNReal.continuous_coe.continuousAt.tendsto.eventually_lt_const ht).filter_mono
        nhdsWithin_le_nhds
    have hs : Tendsto (clipDualTime h) (𝓝[>] t) (𝓝[>] clipDualTime h t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clipDualTime h).continuousWithinAt, ?_⟩
      filter_upwards [hn, (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)] with s hs hst
      rw [clipDualTime_of_le hs.le, clipDualTime_of_le ht.le]
      exact hst
    have hright : Tendsto (fun s => p h s) (𝓝[>] clipDualTime h t)
        (𝓝 (p h (clipDualTime h t))) :=
      (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag (p h)).isRightContinuous _
    have hlim := hright.comp hs
    rw [clipDualTime_of_le ht.le, ← glueDualPath_eq hp h t ht.le] at hlim
    apply hlim.congr'
    filter_upwards [hn] with s hst
    rw [Function.comp_apply, clipDualTime_of_le hst.le]
    exact (glueDualPath_eq hp h s hst.le).symm
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < wfDualIntegerHorizon h := time_lt_timeHorizon t
    have hs : Tendsto (clipDualTime h) (𝓝[<] t) (𝓝[<] clipDualTime h t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_clipDualTime h).continuousWithinAt, ?_⟩
      filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hst
      have hst' : (s : ℝ) < t := hst
      rw [clipDualTime_of_le (hst'.trans ht).le, clipDualTime_of_le ht.le]
      exact hst
    obtain ⟨x, hx⟩ := (Rhone.MarkovChain.External.RandomTrees.Skorokhod.isCadlag
      (p h)).tendsto_nhdsLT (clipDualTime h t)
    refine ⟨x, (hx.comp hs).congr' ?_⟩
    filter_upwards [(self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t)] with s hst
    have hst' : (s : ℝ) ≤ wfDualIntegerHorizon h := (show (s : ℝ) < t from hst).le.trans ht.le
    rw [Function.comp_apply, clipDualTime_of_le hst', glueDualPath_eq hp h s hst']

variable (b a : ℝ) (hb : 0 < b) (ha : 0 ≤ a) (x : ℕ)

noncomputable def wfDualTrajectory (w : DualClockStream) (t : ℝ≥0) : ℕ :=
  glueDualPath (fun k => wfDualCompactPath b a hb ha x (wfDualIntegerHorizon_pos k) w) t

theorem ae_wfDualTrajectory_cadlag :
    ∀ᵐ w ∂jumpClockMeasure, IsCadlag (wfDualTrajectory b a hb ha x w) := by
  have hObs (k : ℕ) := ae_wfDualCompactPath_rawObservation b a hb ha x
    (wfDualIntegerHorizon_pos k)
  filter_upwards [ae_all_iff.mpr hObs, ae_wfDualClock_inputs] with w hW hw
  unfold wfDualTrajectory
  apply glueDualPath_cadlag
  intro i j t hi hj
  exact wfDualRawObservation_unique b a hb ha x w hw.2 (hW i ⟨t, t.property, hi⟩)
    (hW j ⟨t, t.property, hj⟩)

theorem ae_wfDualTrajectory_compact_restriction {T : ℝ} (hT : 0 < T) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : Set.Icc (0 : ℝ) T,
      wfDualTrajectory b a hb ha x w ⟨t, t.property.1⟩ =
        wfDualCompactPath b a hb ha x hT w t := by
  have hObs (k : ℕ) := ae_wfDualCompactPath_rawObservation b a hb ha x
    (wfDualIntegerHorizon_pos k)
  filter_upwards [ae_all_iff.mpr hObs, ae_wfDualCompactPath_rawObservation b a hb ha x hT,
    ae_wfDualClock_inputs] with w hW hCT hw
  intro t
  let u : ℝ≥0 := ⟨t, t.property.1⟩
  exact wfDualRawObservation_unique b a hb ha x w hw.2
    (hW (timeHorizon u) ⟨u, u.property, (time_lt_timeHorizon u).le⟩) (hCT t)

theorem ae_wfDualTrajectory_rawObservation :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : ℝ≥0,
      wfDualRawObservation b a x w t (wfDualTrajectory b a hb ha x w t) := by
  have hObs (k : ℕ) := ae_wfDualCompactPath_rawObservation b a hb ha x
    (wfDualIntegerHorizon_pos k)
  filter_upwards [ae_all_iff.mpr hObs] with w hW t
  exact hW (timeHorizon t) ⟨t, t.property, (time_lt_timeHorizon t).le⟩

end Rhone.Diffusion
