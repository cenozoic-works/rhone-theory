/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualCompactPath

/-! # The nonexplosive degree trajectory with an absorbing cemetery -/

public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped NNReal

noncomputable def wfKilledIntegerHorizon (k : ℕ) : ℝ := (k : ℝ) + 1

theorem wfKilledIntegerHorizon_pos (k : ℕ) : 0 < wfKilledIntegerHorizon k := by
  unfold wfKilledIntegerHorizon
  positivity

abbrev KilledIntegerPaths := (k : ℕ) → D (wfKilledIntegerHorizon k) (Option ℕ)

def CoherentKilledIntegerPaths (p : KilledIntegerPaths) : Prop :=
  ∀ (i j : ℕ) (t : ℝ≥0) (hi : (t : ℝ) ≤ wfKilledIntegerHorizon i)
    (hj : (t : ℝ) ≤ wfKilledIntegerHorizon j),
    p i ⟨t, t.property, hi⟩ = p j ⟨t, t.property, hj⟩

private noncomputable def timeHorizon (t : ℝ≥0) : ℕ := ⌈(t : ℝ)⌉₊

private theorem time_lt_timeHorizon (t : ℝ≥0) : (t : ℝ) < wfKilledIntegerHorizon (timeHorizon t) :=
  (Nat.le_ceil (t : ℝ)).trans_lt (by
    unfold wfKilledIntegerHorizon timeHorizon
    linarith)

@[instance_reducible]
private noncomputable def glueKilledPath (p : KilledIntegerPaths) (t : ℝ≥0) : Option ℕ :=
  p (timeHorizon t) ⟨t, t.property, (time_lt_timeHorizon t).le⟩

private theorem glueKilledPath_eq {p : KilledIntegerPaths}
    (hp : CoherentKilledIntegerPaths p) (h : ℕ) (t : ℝ≥0)
    (ht : (t : ℝ) ≤ wfKilledIntegerHorizon h) :
    glueKilledPath p t = p h ⟨t, t.property, ht⟩ :=
  hp _ _ t (time_lt_timeHorizon t).le ht

private noncomputable def clipDualTime (h : ℕ) (t : ℝ≥0) :
    Set.Icc (0 : ℝ) (wfKilledIntegerHorizon h) :=
  ⟨min (t : ℝ) (wfKilledIntegerHorizon h), le_min t.property (wfKilledIntegerHorizon_pos h).le,
    min_le_right _ _⟩

private theorem continuous_clipDualTime (h : ℕ) : Continuous (clipDualTime h) :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

private theorem clipDualTime_of_le {h : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ wfKilledIntegerHorizon h) :
    clipDualTime h t = ⟨t, t.property, ht⟩ := Subtype.ext (min_eq_left ht)

private theorem glueKilledPath_cadlag {p : KilledIntegerPaths}
    (hp : CoherentKilledIntegerPaths p) : IsCadlag (glueKilledPath p) := by
  constructor
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < wfKilledIntegerHorizon h := time_lt_timeHorizon t
    have hn : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ) < wfKilledIntegerHorizon h :=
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
    rw [clipDualTime_of_le ht.le, ← glueKilledPath_eq hp h t ht.le] at hlim
    apply hlim.congr'
    filter_upwards [hn] with s hst
    rw [Function.comp_apply, clipDualTime_of_le hst.le]
    exact (glueKilledPath_eq hp h s hst.le).symm
  · intro t
    let h := timeHorizon t
    have ht : (t : ℝ) < wfKilledIntegerHorizon h := time_lt_timeHorizon t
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
    have hst' : (s : ℝ) ≤ wfKilledIntegerHorizon h := (show (s : ℝ) < t from hst).le.trans ht.le
    rw [Function.comp_apply, clipDualTime_of_le hst', glueKilledPath_eq hp h s hst']

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (x : ℕ)

noncomputable def wfKilledTrajectory (w : DualClockStream) (t : ℝ≥0) : Option ℕ :=
  glueKilledPath (fun k => wfKilledCompactPath b a d hb ha hd x (wfKilledIntegerHorizon_pos k) w) t

theorem ae_wfKilledTrajectory_cadlag :
    ∀ᵐ w ∂jumpClockMeasure, IsCadlag (wfKilledTrajectory b a d hb ha hd x w) := by
  have hObs (k : ℕ) := ae_wfKilledCompactPath_rawObservation b a d hb ha hd x
    (wfKilledIntegerHorizon_pos k)
  filter_upwards [ae_all_iff.mpr hObs, ae_wfDualClock_inputs] with w hW hw
  unfold wfKilledTrajectory
  apply glueKilledPath_cadlag
  intro i j t hi hj
  exact wfKilledRawObservation_unique b a d hb ha hd x w hw.2 (hW i ⟨t, t.property, hi⟩)
    (hW j ⟨t, t.property, hj⟩)

theorem ae_wfKilledTrajectory_compact_restriction {T : ℝ} (hT : 0 < T) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : Set.Icc (0 : ℝ) T,
      wfKilledTrajectory b a d hb ha hd x w ⟨t, t.property.1⟩ =
        wfKilledCompactPath b a d hb ha hd x hT w t := by
  have hObs (k : ℕ) := ae_wfKilledCompactPath_rawObservation b a d hb ha hd x
    (wfKilledIntegerHorizon_pos k)
  filter_upwards [ae_all_iff.mpr hObs, ae_wfKilledCompactPath_rawObservation b a d hb ha hd x hT,
    ae_wfDualClock_inputs] with w hW hCT hw
  intro t
  let u : ℝ≥0 := ⟨t, t.property.1⟩
  exact wfKilledRawObservation_unique b a d hb ha hd x w hw.2
    (hW (timeHorizon u) ⟨u, u.property, (time_lt_timeHorizon u).le⟩) (hCT t)

theorem ae_wfKilledTrajectory_rawObservation :
    ∀ᵐ w ∂jumpClockMeasure, ∀ t : ℝ≥0,
      wfKilledRawObservation b a d x w t (wfKilledTrajectory b a d hb ha hd x w t) := by
  have hObs (k : ℕ) := ae_wfKilledCompactPath_rawObservation b a d hb ha hd x
    (wfKilledIntegerHorizon_pos k)
  filter_upwards [ae_all_iff.mpr hObs] with w hW t
  exact hW (timeHorizon t) ⟨t, t.property, (time_lt_timeHorizon t).le⟩

end Rhone.Diffusion
