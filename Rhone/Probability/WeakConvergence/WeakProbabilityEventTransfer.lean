/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Transfer of weak convergence across path-event approximations -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open scoped ENNReal

theorem tendsto_probabilityMeasure_of_event_difference {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {L : Filter ι} [L.NeBot] [L.IsCountablyGenerated]
    {μ κ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ L (𝓝 ν))
    (hd : ∀ F : Set X, IsClosed F →
      Tendsto (fun i => |(κ i : Measure X).real F - (μ i : Measure X).real F|) L (𝓝 0)) :
    Tendsto κ L (𝓝 ν) := by
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  let m (i : ι) := (μ i : Measure X).real F
  let k (i : ι) := (κ i : Measure X).real F
  have hb : L.IsBoundedUnder (· ≤ ·) m := isBoundedUnder_of_eventually_le (a := 1)
    (Eventually.of_forall fun i => show m i ≤ 1 from measureReal_le_one)
  have hc : L.IsCoboundedUnder (· ≤ ·) m := .of_frequently_ge
    (a := 0) (Frequently.of_forall fun _ => measureReal_nonneg)
  have hck : L.IsCoboundedUnder (· ≤ ·) k := .of_frequently_ge
    (a := 0) (Frequently.of_forall fun _ => measureReal_nonneg)
  have hquiet : limsup m L ≤ (ν : Measure X).real F := by
    have h := ENNReal.toReal_mono (measure_ne_top (ν : Measure X) F)
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF)
    rw [ENNReal.toReal_limsup (Eventually.of_forall fun _ => measure_ne_top _ _) hb] at h
    exact h
  apply le_of_forall_pos_le_add
  intro e he
  have hnear : ∀ᶠ i in L, k i ≤ m i + e := by
    filter_upwards [(hd F hF).eventually_lt_const he] with i hi
    have h : k i - m i ≤ e := (le_abs_self _).trans hi.le
    linarith
  have hb' : L.IsBoundedUnder (· ≤ ·) (fun i => m i + e) :=
    isBoundedUnder_of_eventually_le (a := 1 + e)
      (Eventually.of_forall fun i => add_le_add (show m i ≤ 1 from measureReal_le_one) le_rfl)
  have h := limsup_le_limsup hnear hck hb'
  rw [limsup_add_const L m e hb hc] at h
  exact h.trans (add_le_add hquiet le_rfl)

end Rhone.MarkovChain
