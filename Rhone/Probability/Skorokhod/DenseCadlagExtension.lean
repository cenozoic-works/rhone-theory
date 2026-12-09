/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Càdlàg extension from one-sided limits on a dense set -/

@[expose] public section

namespace Rhone.Probability

open Filter Topology Set Metric

variable {X Y : Type*} [PseudoMetricSpace X] [LinearOrder X] [OrderTopology X]
  [DenselyOrdered X] [NoMaxOrder X] [PseudoMetricSpace Y]

theorem tendsto_denseRightExtension {D : Set X} (hD : Dense D) {f g : X → Y}
    (hr : ∀ t, Tendsto f (𝓝[Set.Ioi t ∩ D] t) (𝓝 (g t)))
    {s : Set X} (hs : IsOpen s) {t : X} {v : Y}
    (hv : Tendsto f (𝓝[s ∩ D] t) (𝓝 v)) :
    Tendsto g (𝓝[s] t) (𝓝 v) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.tendsto_nhdsWithin_nhds.mp hv (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun u hu htu => ?_⟩
  obtain ⟨η, hη, hg⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hr u) (ε / 2) (by positivity)
  let O := Metric.ball u η ∩ (Metric.ball t δ ∩ s)
  have hO : IsOpen O := Metric.isOpen_ball.inter (Metric.isOpen_ball.inter hs)
  have huO : u ∈ O := ⟨Metric.mem_ball_self hη, htu, hu⟩
  have hlu : u ∈ closure (Set.Ioi u) := by
    rw [closure_Ioi]
    exact Set.self_mem_Ici
  have hne : (O ∩ Set.Ioi u).Nonempty := mem_closure_iff.mp hlu O hO huO
  obtain ⟨z, ⟨⟨hzη, hzδ, hzs⟩, hzu⟩, hzD⟩ :=
    dense_iff_inter_open.mp hD (O ∩ Set.Ioi u) (hO.inter isOpen_Ioi) hne
  have hl := hf ⟨hzs, hzD⟩ hzδ
  have hh := hg ⟨hzu, hzD⟩ hzη
  calc
    dist (g u) v ≤ dist (g u) (f z) + dist (f z) v := dist_triangle _ _ _
    _ < ε := by
      rw [dist_comm (g u) (f z), ← add_halves ε]
      exact add_lt_add hh hl

theorem isCadlag_denseRightExtension {D : Set X} (hD : Dense D) {f g : X → Y}
    (hr : ∀ t, Tendsto f (𝓝[Set.Ioi t ∩ D] t) (𝓝 (g t)))
    (hl : ∀ t, ∃ l, Tendsto f (𝓝[Set.Iio t ∩ D] t) (𝓝 l)) :
    IsCadlag g := by
  constructor
  · exact fun t => tendsto_denseRightExtension hD hr isOpen_Ioi (hr t)
  · intro t
    obtain ⟨l, hl⟩ := hl t
    exact ⟨l, tendsto_denseRightExtension hD hr isOpen_Iio hl⟩

end Rhone.Probability
