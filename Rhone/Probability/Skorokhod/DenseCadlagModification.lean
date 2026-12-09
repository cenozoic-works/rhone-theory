/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.DenseOrderedCrossing
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Measurable regularization from dense ordered upcrossings -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Filter Topology Set

variable {X Ω : Type*} [PseudoMetricSpace X] [LinearOrder X] [OrderTopology X]
  [DenselyOrdered X] [NoMaxOrder X] [MeasurableSpace Ω]

noncomputable def denseRightLimit (d : X → ℕ → X) (f : Ω → X → ℝ)
    (ω : Ω) (t : X) : ℝ :=
  limsup (fun n => f ω (d t n)) atTop

omit [PseudoMetricSpace X] [LinearOrder X] [OrderTopology X] [DenselyOrdered X] [NoMaxOrder X] in
theorem measurable_denseRightLimit (d : X → ℕ → X) (f : Ω → X → ℝ)
    (hf : ∀ t, Measurable fun ω => f ω t) :
    Measurable (denseRightLimit d f) :=
  Measurable.of_eval fun t => Measurable.limsup fun n => hf (d t n)

omit [OrderTopology X] [DenselyOrdered X] [NoMaxOrder X] [MeasurableSpace Ω] in
theorem denseRightLimit_agrees_with_right_limits {D : Set X}
    (d : X → ℕ → X) (f : Ω → X → ℝ)
    (hd : ∀ t, Tendsto (d t) atTop (𝓝[Set.Ioi t ∩ D] t))
    (ω : Ω) (g : X → ℝ)
    (hg : ∀ t, Tendsto (f ω) (𝓝[Set.Ioi t ∩ D] t) (𝓝 (g t))) :
    denseRightLimit d f ω = g := by
  funext t
  exact ((hg t).comp (hd t)).limsup_eq

theorem ae_isCadlag_denseRightLimit {D : Set X} (hD : Dense D)
    (d : X → ℕ → X) (f : Ω → X → ℝ) (μ : Measure Ω)
    (hd : ∀ t, Tendsto (d t) atTop (𝓝[Set.Ioi t ∩ D] t))
    (h : ∀ᵐ ω ∂μ, (∀ t ∈ D, f ω t ∈ Set.Icc 0 1) ∧
      ∀ a b : ℚ, a < b → ∃ n,
        ∀ w, OrderedUpcrossings (f ω) D (a : ℝ) (b : ℝ) w → w.length < n) :
    ∀ᵐ ω ∂μ, IsCadlag (denseRightLimit d f ω) := by
  filter_upwards [h] with ω hω
  obtain ⟨g, hg, hgRight⟩ := exists_cadlag_of_bounded_orderedUpcrossings hD hω.1 hω.2
  rwa [denseRightLimit_agrees_with_right_limits d f hd ω g hgRight]

theorem ae_eq_denseRightLimit_of_tendstoInMeasure {D : Set X} (hD : Dense D)
    (d : X → ℕ → X) (f : Ω → X → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hf : ∀ t, Measurable fun ω => f ω t)
    (hd : ∀ t, Tendsto (d t) atTop (𝓝[Set.Ioi t ∩ D] t))
    (h : ∀ᵐ ω ∂μ, (∀ t ∈ D, f ω t ∈ Set.Icc 0 1) ∧
      ∀ a b : ℚ, a < b → ∃ n,
        ∀ w, OrderedUpcrossings (f ω) D (a : ℝ) (b : ℝ) w → w.length < n)
    (t : X)
    (hT : TendstoInMeasure μ (fun n ω => f ω (d t n)) atTop (fun ω => f ω t)) :
    (fun ω => denseRightLimit d f ω t) =ᵐ[μ] (fun ω => f ω t) := by
  have hAe : ∀ᵐ ω ∂μ, Tendsto (fun n => f ω (d t n)) atTop (𝓝 (denseRightLimit d f ω t)) := by
    filter_upwards [h] with ω hω
    obtain ⟨g, _, hgRight⟩ := exists_cadlag_of_bounded_orderedUpcrossings hD hω.1 hω.2
    rw [denseRightLimit_agrees_with_right_limits d f hd ω g hgRight]
    exact (hgRight t).comp (hd t)
  have hM := tendstoInMeasure_of_tendsto_ae
    (fun n => (hf (d t n)).aestronglyMeasurable) hAe
  exact tendstoInMeasure_ae_unique hM hT

end Rhone.Probability
