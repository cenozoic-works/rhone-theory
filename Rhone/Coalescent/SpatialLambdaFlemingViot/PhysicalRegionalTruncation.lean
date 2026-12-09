/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalInfiniteRegional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform regional-generator convergence of finite intensity restrictions -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [SigmaFinite ν]

theorem norm_regionalEventGenerator_truncation_error
    (D : Set X) (hD : MeasurableSet D) (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (p : PhysicalProfile μ) (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    ‖physicalRegionalEventGenerator μ ν D p -
        physicalRegionalEventGenerator μ (ν.restrict E) D p‖ ≤
      ∫ e in Eᶜ, (regionalHitMass μ D e).toReal ∂ν := by
  have hI := integrable_physicalRegionalEventDrift μ ν D hD p R hR hhit
  have hB := integrable_toReal_of_lintegral_ne_top
    (measurable_regionalHitMass μ D).aemeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ D))
      (lintegral_regionalHitMass_le μ ν D R hhit))
  unfold physicalRegionalEventGenerator
  rw [← integral_add_compl hE hI, add_sub_cancel_left]
  exact norm_integral_le_of_norm_le hB.restrict
    (Eventually.of_forall (norm_physicalRegionalEventDrift_le μ D hD p))

theorem regionalEventGenerator_spanningSets_uniform
    (D : Set X) (hD : MeasurableSet D) (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : PhysicalProfile μ,
      ‖physicalRegionalEventGenerator μ ν D p -
        physicalRegionalEventGenerator μ (ν.restrict (spanningSets ν n)) D p‖ < ε := by
  let g : EventSpec X → ℝ := fun e ↦ (regionalHitMass μ D e).toReal
  have hg : Integrable g ν := integrable_toReal_of_lintegral_ne_top
    (measurable_regionalHitMass μ D).aemeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hR.ne (measure_ne_top μ D))
      (lintegral_regionalHitMass_le μ ν D R hhit))
  have hlim :
      Tendsto (fun n : ℕ ↦ ∫ e, (spanningSets ν n)ᶜ.indicator g e ∂ν) atTop (𝓝 0) := by
    suffices Tendsto (fun n : ℕ ↦ ∫ e, (spanningSets ν n)ᶜ.indicator g e ∂ν)
        atTop (𝓝 (∫ _ : EventSpec X, (0 : ℝ) ∂ν)) by simpa using this
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun n ↦ hg.aestronglyMeasurable.indicator
        (measurableSet_spanningSets ν n).compl
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun e ↦ ?_
      by_cases he : e ∈ (spanningSets ν n)ᶜ
      · rw [Set.indicator_of_mem he, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      · rw [Set.indicator_of_notMem he, norm_zero]
        exact ENNReal.toReal_nonneg
    · exact hg
    · refine Eventually.of_forall fun e ↦ ?_
      have hm : e ∈ ⋃ n : ℕ, spanningSets ν n := by rw [iUnion_spanningSets]; trivial
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hm
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have he : e ∉ (spanningSets ν n)ᶜ := by simpa using spanningSets_mono hn hN
      exact (Set.indicator_of_notMem he g).symm
  filter_upwards [hlim.eventually_lt_const hε] with n hn p
  refine (norm_regionalEventGenerator_truncation_error μ ν D hD R hR hhit p
    (spanningSets ν n) (measurableSet_spanningSets ν n)).trans_lt ?_
  rw [← integral_indicator (measurableSet_spanningSets ν n).compl]
  exact hn

end Rhone.Probability.SpatialLambda
