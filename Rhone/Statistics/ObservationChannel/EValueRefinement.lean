/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ObservationChannel.MeasureChannel
public import Rhone.Statistics.ObservationChannel.MechanismPruning

/-! # E-values under refinement of an observation channel -/

@[expose] public section

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace Rhone.Statistics.ObservationChannel

open Rhone.Statistics.EValues

noncomputable def pullbackMeasureEValue {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (κ : Kernel Ω₁ Ω₂) (e : Ω₂ → ℝ≥0∞) (x : Ω₁) : ℝ≥0∞ :=
  ∫⁻ y, e y ∂(κ x)

theorem lintegral_pullbackMeasureEValue_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ]
    {e : Ω₂ → ℝ≥0∞} (he : Measurable e) :
    ∫⁻ x, pullbackMeasureEValue κ e x ∂μ = ∫⁻ y, e y ∂(κ ∘ₘ μ) := by
  unfold pullbackMeasureEValue
  exact (Measure.lintegral_bind (Kernel.aemeasurable κ) he.aemeasurable).symm

theorem measureChannel_refinement_preserves_evalue_and_shrinks_fibers
    {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂}
    (href : MeasureRefines Φ₁ Φ₂) (e₂ : M → Ω₂ → ℝ≥0∞)
    (he_meas : ∀ m, Measurable (e₂ m))
    (he_valid : ∀ m, ∫⁻ y, e₂ m y ∂(Φ₂.law m) ≤ 1) :
    (∀ m, MeasureFiber Φ₁ m ⊆ MeasureFiber Φ₂ m) ∧
      ∃ e₁ : M → Ω₁ → ℝ≥0∞,
        (∀ m, Measurable (e₁ m)) ∧
        (∀ m, ∫⁻ x, e₁ m x ∂(Φ₁.law m) ≤ 1) := by
  obtain ⟨κ, hκ, hcomp⟩ := href
  refine ⟨measureRefines_fiber_subset ⟨κ, hκ, hcomp⟩,
    fun m => pullbackMeasureEValue κ (e₂ m), ?_, ?_⟩
  · intro m
    exact (he_meas m).lintegral_kernel
  · intro m
    rw [lintegral_pullbackMeasureEValue_eq (Φ₁.law m) κ (he_meas m), hcomp m]
    exact he_valid m

theorem measure_structural_nonidentifiability_bounds_exclusion
    {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) {H₁ : Set M} {m₀ m₁ : M}
    (hm₁ : m₁ ∈ H₁) (heq : Φ.law m₀ = Φ.law m₁)
    (E : M → Ω → ℝ) {α : ℝ} (hα : 0 < α)
    (hE_meas : Measurable (E m₁))
    (hE_valid : ∫⁻ x, ENNReal.ofReal (E m₁ x) ∂(Φ.law m₁) ≤ 1) :
    SharesChannelFiber Φ.law H₁ m₀ ∧
      (Φ.law m₀).real {x | StratumExcluded H₁ E α x} ≤ α := by
  refine ⟨⟨m₁, hm₁, heq.symm⟩, ?_⟩
  rw [heq]
  have hsub : {x | StratumExcluded H₁ E α x} ⊆
      {x | ENNReal.ofReal (1 / α) ≤ ENNReal.ofReal (E m₁ x)} :=
    fun x hx => ENNReal.ofReal_le_ofReal (hx m₁ hm₁)
  have hmono : (Φ.law m₁) {x | StratumExcluded H₁ E α x} ≤
      (Φ.law m₁) {x | ENNReal.ofReal (1 / α) ≤ ENNReal.ofReal (E m₁ x)} :=
    measure_mono hsub
  have hc_pos : ENNReal.ofReal (1 / α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα)).ne'
  have hmarkov :
      (Φ.law m₁) {x | ENNReal.ofReal (1 / α) ≤ ENNReal.ofReal (E m₁ x)} ≤
        (∫⁻ x, ENNReal.ofReal (E m₁ x) ∂(Φ.law m₁)) / ENNReal.ofReal (1 / α) := by
    have hmul := mul_meas_ge_le_lintegral₀ (μ := Φ.law m₁)
      (hE_meas.ennreal_ofReal.aemeasurable) (ENNReal.ofReal (1 / α))
    exact (ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl ENNReal.ofReal_ne_top)).2
      (by simpa [mul_comm] using hmul)
  have hle_enn : (Φ.law m₁) {x | StratumExcluded H₁ E α x} ≤ ENNReal.ofReal α := by
    calc
      (Φ.law m₁) {x | StratumExcluded H₁ E α x}
          ≤ (∫⁻ x, ENNReal.ofReal (E m₁ x) ∂(Φ.law m₁)) / ENNReal.ofReal (1 / α) :=
            hmono.trans hmarkov
      _ ≤ 1 / ENNReal.ofReal (1 / α) := ENNReal.div_le_div_right hE_valid _
      _ = ENNReal.ofReal α := by
            rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hα, inv_inv]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal hα.le] at hreal

end Rhone.Statistics.ObservationChannel
