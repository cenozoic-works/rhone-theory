/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Extending a conditional kernel identity from a determining class -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

theorem condExp_eq_kernel_of_determining
    {Ω X S J : Type*} {m m₀ : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace S]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → X} (hY : Measurable[m₀] Y) {Z : Ω → S} (hZ : Measurable[m] Z)
    (κ : Kernel S X) [IsMarkovKernel κ]
    (φ : J → X → ℝ) (hφ : ∀ j, Measurable (φ j))
    (hφb : ∀ j, ∃ B : ℝ, ∀ x, ‖φ j x‖ ≤ B)
    (hdet : ∀ (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      (∀ j, (∫ x, φ j x ∂μ₁) = ∫ x, φ j x ∂μ₂) → μ₁ = μ₂)
    (hcond : ∀ j, μ[(fun w => φ j (Y w)) | m] =ᵐ[μ]
      fun w => ∫ x, φ j x ∂κ (Z w))
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    μ[(fun w => f (Y w)) | m] =ᵐ[μ] fun w => ∫ x, f x ∂κ (Z w) := by
  let g (w : Ω) := ∫ x, f x ∂κ (Z w)
  have hgmeas : Measurable[m] g := hf.stronglyMeasurable.integral_kernel.measurable.comp hZ
  have hiF : Integrable (fun w => f (Y w)) μ :=
    Integrable.of_bound (hf.comp hY).aestronglyMeasurable B (ae_of_all _ fun w => hB (Y w))
  have hiG : Integrable g μ :=
    Integrable.of_bound (hgmeas.mono hm le_rfl).aestronglyMeasurable B (ae_of_all _ fun w => by
      simpa using norm_integral_le_of_norm_le_const (C := B) (μ := κ (Z w)) (ae_of_all _ hB))
  apply (ae_eq_condExp_of_forall_setIntegral_eq hm hiF (fun _ _ _ => hiG.integrableOn)
    ?_ hgmeas.stronglyMeasurable.aestronglyMeasurable).symm
  intro A hA _
  let ν := μ.restrict A
  let μ₁ := ν.map Y
  let μ₂ := κ ∘ₘ (ν.map Z)
  have hZm := hZ.mono hm le_rfl
  have hformula (p : X → ℝ) (hp : Measurable p) (C : ℝ) (hC : ∀ x, ‖p x‖ ≤ C) :
      (∫ x, p x ∂μ₂) = ∫ w in A, (∫ x, p x ∂κ (Z w)) ∂μ := by
    have hip : Integrable p μ₂ := Integrable.of_bound hp.aestronglyMeasurable C (ae_of_all _ hC)
    rw [show μ₂ = (κ ∘ₖ Kernel.const Unit (ν.map Z)) () from Measure.comp_eq_comp_const_apply]
      at hip ⊢
    rw [Kernel.integral_comp hip]
    simp only [Kernel.const_apply]
    exact integral_map hZm.aemeasurable hp.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  have heq : μ₁ = μ₂ := by
    apply hdet μ₁ μ₂
    intro j
    obtain ⟨C, hC⟩ := hφb j
    have hi : Integrable (fun w => φ j (Y w)) μ :=
      Integrable.of_bound ((hφ j).comp hY).aestronglyMeasurable C
        (ae_of_all _ fun w => hC (Y w))
    rw [hformula _ (hφ j) C hC]
    change (∫ x, φ j x ∂ν.map Y) = ∫ w in A, (∫ x, φ j x ∂κ (Z w)) ∂μ
    rw [integral_map hY.aemeasurable (hφ j).aestronglyMeasurable, ← setIntegral_condExp hm hi hA]
    exact integral_congr_ae ((ae_restrict_iff' (hm A hA)).2
      ((hcond j).mono fun w hw _ => hw))
  rw [← hformula f hf B hB, ← heq]
  exact integral_map hY.aemeasurable hf.aestronglyMeasurable

end Rhone.Probability
