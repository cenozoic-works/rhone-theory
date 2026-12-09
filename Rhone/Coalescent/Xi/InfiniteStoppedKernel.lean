/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteBoundedStopping

/-! # Full-state strong Markov conditioning at bounded Xi stopping times -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Finset
open Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem measure_eq_of_prefix_map_eq {μ ν : Measure EInf} [IsFiniteMeasure μ]
    (h : ∀ n : ℕ, μ.map (transitionPrefix n) = ν.map (transitionPrefix n)) : μ = ν := by
  let p (R : EInf) (n : ℕ) := transitionPrefix n R
  have hm : Measurable p := Measurable.of_eval measurable_transitionPrefix
  let P (I : Finset ℕ) := (μ.map p).map I.restrict
  have hP (I : Finset ℕ) : IsFiniteMeasure (P I) := by
    unfold P
    infer_instance
  have hj : IsProjectiveLimit (ν.map p) P := by
    intro I
    have hr : Measurable (I.restrict : (∀ n, XiPrefixState n) → _) :=
      Finset.measurable_restrict I
    have he : I.restrict ∘ p = transitionObservation I ∘ transitionPrefix (I.sup id) := by
      funext R i
      exact (restrictAlong_transitionPrefix (Finset.le_sup (f := id) i.property) R).symm
    change (ν.map p).map I.restrict = (μ.map p).map I.restrict
    rw [Measure.map_map hr hm, Measure.map_map hr hm, he,
      ← Measure.map_map Measurable.of_discrete (measurable_transitionPrefix _),
      ← Measure.map_map Measurable.of_discrete (measurable_transitionPrefix _), h]
  have ha : μ.map p = ν.map p := IsProjectiveLimit.unique (P := P) (fun _ => rfl) hj
  have hb := congrArg (Measure.map infinitePartitionOfObservations) ha
  have hid : infinitePartitionOfObservations ∘ p = id :=
    funext Rhone.Coalescent.infinitePartitionOfObservations_finitePrefixes
  rw [Measure.map_map measurable_infinitePartitionOfObservations hm,
    Measure.map_map measurable_infinitePartitionOfObservations hm, hid,
    Measure.map_id, Measure.map_id] at hb
  exact hb

private theorem integral_comp_probabilityKernel {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    {κ : Kernel A B} [IsSFiniteKernel κ] {μ : Measure A} [SFinite μ]
    {f : B → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, (∫ y, f y ∂κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ProbabilityTheory.Kernel.integral_comp hf

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem map_restrict_xiProcess_boundedStopped_future_eq
    {τ : (ℝ≥0 → EInf) → ℝ≥0}
    (hτ : IsStoppingTime (xiFiltration Ξ) (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (d : ℝ≥0)
    {A : Set (ℝ≥0 → EInf)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((xiProcessLaw Ξ).restrict A).map (fun p => xiProcess Ξ (τ p + d) p) =
      transitionKernel (xiPartitionFamily Ξ) d ∘ₘ
        ((xiProcessLaw Ξ).restrict A).map (fun p => xiProcess Ξ (τ p) p) := by
  let μ := (xiProcessLaw Ξ).restrict A
  let X (p : ℝ≥0 → EInf) := xiProcess Ξ (τ p) p
  let Y (p : ℝ≥0 → EInf) := xiProcess Ξ (τ p + d) p
  let κ := transitionKernel (xiPartitionFamily Ξ) d
  let L := μ.map Y
  let L' := κ ∘ₘ μ.map X
  have hX : Measurable X :=
    (measurable_xiProcess_boundedStopped Ξ hτ hb).mono hτ.measurableSpace_le le_rfl
  have hY : Measurable Y := measurable_xiProcess_boundedStopped_future Ξ hτ hb d
  have hL : IsFiniteMeasure L := inferInstance
  have hL' : IsFiniteMeasure L' := inferInstance
  apply measure_eq_of_prefix_map_eq (μ := L) (ν := L')
  intro n
  apply Measure.ext_of_singleton
  intro z
  let g : XiPrefixState n → ℝ := ({z} : Set (XiPrefixState n)).indicator (fun _ => 1)
  have hg : Measurable g := Measurable.of_discrete
  have hn := measurable_transitionPrefix n
  have hgi : Integrable (g ∘ transitionPrefix n) L' :=
    Integrable.of_finite.comp_measurable hn
  have hl : ∫ a, g a ∂L.map (transitionPrefix n) = ∫ p, g (xiPrefixState Ξ n (τ p + d) p) ∂μ := by
    rw [integral_map hn.aemeasurable hg.aestronglyMeasurable]
    exact integral_map hY.aemeasurable (hg.comp hn).aestronglyMeasurable
  have hr : ∫ a, g a ∂L'.map (transitionPrefix n) =
      ∫ p, xiTransitionExpectation Ξ d (g ∘ transitionPrefix n) (X p) ∂μ := by
    rw [integral_map hn.aemeasurable hg.aestronglyMeasurable]
    change (∫ y, (g ∘ transitionPrefix n) y ∂(κ ∘ₘ μ.map X)) = _
    rw [integral_comp_probabilityKernel hgi]
    exact integral_map hX.aemeasurable
      (measurable_xiTransitionExpectation Ξ d (hg.comp hn)).aestronglyMeasurable
  have he : (L.map (transitionPrefix n)).real {z} = (L'.map (transitionPrefix n)).real {z} := by
    rw [← integral_indicator_one (measurableSet_singleton z),
      ← integral_indicator_one (measurableSet_singleton z)]
    change (∫ a, g a ∂L.map (transitionPrefix n)) = ∫ a, g a ∂L'.map (transitionPrefix n)
    rw [hl, hr]
    exact (setIntegral_xiPrefix_boundedStopped_future Ξ hτ hb d n g hA).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem setIntegral_xiProcess_boundedStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0}
    (hτ : IsStoppingTime (xiFiltration Ξ) (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (d : ℝ≥0)
    (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C)
    {A : Set (ℝ≥0 → EInf)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p) ∂xiProcessLaw Ξ) =
      ∫ p in A, g (xiProcess Ξ (τ p + d) p) ∂xiProcessLaw Ξ := by
  let μ := (xiProcessLaw Ξ).restrict A
  let X (p : ℝ≥0 → EInf) := xiProcess Ξ (τ p) p
  let Y (p : ℝ≥0 → EInf) := xiProcess Ξ (τ p + d) p
  let κ := transitionKernel (xiPartitionFamily Ξ) d
  have hX : Measurable X :=
    (measurable_xiProcess_boundedStopped Ξ hτ hb).mono hτ.measurableSpace_le le_rfl
  have hY : Measurable Y := measurable_xiProcess_boundedStopped_future Ξ hτ hb d
  have hgi : Integrable g (κ ∘ₘ μ.map X) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  change (∫ p, xiTransitionExpectation Ξ d g (X p) ∂μ) = ∫ p, g (Y p) ∂μ
  rw [← integral_map hY.aemeasurable hg.aestronglyMeasurable, show μ.map Y = κ ∘ₘ μ.map X from
    map_restrict_xiProcess_boundedStopped_future_eq Ξ hτ hb d hA,
    integral_comp_probabilityKernel hgi]
  exact (integral_map hX.aemeasurable
    (measurable_xiTransitionExpectation Ξ d hg).aestronglyMeasurable).symm

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiProcess_boundedStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0}
    (hτ : IsStoppingTime (xiFiltration Ξ) (fun p => (τ p : WithTop ℝ≥0)))
    {b : ℝ≥0} (hb : ∀ p, τ p ≤ b) (d : ℝ≥0)
    (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    (xiProcessLaw Ξ)[(fun p => g (xiProcess Ξ (τ p + d) p)) | hτ.measurableSpace]
      =ᵐ[xiProcessLaw Ξ] fun p => xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p) := by
  have hF := (measurable_xiTransitionExpectation Ξ d hg).comp
    (measurable_xiProcess_boundedStopped Ξ hτ hb)
  have hG := hg.comp (measurable_xiProcess_boundedStopped_future Ξ hτ hb d)
  have hi : Integrable (fun p => xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p))
      (xiProcessLaw Ξ) := Integrable.of_bound
    (hF.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hj : Integrable (fun p => g (xiProcess Ξ (τ p + d) p)) (xiProcessLaw Ξ) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hj
    (fun _ _ _ => hi.integrableOn)
    (fun _ hA _ => setIntegral_xiProcess_boundedStopped_future Ξ hτ hb d g hg C hC hA)
    hF.aestronglyMeasurable

end Rhone.Coalescent.ExchangeablePartition
