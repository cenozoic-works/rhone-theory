/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteMarkov
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The infinite Xi transition kernel conditions all bounded Borel observables -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Finset Filter
open Rhone.MarkovChain Rhone.Coalescent.PartitionRateFamily
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem eq_of_prefix_map_eq {μ ν : Measure EInf} [IsFiniteMeasure μ]
    (h : ∀ n : ℕ, μ.map (transitionPrefix n) = ν.map (transitionPrefix n)) : μ = ν := by
  let p (R : EInf) (n : ℕ) := transitionPrefix n R
  have hm : Measurable p := Measurable.of_eval measurable_transitionPrefix
  let P (I : Finset ℕ) := (μ.map p).map (I.restrict)
  have hP (I : Finset ℕ) : IsFiniteMeasure (P I) := by unfold P; infer_instance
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
  have ha : μ.map p = ν.map p :=
    IsProjectiveLimit.unique (P := P) (fun I => rfl) hj
  have hb := congrArg (Measure.map infinitePartitionOfObservations) ha
  have hid : infinitePartitionOfObservations ∘ p = id :=
    funext Rhone.Coalescent.infinitePartitionOfObservations_finitePrefixes
  rw [Measure.map_map measurable_infinitePartitionOfObservations hm,
    Measure.map_map measurable_infinitePartitionOfObservations hm, hid,
    Measure.map_id, Measure.map_id] at hb
  exact hb

private theorem integrable_comp_finite {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Finite B] [DiscreteMeasurableSpace B] {μ : Measure A} [IsFiniteMeasure μ] {f : A → B}
    (hf : Measurable f) (g : B → ℝ) : Integrable (g ∘ f) μ :=
  Integrable.of_finite.comp_measurable hf

private theorem integral_comp_kernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {κ : Kernel A B} [IsSFiniteKernel κ] {μ : Measure A} [SFinite μ]
    {f : B → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, (∫ y, f y ∂κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ProbabilityTheory.Kernel.integral_comp hf

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

private theorem measurable_xiProcess_time (t : ℝ≥0) : Measurable (xiProcess Ξ t) :=
  (xiProcess_correct Ξ).2.1.comp (measurable_const.prodMk measurable_id)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiProcess_xiPast (s : ℝ≥0) :
    @Measurable (ℝ≥0 → EInf) EInf (xiPast Ξ s) _ (xiProcess Ξ s) := by
  unfold xiPast
  have hm : Measurable (fun p : Set.Iic s → EInf => p (⟨s, le_rfl⟩ : Set.Iic s)) :=
    measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s)
  exact hm.comp (comap_measurable _)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiKernelFuture (s u : ℝ≥0) (g : EInf → ℝ) (p : ℝ≥0 → EInf) : ℝ :=
  ∫ y, g y ∂transitionKernel (xiPartitionFamily Ξ) (u - s) (xiProcess Ξ s p)

private theorem xiKernelFuture_prefix {s u : ℝ≥0} (hsu : s ≤ u)
    (n : ℕ) (g : XiPrefixState n → ℝ) (p : ℝ≥0 → EInf) :
    xiKernelFuture Ξ s u (g ∘ transitionPrefix n) p = xiPrefixFuture Ξ n hsu g p := by
  unfold xiKernelFuture xiPrefixFuture
  let F := xiPartitionFamily Ξ
  let M := transitionLaw F (u - s) (xiProcess Ξ s p)
  change (∫ y, g (transitionPrefix n y) ∂M) = _
  have hm : Measurable g := Measurable.of_discrete
  rw [← integral_map (measurable_transitionPrefix n).aemeasurable hm.aestronglyMeasurable]
  rw [show M.map (transitionPrefix n) = _ from transitionLaw_prefix F (u - s) _ n,
    FinChain.integral_kernel]
  unfold xiPrefixState
  simp only [F, xiPartitionFamily, transitionPrefix, NNReal.coe_sub hsu]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_restrict_xiProcess_eq_transitionKernel_comp {s u : ℝ≥0} (hsu : s ≤ u)
    {B : Set (ℝ≥0 → EInf)} (hB : MeasurableSet[xiPast Ξ s] B) :
    ((xiProcessLaw Ξ).restrict B).map (xiProcess Ξ u) =
      transitionKernel (xiPartitionFamily Ξ) (u - s) ∘ₘ
        ((xiProcessLaw Ξ).restrict B).map (xiProcess Ξ s) := by
  let M := (xiProcessLaw Ξ).restrict B
  let σ := M.map (xiProcess Ξ s)
  let L := M.map (xiProcess Ξ u)
  let K := transitionKernel (xiPartitionFamily Ξ) (u - s)
  let L' := K ∘ₘ σ
  have hs := measurable_xiProcess_time Ξ s
  have hu := measurable_xiProcess_time Ξ u
  have hσ : IsFiniteMeasure σ := inferInstance
  have hL : IsFiniteMeasure L := inferInstance
  have hL' : IsFiniteMeasure L' := inferInstance
  apply eq_of_prefix_map_eq (μ := L) (ν := L')
  intro n
  apply Measure.ext_of_singleton
  intro z
  let g : XiPrefixState n → ℝ := ({z} : Set (XiPrefixState n)).indicator (fun _ => 1)
  have hg : Measurable g := Measurable.of_discrete
  have hn := measurable_transitionPrefix n
  have hl : ∫ a, g a ∂L.map (transitionPrefix n) = ∫ p, g (xiPrefixState Ξ n u p) ∂M := by
    rw [integral_map hn.aemeasurable hg.aestronglyMeasurable]
    exact integral_map hu.aemeasurable (hg.comp hn).aestronglyMeasurable
  have hr : ∫ a, g a ∂L'.map (transitionPrefix n) = ∫ p, xiPrefixFuture Ξ n hsu g p ∂M := by
    rw [integral_map hn.aemeasurable hg.aestronglyMeasurable]
    change (∫ y, (g ∘ transitionPrefix n) y ∂(K ∘ₘ σ)) = _
    rw [integral_comp_kernel (integrable_comp_finite (μ := L') hn g)]
    have hm : StronglyMeasurable (fun x => ∫ y, g (transitionPrefix n y) ∂K x) :=
      (hg.comp hn).stronglyMeasurable.integral_kernel
    change (∫ x, (∫ y, g (transitionPrefix n y) ∂K x) ∂M.map (xiProcess Ξ s)) = _
    rw [integral_map hs.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall (xiKernelFuture_prefix Ξ hsu n g)
  have he : (L.map (transitionPrefix n)).real {z} = (L'.map (transitionPrefix n)).real {z} := by
    rw [← integral_indicator_one (measurableSet_singleton z),
      ← integral_indicator_one (measurableSet_singleton z)]
    change (∫ a, g a ∂L.map (transitionPrefix n)) = ∫ a, g a ∂L'.map (transitionPrefix n)
    rw [hl, hr]
    exact (setIntegral_xiPrefixFuture Ξ hsu n g hB).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem condExp_xiProcess_future {s u : ℝ≥0} (hsu : s ≤ u)
    (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (xiProcessLaw Ξ)[(fun p => g (xiProcess Ξ u p)) | xiPast Ξ s] =ᵐ[xiProcessLaw Ξ]
      xiKernelFuture Ξ s u g := by
  let K := transitionKernel (xiPartitionFamily Ξ) (u - s)
  have hG : StronglyMeasurable (fun x => ∫ y, g y ∂K x) :=
    hg.stronglyMeasurable.integral_kernel
  have hcond : @StronglyMeasurable (ℝ≥0 → EInf) ℝ _ (xiPast Ξ s) (xiKernelFuture Ξ s u g) :=
    hG.comp_measurable (measurable_xiProcess_xiPast Ξ s)
  have hi : Integrable (xiKernelFuture Ξ s u g) (xiProcessLaw Ξ) := by
    refine Integrable.of_bound (hG.comp_measurable
      (measurable_xiProcess_time Ξ s)).aestronglyMeasurable C ?_
    refine Eventually.of_forall fun p => ?_
    change ‖∫ y, g y ∂K (xiProcess Ξ s p)‖ ≤ C
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K (xiProcess Ξ s p)) (Eventually.of_forall hC)
  have hj : Integrable (fun p => g (xiProcess Ξ u p)) (xiProcessLaw Ξ) :=
    Integrable.of_bound (hg.comp (measurable_xiProcess_time Ξ u)).aestronglyMeasurable C
      (Eventually.of_forall fun p => hC _)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (xiPast_le Ξ s) hj
  · exact fun _ _ _ => hi.integrableOn
  · intro B hB _
    let M := (xiProcessLaw Ξ).restrict B
    let P := M.map (xiProcess Ξ s)
    have hs := measurable_xiProcess_time Ξ s
    have hu := measurable_xiProcess_time Ξ u
    have hm : Integrable g (K ∘ₘ P) := Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall hC)
    change (∫ p, xiKernelFuture Ξ s u g p ∂M) = ∫ p, g (xiProcess Ξ u p) ∂M
    rw [← integral_map hu.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable,
      map_restrict_xiProcess_eq_transitionKernel_comp Ξ hsu hB, integral_comp_kernel hm,
      integral_map hs.aemeasurable hG.aestronglyMeasurable]
    rfl
  · exact hcond.aestronglyMeasurable

end Rhone.Coalescent.ExchangeablePartition
