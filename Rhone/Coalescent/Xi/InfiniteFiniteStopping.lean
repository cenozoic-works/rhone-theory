/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteMarkovKernel
public import Mathlib.Probability.Process.Stopping

/-! # Finite-valued strong Markov conditioning for Xi -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → EInf)) where
  seq := xiPast Ξ
  le' := xiPast_le Ξ
  mono' s u h := by
    unfold xiPast
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (q : Set.Iic u → EInf) (t : Set.Iic s) => q ⟨t.val, t.property.trans h⟩)
    · exact Measurable.of_eval fun t =>
        measurable_pi_apply (⟨t.val, t.property.trans h⟩ : Set.Iic u)
    · rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiFiltration_apply (s : ℝ≥0) : xiFiltration Ξ s = xiPast Ξ s := rfl

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem finite_stopped_measurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun p => (τ p : WithTop ℝ≥0)))
    (V : Finset ℝ≥0) (hV : ∀ p, τ p ∈ V)
    {X : ℝ≥0 → Ω → α} (hX : ∀ t, Measurable[F t] (X t)) :
    Measurable[hτ.measurableSpace] (fun p => X (τ p) p) := by
  intro B hB
  have he : (fun p => X (τ p) p) ⁻¹' B =
      ⋃ t : V, (X t.val ⁻¹' B) ∩ {p | (τ p : WithTop ℝ≥0) = t.val} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      WithTop.coe_eq_coe]
    exact ⟨fun hp => ⟨⟨τ p, hV p⟩, hp, rfl⟩, fun ⟨_, hp, he⟩ => he.symm ▸ hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun t => (hτ.measurableSet_inter_eq_iff _ t.val).mpr
    ((hX t.val hB).inter (hτ.measurableSet_eq t.val))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_xiProcess_finiteStopped
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) (V : Finset ℝ≥0) (hV : ∀ p, τ p ∈ V) :
    Measurable[hτ.measurableSpace] (fun p => xiProcess Ξ (τ p) p) :=
  finite_stopped_measurable hτ V hV (measurable_xiProcess_xiPast Ξ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiTransitionExpectation (d : ℝ≥0) (g : EInf → ℝ) (R : EInf) : ℝ :=
  ∫ y, g y ∂Rhone.Coalescent.PartitionRateFamily.transitionKernel (xiPartitionFamily Ξ) d R

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_xiTransitionExpectation (d : ℝ≥0) {g : EInf → ℝ} (hg : Measurable g) :
    Measurable (xiTransitionExpectation Ξ d g) :=
  hg.stronglyMeasurable.integral_kernel.measurable

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem norm_xiTransitionExpectation_le (d : ℝ≥0) {g : EInf → ℝ} {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (R : EInf) :
    ‖xiTransitionExpectation Ξ d g R‖ ≤ C := by
  unfold xiTransitionExpectation
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (μ := Rhone.Coalescent.PartitionRateFamily.transitionKernel (xiPartitionFamily Ξ) d R)
      (Eventually.of_forall hC)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_xiProcess_future_finiteStopped
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) (V : Finset ℝ≥0) (hV : ∀ p, τ p ∈ V) (d : ℝ≥0) :
    Measurable (fun p => xiProcess Ξ (τ p + d) p) := by
  have he : Measurable τ := by
    have h := hτ.measurable_of_le (i := V.sup id) (fun p => by
      exact WithTop.coe_le_coe.mpr (Finset.le_sup (f := id) (hV p)))
    exact h.untopA.mono (xiPast_le Ξ _) le_rfl
  exact (xiProcess_correct Ξ).2.1.comp ((he.add_const d).prodMk measurable_id)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem setIntegral_xiProcess_finiteStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) (V : Finset ℝ≥0) (hV : ∀ p, τ p ∈ V)
    (d : ℝ≥0) (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C)
    {A : Set (ℝ≥0 → EInf)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p) ∂xiProcessLaw Ξ) =
      ∫ p in A, g (xiProcess Ξ (τ p + d) p) ∂xiProcessLaw Ξ := by
  let F (p : ℝ≥0 → EInf) := xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p)
  let G (p : ℝ≥0 → EInf) := g (xiProcess Ξ (τ p + d) p)
  have ht := (measurable_xiProcess_finiteStopped Ξ hτ V hV).mono hτ.measurableSpace_le le_rfl
  have hF : Integrable F (xiProcessLaw Ξ) :=
    Integrable.of_bound ((measurable_xiTransitionExpectation Ξ d hg).comp ht).aestronglyMeasurable C
      (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hG : Integrable G (xiProcessLaw Ξ) :=
    Integrable.of_bound
      (hg.comp (measurable_xiProcess_future_finiteStopped Ξ hτ V hV d)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  let B (t : V) : Set (ℝ≥0 → EInf) := A ∩ {p | (τ p : WithTop ℝ≥0) = t.val}
  have hB (t : V) : MeasurableSet[xiPast Ξ t.val] (B t) :=
    (hτ.measurableSet_inter_eq_iff A t.val).mp (hA.inter (hτ.measurableSet_eq' t.val))
  have hBm (t : V) : MeasurableSet (B t) := xiPast_le Ξ _ _ (hB t)
  have hBd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hij (Subtype.ext (WithTop.coe_injective (hp.2.symm.trans hq.2)))
  have hU : A = ⋃ t : V, B t := by
    ext p
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_eq_coe]
    exact ⟨fun hp => ⟨⟨τ p, hV p⟩, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
  change (∫ p in A, F p ∂xiProcessLaw Ξ) = ∫ p in A, G p ∂xiProcessLaw Ξ
  rw [hU, integral_iUnion_fintype hBm hBd (fun _ => hF.integrableOn),
    integral_iUnion_fintype hBm hBd (fun _ => hG.integrableOn)]
  apply Finset.sum_congr rfl
  intro t _
  let u := t.val + d
  have htu : t.val ≤ u := le_add_of_nonneg_right zero_le
  have hj : Integrable (fun p => g (xiProcess Ξ u p)) (xiProcessLaw Ξ) :=
    Integrable.of_bound (hg.comp ((xiProcess_correct Ξ).2.1.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable C
      (Eventually.of_forall fun _ =>
      hC _)
  have hcond := condExp_xiProcess_future Ξ htu g hg C hC
  have he := setIntegral_congr_ae (hBm t) (hcond.mono fun _ he _ => he)
  rw [setIntegral_condExp (xiPast_le Ξ t.val) hj (hB t)] at he
  calc
    (∫ p in B t, F p ∂xiProcessLaw Ξ) =
        ∫ p in B t, xiKernelFuture Ξ t.val u g p ∂xiProcessLaw Ξ := by
      apply setIntegral_congr_fun (hBm t)
      intro p hp
      have ht' : τ p = t.val := WithTop.coe_injective hp.2
      simp only [F, xiTransitionExpectation, xiKernelFuture, ht', u, add_tsub_cancel_left]
    _ = ∫ p in B t, g (xiProcess Ξ u p) ∂xiProcessLaw Ξ := he.symm
    _ = ∫ p in B t, G p ∂xiProcessLaw Ξ := by
      apply setIntegral_congr_fun (hBm t)
      intro p hp
      have ht' : τ p = t.val := WithTop.coe_injective hp.2
      simp only [G, ht', u]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem condExp_xiProcess_finiteStopped_future
    {τ : (ℝ≥0 → EInf) → ℝ≥0} (hτ : IsStoppingTime (xiFiltration Ξ)
      (fun p => (τ p : WithTop ℝ≥0))) (V : Finset ℝ≥0) (hV : ∀ p, τ p ∈ V)
    (d : ℝ≥0) (g : EInf → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (xiProcessLaw Ξ)[(fun p => g (xiProcess Ξ (τ p + d) p)) | hτ.measurableSpace]
      =ᵐ[xiProcessLaw Ξ] fun p => xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p) := by
  have hF := (measurable_xiTransitionExpectation Ξ d hg).comp
    (measurable_xiProcess_finiteStopped Ξ hτ V hV)
  have hG := hg.comp (measurable_xiProcess_future_finiteStopped Ξ hτ V hV d)
  have hi : Integrable (fun p => xiTransitionExpectation Ξ d g (xiProcess Ξ (τ p) p))
      (xiProcessLaw Ξ) := Integrable.of_bound
    (hF.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun _ => norm_xiTransitionExpectation_le Ξ d hC _)
  have hj : Integrable (fun p => g (xiProcess Ξ (τ p + d) p)) (xiProcessLaw Ξ) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hj
    (fun _ _ _ => hi.integrableOn)
    (fun _ hA _ => setIntegral_xiProcess_finiteStopped_future Ξ hτ V hV d g hg C hC hA)
    hF.aestronglyMeasurable

end Rhone.Coalescent.ExchangeablePartition
