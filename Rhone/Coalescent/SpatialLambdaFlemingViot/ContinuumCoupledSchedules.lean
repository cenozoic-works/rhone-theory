/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumEventCoupling

/-! # Expected forward discrepancy along a coupled finite event schedule -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

noncomputable def scheduledLeftUpdate (a : EventSpec X × Bool) (p : X → ℝ)
    (i : Bool) : X → ℝ :=
  if a.2 then update p a.1 i else p

noncomputable def coupledScheduledEvent (a : EventSpec X × Bool) (p q : X → ℝ)
    (f : (X → ℝ) → (X → ℝ) → ℝ) : ℝ :=
  ∫ z, coupledAlleleExpectation (p z) (q z) (fun i j ↦
    f (scheduledLeftUpdate a p i) (update q a.1 j)) ∂parentKernel μ a.1

noncomputable def profileDiscrepancy (p q : X → ℝ) : ℝ :=
  ∫ x, |p x - q x| ∂μ

noncomputable def scheduledDiscrepancy : List (EventSpec X × Bool) → (X → ℝ) → (X → ℝ) → ℝ
  | [], p, q => profileDiscrepancy μ p q
  | a :: rest, p, q => coupledScheduledEvent μ a p q (scheduledDiscrepancy rest)

noncomputable def scheduledOmittedWeight : List (EventSpec X × Bool) → ℝ
  | [] => 0
  | a :: rest => (if a.2 then 0 else ∫ x, hit a.1 x ∂μ) + scheduledOmittedWeight rest

private theorem integrable_coupledAlleleExpectation (e : EventSpec X) (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q)
    (h₁ : ∀ x, p x ∈ Set.Icc 0 1) (h₂ : ∀ x, q x ∈ Set.Icc 0 1) (f : Bool → Bool → ℝ) :
    Integrable (fun z ↦ coupledAlleleExpectation (p z) (q z) f) (parentKernel μ e) := by
  have hi {g : X → ℝ} (hm : Measurable g) (h : ∀ z, g z ∈ Set.Icc 0 1) :
      Integrable g (parentKernel μ e) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ (Real.norm_of_nonneg (h z).1).trans_le (h z).2)
  have hmin := hi (hp.min hq) (fun z ↦ ⟨le_min (h₁ z).1 (h₂ z).1,
    (min_le_left _ _).trans (h₁ z).2⟩)
  have hmax : Integrable (fun z ↦ 1 - max (p z) (q z)) (parentKernel μ e) :=
    hi (measurable_const.sub (hp.max hq)) (fun z ↦ ⟨sub_nonneg.mpr (max_le (h₁ z).2 (h₂ z).2),
      sub_le_self _ ((h₁ z).1.trans (le_max_left _ _))⟩)
  have hdiff {p q : X → ℝ} (hp : Measurable p) (hq : Measurable q)
      (h₁ : ∀ x, p x ∈ Set.Icc 0 1) (h₂ : ∀ x, q x ∈ Set.Icc 0 1) :
      Integrable (fun z ↦ (p z - q z)⁺) (parentKernel μ e) :=
    hi ((hp.sub hq).max measurable_const) (fun z ↦ ⟨posPart_nonneg _,
      max_le (sub_le_self _ (h₂ z).1 |>.trans (h₁ z).2) zero_le_one⟩)
  exact (((hmin.mul_const _).add ((hdiff hp hq h₁ h₂).mul_const _)).add
    ((hdiff hq hp h₂ h₁).mul_const _)).add (hmax.mul_const _)

theorem coupledScheduledEvent_le (a : EventSpec X × Bool) (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q) (h₁ : ∀ x, p x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, q x ∈ Set.Icc 0 1) {f g : (X → ℝ) → (X → ℝ) → ℝ}
    (h : ∀ i j, f (scheduledLeftUpdate a p i) (update q a.1 j) ≤
      g (scheduledLeftUpdate a p i) (update q a.1 j)) :
    coupledScheduledEvent μ a p q f ≤ coupledScheduledEvent μ a p q g :=
  integral_mono (integrable_coupledAlleleExpectation μ a.1 p q hp hq h₁ h₂ _)
    (integrable_coupledAlleleExpectation μ a.1 p q hp hq h₁ h₂ _)
    (fun z ↦ coupledAlleleExpectation_le _ _ (h₁ z) (h₂ z) h)

theorem coupledScheduledEvent_add_const (a : EventSpec X × Bool) (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q) (h₁ : ∀ x, p x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, q x ∈ Set.Icc 0 1) (f : (X → ℝ) → (X → ℝ) → ℝ) (c : ℝ) :
    coupledScheduledEvent μ a p q (fun p' q' ↦ f p' q' + c) =
      coupledScheduledEvent μ a p q f + c := by
  have he (A B : ℝ) (F : Bool → Bool → ℝ) :
      coupledAlleleExpectation A B (fun i j ↦ F i j + c) =
        coupledAlleleExpectation A B F + c := by
    have hc := coupledAlleleExpectation_marginal_left A B (fun _ ↦ c)
    have hs : A * c + (1 - A) * c = c := by ring
    rw [hs] at hc
    unfold coupledAlleleExpectation at hc ⊢
    dsimp only at hc ⊢
    simp only [mul_add]
    linarith only [hc]
  simp_rw [coupledScheduledEvent, he]
  rw [integral_add (integrable_coupledAlleleExpectation μ a.1 p q hp hq h₁ h₂ _)
    (integrable_const _)]
  simp

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsOpenPosMeasure μ] in
private theorem integrable_profileDiscrepancy (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q) (h₁ : ∀ x, p x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, q x ∈ Set.Icc 0 1) : Integrable (fun x ↦ |p x - q x|) μ := by
  have hsub : Measurable (fun x ↦ p x - q x) := hp.sub hq
  have hm : Measurable (fun x ↦ |p x - q x|) := by
    simpa only [Real.norm_eq_abs] using hsub.norm
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith [(h₁ x).1, (h₂ x).2], by linarith [(h₁ x).2, (h₂ x).1]⟩

private theorem measurable_update_fixed (e : EventSpec X) (p : X → ℝ)
    (hp : Measurable p) (b : Bool) : Measurable (update p e b) :=
  (measurable_update p hp b).comp
    (measurable_prodMk_left : Measurable (fun x : X ↦ (e, x)))

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem coupledAlleleExpectation_integral (a b : ℝ) (F : Bool → Bool → X → ℝ)
    (hF : ∀ i j, Integrable (F i j) μ) :
    coupledAlleleExpectation a b (fun i j ↦ ∫ x, F i j x ∂μ) =
      ∫ x, coupledAlleleExpectation a b (fun i j ↦ F i j x) ∂μ := by
  let g₁ : X → ℝ := fun x ↦ min a b * F true true x
  let g₂ : X → ℝ := fun x ↦ (a - b)⁺ * F true false x
  let g₃ : X → ℝ := fun x ↦ (b - a)⁺ * F false true x
  let g₄ : X → ℝ := fun x ↦ (1 - max a b) * F false false x
  have i₁ : Integrable g₁ μ := (hF true true).const_mul (min a b)
  have i₂ : Integrable g₂ μ := (hF true false).const_mul (a - b)⁺
  have i₃ : Integrable g₃ μ := (hF false true).const_mul (b - a)⁺
  have i₄ : Integrable g₄ μ := (hF false false).const_mul (1 - max a b)
  change _ = ∫ x, (g₁ + g₂ + g₃ + g₄) x ∂μ
  rw [integral_add' ((i₁.add i₂).add i₃) i₄, integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂]
  unfold g₁ g₂ g₃ g₄ coupledAlleleExpectation
  simp only [integral_const_mul]

theorem coupledScheduledEvent_profileDiscrepancy_le (a : EventSpec X × Bool) (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q) (h₁ : ∀ x, p x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, q x ∈ Set.Icc 0 1) :
    coupledScheduledEvent μ a p q (profileDiscrepancy μ) ≤
      profileDiscrepancy μ p q + (if a.2 then 0 else ∫ x, hit a.1 x ∂μ) := by
  obtain ⟨e, b⟩ := a
  cases b
  · have hright (j : Bool) : profileDiscrepancy μ p (update q e j) ≤
        profileDiscrepancy μ p q + ∫ x, hit e x ∂μ := by
      have hi : Integrable (hit e) μ := Integrable.of_bound
        (measurable_hit_comp measurable_const measurable_id).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦
          (Real.norm_of_nonneg (hit_mem e x).1).trans_le (hit_mem e x).2)
      unfold profileDiscrepancy
      rw [← integral_add (integrable_profileDiscrepancy μ p q hp hq h₁ h₂) hi]
      apply integral_mono
        (integrable_profileDiscrepancy μ p _ hp (measurable_update_fixed e q hq j) h₁
          (update_mem q h₂ e j))
        ((integrable_profileDiscrepancy μ p q hp hq h₁ h₂).add hi)
      intro x
      change |p x - update q e j x| ≤ |p x - q x| + hit e x
      rw [show p x - update q e j x =
        (p x - q x) + (-(update q e j x - q x)) by ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_neg]
        exact add_le_add_right (abs_update_sub_profile_le_hit q h₂ e j x) _)
    have h := coupledScheduledEvent_le μ (e, false) p q hp hq h₁ h₂
      (f := profileDiscrepancy μ) (g := fun _ _ ↦ profileDiscrepancy μ p q + ∫ x, hit e x ∂μ)
      (fun _ j ↦ hright j)
    refine h.trans_eq ?_
    simp only [coupledScheduledEvent, coupledAlleleExpectation_marginal_left, Bool.false_eq_true, ite_false]
    simp_rw [show ∀ z : X, p z * (profileDiscrepancy μ p q + ∫ x, hit e x ∂μ) +
      (1 - p z) * (profileDiscrepancy μ p q + ∫ x, hit e x ∂μ) =
        profileDiscrepancy μ p q + ∫ x, hit e x ∂μ by intro; ring]
    simp
  · simp only [coupledScheduledEvent, profileDiscrepancy, scheduledLeftUpdate, ite_true, add_zero]
    simp_rw [coupledAlleleExpectation_integral μ _ _ _
      (fun i j ↦ integrable_profileDiscrepancy μ _ _ (measurable_update_fixed e p hp i)
        (measurable_update_fixed e q hq j) (update_mem p h₁ e i) (update_mem q h₂ e j))]
    exact integral_coupled_update_disagreement_le μ p q hp hq h₁ h₂ e

theorem scheduledDiscrepancy_le (events : List (EventSpec X × Bool)) (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q) (h₁ : ∀ x, p x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, q x ∈ Set.Icc 0 1) :
    scheduledDiscrepancy μ events p q ≤
      profileDiscrepancy μ p q + scheduledOmittedWeight μ events := by
  induction events generalizing p q with
  | nil => simp [scheduledDiscrepancy, scheduledOmittedWeight]
  | cons a rest ih =>
    rw [scheduledDiscrepancy, scheduledOmittedWeight]
    calc
      _ ≤ coupledScheduledEvent μ a p q (fun p' q' ↦
          profileDiscrepancy μ p' q' + scheduledOmittedWeight μ rest) := by
        apply coupledScheduledEvent_le μ a p q hp hq h₁ h₂
        intro i j
        have hm : Measurable (scheduledLeftUpdate a p i) := by
          unfold scheduledLeftUpdate
          split
          · exact measurable_update_fixed a.1 p hp i
          · exact hp
        have hb : ∀ x, scheduledLeftUpdate a p i x ∈ Set.Icc 0 1 := by
          unfold scheduledLeftUpdate
          split
          · exact update_mem p h₁ a.1 i
          · exact h₁
        exact ih _ _ hm (measurable_update_fixed a.1 q hq j) hb (update_mem q h₂ a.1 j)
      _ = coupledScheduledEvent μ a p q (profileDiscrepancy μ) +
            scheduledOmittedWeight μ rest := coupledScheduledEvent_add_const μ a p q hp hq h₁ h₂ _ _
      _ ≤ _ := by
        rw [← add_assoc]
        exact add_le_add_left (coupledScheduledEvent_profileDiscrepancy_le μ a p q hp hq h₁ h₂) _

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem omittedWeight_nonneg (events : List (EventSpec X × Bool)) :
    0 ≤ scheduledOmittedWeight μ events := by
  induction events with
  | nil => simp [scheduledOmittedWeight]
  | cons a rest ih =>
    rw [scheduledOmittedWeight]
    apply add_nonneg _ ih
    split
    · exact le_rfl
    · exact integral_nonneg fun x ↦ (hit_mem a.1 x).1

omit [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem omittedWeight_take_le (events : List (EventSpec X × Bool)) (k : ℕ) :
    scheduledOmittedWeight μ (events.take k) ≤ scheduledOmittedWeight μ events := by
  induction events generalizing k with
  | nil => simp [List.take_nil]
  | cons a rest ih =>
    cases k with
    | zero => simpa [List.take_zero, scheduledOmittedWeight] using omittedWeight_nonneg μ (a :: rest)
    | succ k =>
      simp only [List.take_succ_cons, scheduledOmittedWeight]
      exact add_le_add_right (ih k) _

theorem scheduledDiscrepancy_take_le (events : List (EventSpec X × Bool)) (k : ℕ)
    (p : X → ℝ) (hp : Measurable p) (h : ∀ x, p x ∈ Set.Icc 0 1) :
    scheduledDiscrepancy μ (events.take k) p p ≤ scheduledOmittedWeight μ events := by
  apply (scheduledDiscrepancy_le μ (events.take k) p p hp hp h h).trans
  simpa [profileDiscrepancy] using omittedWeight_take_le μ events k

end Rhone.Probability.SpatialLambda
