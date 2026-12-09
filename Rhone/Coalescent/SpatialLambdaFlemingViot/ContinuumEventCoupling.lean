/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumEvent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

/-! # An L¹ contraction under coupled spatial reproduction -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

def coupledAlleleExpectation (a b : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  min a b * f true true + (a - b)⁺ * f true false +
    (b - a)⁺ * f false true + (1 - max a b) * f false false

theorem coupledAlleleExpectation_marginal_left (a b : ℝ) (f : Bool → ℝ) :
    coupledAlleleExpectation a b (fun i _ ↦ f i) = a * f true + (1 - a) * f false := by
  unfold coupledAlleleExpectation
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h, posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr h)]
    ring
  · simp [min_eq_right h, max_eq_left h, posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr h)]
    ring

theorem coupledAlleleExpectation_marginal_right (a b : ℝ) (f : Bool → ℝ) :
    coupledAlleleExpectation a b (fun _ j ↦ f j) = b * f true + (1 - b) * f false := by
  unfold coupledAlleleExpectation
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h, posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr h)]
    ring
  · simp [min_eq_right h, max_eq_left h, posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr h)]
    ring

theorem coupledAlleleExpectation_le (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) {f g : Bool → Bool → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    coupledAlleleExpectation a b f ≤ coupledAlleleExpectation a b g := by
  unfold coupledAlleleExpectation
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h true true) (le_min ha.1 hb.1))
    (mul_le_mul_of_nonneg_left (h true false) (posPart_nonneg _)))
    (mul_le_mul_of_nonneg_left (h false true) (posPart_nonneg _)))
    (mul_le_mul_of_nonneg_left (h false false) (sub_nonneg.mpr (max_le ha.2 hb.2)))

theorem coupledAlleleExpectation_affine_disagreement (a b C H : ℝ) :
    coupledAlleleExpectation a b (fun i j ↦ C + H * (if i = j then 0 else 1)) =
      C + H * |a - b| := by
  unfold coupledAlleleExpectation
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h, posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · simp [min_eq_right h, max_eq_left h, posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_self.mpr (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem abs_update_sub_update_le (p q : X → ℝ) (e : EventSpec X)
    (i j : Bool) (x : X) :
    |update p e i x - update q e j x| ≤
      (1 - hit e x) * |p x - q x| + hit e x * (if i = j then 0 else 1) := by
  have hh := hit_mem e x
  rw [show update p e i x - update q e j x =
    (1 - hit e x) * (p x - q x) +
      hit e x * ((if i then 1 else 0) - (if j then 1 else 0)) by unfold update; ring]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh.2), abs_of_nonneg hh.1]
  cases i <;> cases j <;> norm_num

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem coupled_update_disagreement_le (p q : X → ℝ)
    (hp : ∀ x, p x ∈ Set.Icc 0 1) (hq : ∀ x, q x ∈ Set.Icc 0 1)
    (e : EventSpec X) (z x : X) :
    coupledAlleleExpectation (p z) (q z) (fun i j ↦
      |update p e i x - update q e j x|) ≤
      (1 - hit e x) * |p x - q x| + hit e x * |p z - q z| := by
  exact (coupledAlleleExpectation_le _ _ (hp z) (hq z)
    (fun i j ↦ abs_update_sub_update_le p q e i j x)).trans_eq
      (coupledAlleleExpectation_affine_disagreement _ _ _ _)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem abs_update_sub_profile_le_hit (p : X → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1)
    (e : EventSpec X) (i : Bool) (x : X) :
    |update p e i x - p x| ≤ hit e x := by
  rw [show update p e i x - p x = hit e x * ((if i then 1 else 0) - p x) by
    unfold update
    ring, abs_mul, abs_of_nonneg (hit_mem e x).1]
  apply mul_le_of_le_one_right (hit_mem e x).1
  apply abs_le.mpr
  cases i <;> simp <;> constructor <;> linarith [(hp x).1, (hp x).2]

variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

theorem integral_hit_mul_parentAverage (e : EventSpec X) (d : X → ℝ) :
    (∫ x, hit e x ∂μ) * (∫ z, d z ∂parentKernel μ e) =
      ∫ x, hit e x * d x ∂μ := by
  let u := e.2.2.val
  let B := eventBall e
  have hB : MeasurableSet B := measurableSet_eventBall e
  have wh : (fun x ↦ hit e x * d x) = B.indicator (fun x ↦ u * d x) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hit, u, B, hx]
  have hpos := (Metric.measure_ball_pos μ e.1 e.2.1.property).ne'
  have hvol : (μ B).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top μ _⟩
  rw [wh, integral_indicator hB, integral_const_mul, parentKernel_apply, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_inv]
  have hhit : (∫ x, hit e x ∂μ) = u * (μ B).toReal := by
    rw [show hit e = B.indicator (fun _ ↦ u) from rfl, integral_indicator hB, integral_const]
    rw [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  rw [hhit]
  change (u * (μ B).toReal) * ((μ B).toReal⁻¹ * (∫ x in B, d x ∂μ)) = _
  field_simp

set_option maxHeartbeats 450000 in
theorem integral_coupled_update_disagreement_le (p q : X → ℝ)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp : ∀ x, p x ∈ Set.Icc 0 1) (hq : ∀ x, q x ∈ Set.Icc 0 1) (e : EventSpec X) :
    (∫ z, ∫ x, coupledAlleleExpectation (p z) (q z) (fun i j ↦
      |update p e i x - update q e j x|) ∂μ ∂parentKernel μ e) ≤
        ∫ x, |p x - q x| ∂μ := by
  let d : X → ℝ := fun x ↦ |p x - q x|
  let w : X → ℝ := hit e
  have hdm : Measurable d := by simpa [d, Real.norm_eq_abs] using (hpm.sub hqm).norm
  have hwm : Measurable w := measurable_hit_comp measurable_const measurable_id
  have hd (x : X) : d x ∈ Set.Icc 0 1 := ⟨abs_nonneg _, abs_le.mpr
    ⟨by linarith [(hp x).1, (hq x).2], by linarith [(hp x).2, (hq x).1]⟩⟩
  have hw (x : X) : w x ∈ Set.Icc 0 1 := hit_mem e x
  have hdi : Integrable d μ := Integrable.of_bound hdm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hd x).1).trans_le (hd x).2)
  have hwi : Integrable w μ := Integrable.of_bound hwm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hw x).1).trans_le (hw x).2)
  have hwd : Integrable (fun x ↦ w x * d x) μ := by
    apply hdi.mono' (hwm.mul hdm).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change ‖w x * d x‖ ≤ d x
    rw [Real.norm_of_nonneg (mul_nonneg (hw x).1 (hd x).1)]
    exact mul_le_of_le_one_left (hd x).1 (hw x).2
  have hkeep : Integrable (fun x ↦ (1 - w x) * d x) μ :=
    hdi.mono' ((measurable_const.sub hwm).mul hdm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        change ‖(1 - w x) * d x‖ ≤ d x
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hw x).2) (hd x).1)]
        exact mul_le_of_le_one_left (hd x).1 (sub_le_self _ (hw x).1))
  have hform (z : X) :
      (∫ x, (1 - w x) * d x + w x * d z ∂μ) =
        (∫ x, (1 - w x) * d x ∂μ) + (∫ x, w x ∂μ) * d z := by
    rw [integral_add hkeep (hwi.mul_const _), integral_mul_const]
  have hbound (z : X) : Integrable (fun x ↦ (1 - w x) * d x + w x * d z) μ :=
    hkeep.add (hwi.mul_const _)
  let W : X × X → ℝ := fun vz ↦ coupledAlleleExpectation (p vz.1) (q vz.1) (fun i j ↦
    |update p e i vz.2 - update q e j vz.2|)
  have hW : Measurable W := by
    have he : Measurable (fun x : X ↦ (e, x)) := measurable_prodMk_left
    have hp' (i : Bool) : Measurable (update p e i) :=
      (measurable_update p hpm i).comp he
    have hq' (i : Bool) : Measurable (update q e i) :=
      (measurable_update q hqm i).comp he
    have hm₁ := hpm.comp (measurable_fst : Measurable (Prod.fst : X × X → X))
    have hm₂ := hqm.comp (measurable_fst : Measurable (Prod.fst : X × X → X))
    have hdiff (i j : Bool) : Measurable (fun vz : X × X ↦
        |update p e i vz.2 - update q e j vz.2|) := by
      have h : Measurable (fun vz : X × X ↦ update p e i vz.2 - update q e j vz.2) :=
        ((hp' i).comp measurable_snd).sub ((hq' j).comp measurable_snd)
      simpa only [Real.norm_eq_abs] using h.norm
    unfold W coupledAlleleExpectation
    exact ((((hm₁.min hm₂).mul (hdiff true true)).add
      (((hm₁.sub hm₂).max measurable_const).mul (hdiff true false))).add
      (((hm₂.sub hm₁).max measurable_const).mul (hdiff false true))).add
      ((measurable_const.sub (hm₁.max hm₂)).mul (hdiff false false))

  have hn (z x : X) : 0 ≤ W (z, x) := by
    simpa [W, coupledAlleleExpectation] using
      (coupledAlleleExpectation_le (p z) (q z) (hp z) (hq z)
        (f := fun _ _ ↦ 0) (g := fun i j ↦ |update p e i x - update q e j x|)
        (fun _ _ ↦ abs_nonneg _))
  have hless (z x : X) : W (z, x) ≤ (1 - w x) * d x + w x * d z :=
    coupled_update_disagreement_le p q hp hq e z x
  have hWi (z : X) : Integrable (fun x ↦ W (z, x)) μ :=
    (hbound z).mono' (hW.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hn z x)).trans_le (hless z x))
  have hparent : Integrable d (parentKernel μ e) := Integrable.of_bound
    hdm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ (Real.norm_of_nonneg (hd z).1).trans_le (hd z).2)
  have hRight : Integrable (fun z ↦ (∫ x, (1 - w x) * d x ∂μ) + (∫ x, w x ∂μ) * d z)
      (parentKernel μ e) := (integrable_const _).add (hparent.const_mul _)
  change (∫ z, ∫ x, W (z, x) ∂μ ∂parentKernel μ e) ≤ ∫ x, d x ∂μ
  calc
    _ ≤ ∫ z, (∫ x, (1 - w x) * d x ∂μ) + (∫ x, w x ∂μ) * d z ∂parentKernel μ e := by
      have hupper (z : X) := (integral_mono (hWi z) (hbound z) (hless z)).trans_eq (hform z)
      have hleft := hRight.mono' hW.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦
          (Real.norm_of_nonneg (integral_nonneg (hn z))).trans_le (hupper z))
      exact integral_mono hleft hRight hupper
    _ = _ := by
      rw [integral_add (integrable_const _) (hparent.const_mul _), integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
        integral_hit_mul_parentAverage μ e d, ← integral_add hkeep hwd]
      congr 1
      funext x
      ring

end Rhone.Probability.SpatialLambda
