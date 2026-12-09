/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.ProductDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Likelihoods and exact chi-square moments of finite exponential clocks -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory Finset
open Fisher.MeasureProduct
open scoped ENNReal

noncomputable def exponentialWaitLikelihood (r s t : ℝ) : ℝ :=
  (s / r) * Real.exp (-((s - r) * t))

theorem exponentialWaitLikelihood_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    0 ≤ exponentialWaitLikelihood r s t := by
  unfold exponentialWaitLikelihood
  positivity

theorem measurable_exponentialWaitLikelihood (r s : ℝ) :
    Measurable (exponentialWaitLikelihood r s) := by
  unfold exponentialWaitLikelihood
  fun_prop

private theorem measurable_waitPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

private theorem exponentialPDF_mul_waitLikelihood {r s : ℝ} (hr : 0 < r) (_hs : 0 < s) (t : ℝ) :
    exponentialPDF r t * ENNReal.ofReal (exponentialWaitLikelihood r s t) = exponentialPDF s t := by
  by_cases ht : 0 ≤ t
  · rw [exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold exponentialWaitLikelihood
    calc
      _ = (r * (s / r)) * (Real.exp (-(r * t)) * Real.exp (-((s - r) * t))) := by ring
      _ = s * Real.exp (-(s * t)) := by
        rw [← mul_div_assoc, mul_comm r s, mul_div_cancel_right₀ _ hr.ne', ← Real.exp_add]
        congr 2
        ring
  · simp [exponentialPDF_of_neg (lt_of_not_ge ht)]

theorem expMeasure_eq_withDensity_waitLikelihood {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    expMeasure s = (expMeasure r).withDensity (fun t => ENNReal.ofReal
      (exponentialWaitLikelihood r s t)) := by
  change volume.withDensity (exponentialPDF s) =
    (volume.withDensity (exponentialPDF r)).withDensity _
  rw [← withDensity_mul _ (measurable_waitPDF r)
    (measurable_exponentialWaitLikelihood r s).ennreal_ofReal]
  apply congrArg (volume.withDensity)
  exact funext fun t => (exponentialPDF_mul_waitLikelihood hr hs t).symm

private theorem exponentialPDF_mul_waitLikelihood_sq {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h₂ : 0 < 2 * s - r) (t : ℝ) :
    exponentialPDF r t * ENNReal.ofReal ((exponentialWaitLikelihood r s t) ^ 2) =
      ENNReal.ofReal (s ^ 2 / (r * (2 * s - r))) * exponentialPDF (2 * s - r) t := by
  by_cases ht : 0 ≤ t
  · rw [exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold exponentialWaitLikelihood
    have he : Real.exp (-(r * t)) * Real.exp (-((s - r) * t)) ^ 2 =
        Real.exp (-((2 * s - r) * t)) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = (r * (s / r) ^ 2) *
          (Real.exp (-(r * t)) * Real.exp (-((s - r) * t)) ^ 2) := by ring
      _ = _ := by
        rw [he]
        have hk : s * 2 - r ≠ 0 := by linarith
        field_simp [hk]
  · simp [exponentialPDF_of_neg (lt_of_not_ge ht)]

theorem lintegral_exponentialWaitLikelihood_sq {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h₂ : 0 < 2 * s - r) :
    (∫⁻ t, ENNReal.ofReal ((exponentialWaitLikelihood r s t) ^ 2) ∂expMeasure r) =
      ENNReal.ofReal (s ^ 2 / (r * (2 * s - r))) := by
  change (∫⁻ t, ENNReal.ofReal ((exponentialWaitLikelihood r s t) ^ 2)
      ∂volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_waitPDF r)
    ((measurable_exponentialWaitLikelihood r s).pow_const 2).ennreal_ofReal]
  simp_rw [Pi.mul_apply, exponentialPDF_mul_waitLikelihood_sq hr hs h₂]
  rw [lintegral_const_mul _ (measurable_waitPDF (2 * s - r)),
    lintegral_exponentialPDF_eq_one h₂, mul_one]

variable {I : Type*} [Fintype I]

noncomputable def exponentialWaitProductLikelihood (r s : I → ℝ) (t : I → ℝ) : ℝ :=
  ∏ i, exponentialWaitLikelihood (r i) (s i) (t i)

theorem exponentialWaitProductLikelihood_nonneg {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (t : I → ℝ) :
    0 ≤ exponentialWaitProductLikelihood r s t :=
  prod_nonneg fun i _ => exponentialWaitLikelihood_nonneg (hr i) (hs i) _

theorem measurable_exponentialWaitProductLikelihood (r s : I → ℝ) :
    Measurable (exponentialWaitProductLikelihood r s) := by
  unfold exponentialWaitProductLikelihood
  exact Finset.measurable_fun_prod _ fun i _ =>
    (measurable_exponentialWaitLikelihood (r i) (s i)).comp (measurable_pi_apply i)

theorem pi_expMeasure_eq_withDensity_waitProductLikelihood {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    (Measure.pi fun i => expMeasure (s i)) =
      (Measure.pi fun i => expMeasure (r i)).withDensity
        (fun t => ENNReal.ofReal (exponentialWaitProductLikelihood r s t)) := by
  let L i t := ENNReal.ofReal (exponentialWaitLikelihood (r i) (s i) t)
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  let : ∀ i, IsProbabilityMeasure (expMeasure (s i)) :=
    fun i => isProbabilityMeasure_expMeasure (hs i)
  have h i : expMeasure (s i) = (expMeasure (r i)).withDensity (L i) :=
    expMeasure_eq_withDensity_waitLikelihood (hr i) (hs i)
  let : ∀ i, SigmaFinite ((expMeasure (r i)).withDensity (L i)) := fun i => by
    rw [← h i]
    infer_instance
  simp_rw [h]
  rw [pi_withDensity (fun i => (measurable_exponentialWaitLikelihood (r i) (s i)).ennreal_ofReal
    |>.aemeasurable)]
  congr 1
  funext t
  exact (ENNReal.ofReal_prod_of_nonneg
    (fun i _ => exponentialWaitLikelihood_nonneg (hr i) (hs i) (t i))).symm

theorem lintegral_exponentialWaitProductLikelihood_sq {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (h₂ : ∀ i, 0 < 2 * s i - r i) :
    (∫⁻ t, ENNReal.ofReal ((exponentialWaitProductLikelihood r s t) ^ 2)
      ∂Measure.pi (fun i => expMeasure (r i))) =
      ENNReal.ofReal (∏ i, (s i) ^ 2 / (r i * (2 * s i - r i))) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have hPoint (t : I → ℝ) : ENNReal.ofReal ((exponentialWaitProductLikelihood r s t) ^ 2) =
      ∏ i, ENNReal.ofReal ((exponentialWaitLikelihood (r i) (s i) (t i)) ^ 2) := by
    rw [exponentialWaitProductLikelihood, ← Finset.prod_pow,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => sq_nonneg _)]
  simp_rw [hPoint]
  rw [lintegral_fintype_prod_eq_prod (fun i =>
    (((measurable_exponentialWaitLikelihood (r i) (s i)).pow_const 2).ennreal_ofReal).aemeasurable)]
  simp_rw [lintegral_exponentialWaitLikelihood_sq (hr _) (hs _) (h₂ _)]
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (hr i).le (h₂ i).le))).symm

theorem rnDeriv_pi_expMeasure_eq_waitProductLikelihood {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    (Measure.pi (fun i => expMeasure (s i))).rnDeriv
        (Measure.pi (fun i => expMeasure (r i))) =ᵐ[Measure.pi fun i => expMeasure (r i)]
      fun t => ENNReal.ofReal (exponentialWaitProductLikelihood r s t) := by
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  rw [pi_expMeasure_eq_withDensity_waitProductLikelihood hr hs]
  exact Measure.rnDeriv_withDensity _
    (measurable_exponentialWaitProductLikelihood r s).ennreal_ofReal

theorem exponentialWaitProductLikelihood_chiSquare {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (h₂ : ∀ i, 0 < 2 * s i - r i) :
    (∫ t, (exponentialWaitProductLikelihood r s t - 1) ^ 2
      ∂Measure.pi (fun i => expMeasure (r i))) =
      (∏ i, (s i) ^ 2 / (r i * (2 * s i - r i))) - 1 := by
  let μ := Measure.pi fun i => expMeasure (r i)
  let ν := Measure.pi fun i => expMeasure (s i)
  let L := exponentialWaitProductLikelihood r s
  let C := ∏ i, (s i) ^ 2 / (r i * (2 * s i - r i))
  let : ∀ i, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  let : ∀ i, IsProbabilityMeasure (expMeasure (s i)) :=
    fun i => isProbabilityMeasure_expMeasure (hs i)
  have hC : 0 ≤ C := prod_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (hr i).le (h₂ i).le)
  have hL : Measurable L := measurable_exponentialWaitProductLikelihood r s
  have hLpos (t : I → ℝ) : 0 ≤ L t := exponentialWaitProductLikelihood_nonneg hr hs t
  have hMean : ∫⁻ t, ENNReal.ofReal (L t) ∂μ = 1 := by
    have h := congrArg (fun μ : Measure (I → ℝ) => μ Set.univ)
      (pi_expMeasure_eq_withDensity_waitProductLikelihood hr hs)
    change ν Set.univ = (μ.withDensity (fun t => ENNReal.ofReal (L t))) Set.univ at h
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hSq : ∫⁻ t, ENNReal.ofReal ((L t) ^ 2) ∂μ = ENNReal.ofReal C :=
    lintegral_exponentialWaitProductLikelihood_sq hr hs h₂
  have hI : Integrable L μ := by
    have h := integrable_toReal_of_lintegral_ne_top hL.ennreal_ofReal.aemeasurable
      (show (∫⁻ t, ENNReal.ofReal (L t) ∂μ) ≠ ∞ by rw [hMean]; exact ENNReal.one_ne_top)
    exact h.congr (Filter.Eventually.of_forall fun t => ENNReal.toReal_ofReal (hLpos t))
  have hI₂ : Integrable (fun t => (L t) ^ 2) μ := by
    have h := integrable_toReal_of_lintegral_ne_top (hL.pow_const 2).ennreal_ofReal.aemeasurable
      (show (∫⁻ t, ENNReal.ofReal ((L t) ^ 2) ∂μ) ≠ ∞ by rw [hSq]; exact ENNReal.ofReal_ne_top)
    exact h.congr (Filter.Eventually.of_forall fun _ => ENNReal.toReal_ofReal (sq_nonneg _))
  have hM : (∫ t, L t ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hLpos)
      hI.aestronglyMeasurable, hMean, ENNReal.toReal_one]
  have hS : (∫ t, (L t) ^ 2 ∂μ) = C := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hI₂.aestronglyMeasurable, hSq, ENNReal.toReal_ofReal hC]
  change (∫ t, (L t - 1) ^ 2 ∂μ) = C - 1
  have he : (fun t : I → ℝ => (L t - 1) ^ 2) =
      (fun t => (L t) ^ 2 - 2 * L t) + (fun _ => 1) := by
    funext t
    simp only [Pi.add_apply]
    ring
  have hsub : Integrable (fun t => (L t) ^ 2 - 2 * L t) μ := hI₂.sub (hI.const_mul 2)
  rw [he]
  change (∫ t, ((L t) ^ 2 - 2 * L t) + (1 : ℝ) ∂μ) = _
  rw [integral_add hsub (integrable_const _)]
  rw [integral_sub hI₂ (hI.const_mul 2), integral_const_mul, hM, hS, integral_const,
    probReal_univ, one_smul]
  ring

theorem pi_expMeasure_chiSquare {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (h₂ : ∀ i, 0 < 2 * s i - r i) :
    let μ := Measure.pi fun i => expMeasure (r i)
    let ν := Measure.pi fun i => expMeasure (s i)
    (∫ t, ((ν.rnDeriv μ t).toReal - 1) ^ 2 ∂μ) =
      (∏ i, (s i) ^ 2 / (r i * (2 * s i - r i))) - 1 := by
  refine (integral_congr_ae ?_).trans (exponentialWaitProductLikelihood_chiSquare hr hs h₂)
  filter_upwards [rnDeriv_pi_expMeasure_eq_waitProductLikelihood hr hs] with t ht
  rw [ht, ENNReal.toReal_ofReal (exponentialWaitProductLikelihood_nonneg hr hs t)]

theorem pi_expMeasure_chiSquare_le_exp_sum_sq {r s : I → ℝ}
    (hr : ∀ i, 0 < r i) (hinc : ∀ i, r i ≤ s i) :
    let μ := Measure.pi fun i => expMeasure (r i)
    let ν := Measure.pi fun i => expMeasure (s i)
    (∫ t, ((ν.rnDeriv μ t).toReal - 1) ^ 2 ∂μ) ≤
      Real.exp (∑ i, ((s i - r i) / r i) ^ 2) - 1 := by
  have hs (i : I) : 0 < s i := (hr i).trans_le (hinc i)
  have h₂ (i : I) : 0 < 2 * s i - r i := by
    linarith [hinc i, hr i]
  dsimp only
  rw [pi_expMeasure_chiSquare hr hs h₂]
  apply sub_le_sub_right
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · intro i _
    exact div_nonneg (sq_nonneg _) (mul_nonneg (hr i).le (h₂ i).le)
  · intro i _
    have he : (s i) ^ 2 / (r i * (2 * s i - r i)) =
        1 + (s i - r i) ^ 2 / (r i * (2 * s i - r i)) := by
      have hd := mul_ne_zero (hr i).ne' (h₂ i).ne'
      calc
        _ = (r i * (2 * s i - r i) + (s i - r i) ^ 2) / (r i * (2 * s i - r i)) := by
          congr 1
          ring
        _ = _ := by rw [add_div, div_self hd]
    have hDen : (r i) ^ 2 ≤ r i * (2 * s i - r i) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith [hinc i]) (hr i).le
    have hFrac : (s i - r i) ^ 2 / (r i * (2 * s i - r i)) ≤
        ((s i - r i) / r i) ^ 2 := by
      rw [div_pow]
      apply (div_le_div_iff₀ (mul_pos (hr i) (h₂ i)) (pow_pos (hr i) 2)).2
      exact mul_le_mul_of_nonneg_left hDen (sq_nonneg _)
    rw [he]
    have hExp := Real.add_one_le_exp (((s i - r i) / r i) ^ 2)
    exact (add_le_add_right hFrac 1).trans (by simpa only [add_comm] using hExp)

end Rhone.Probability
