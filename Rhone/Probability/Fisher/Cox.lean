/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.FinitePoissonCounts
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Cox count likelihoods with observed random exposure -/

@[expose] public section

namespace Rhone.Probability.Fisher

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def coxCountKernel (θ : ℝ) : Kernel ℝ≥0 ℕ :=
  { toFun := fun a => poissonMeasure (⟨Real.exp θ, (Real.exp_pos θ).le⟩ * a)
    measurable' := measurable_poissonMeasure.comp (measurable_const.mul measurable_id) }

instance coxCountKernel_isMarkovKernel (θ : ℝ) : IsMarkovKernel (coxCountKernel θ) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

noncomputable def coxCountLaw (ρ : Measure ℝ≥0) (θ : ℝ) : Measure (ℝ≥0 × ℕ) :=
  ρ ⊗ₘ coxCountKernel θ

instance coxCountLaw_isProbabilityMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (θ : ℝ) : IsProbabilityMeasure (coxCountLaw ρ θ) := by
  unfold coxCountLaw
  infer_instance

noncomputable def coxLogRatio (t : ℝ) (z : ℝ≥0 × ℕ) : ℝ :=
  t * (z.2 : ℝ) - (Real.exp t - 1) * (z.1 : ℝ)

noncomputable def coxScore (z : ℝ≥0 × ℕ) : ℝ := (z.2 : ℝ) - (z.1 : ℝ)

noncomputable def coxInformation (ρ : Measure ℝ≥0) : ℝ := ∫ a, (a : ℝ) ∂ρ

theorem coxScore_conditional_moments (a : ℝ≥0) :
    Integrable (fun n : ℕ => coxScore (a, n) ^ 2) (poissonMeasure a) ∧
      (∫ n : ℕ, coxScore (a, n) ∂poissonMeasure a) = 0 ∧
      (∫ n : ℕ, coxScore (a, n) ^ 2 ∂poissonMeasure a) = (a : ℝ)
 := by
  have hx := poisson_integrable_count a
  have hx2 := poisson_integrable_count_sq a
  have he (n : ℕ) : coxScore (a, n) ^ 2 =
      (n : ℝ) ^ 2 - 2 * (a : ℝ) * (n : ℝ) + (a : ℝ) ^ 2 := by
    unfold coxScore
    ring
  have hint : Integrable (fun n : ℕ => coxScore (a, n) ^ 2) (poissonMeasure a) := by
    simp_rw [he]
    exact (hx2.sub' (hx.const_mul (2 * (a : ℝ)))).fun_add (integrable_const _)
  refine ⟨hint, ?_, ?_⟩
  · change (∫ n : ℕ, (n : ℝ) - (a : ℝ) ∂poissonMeasure a) = 0
    rw [integral_sub hx (integrable_const _), poisson_integral_count, integral_const]
    simp
  · simp_rw [he]
    rw [integral_add (hx2.sub' (hx.const_mul (2 * (a : ℝ)))) (integrable_const _),
      integral_sub hx2 (hx.const_mul (2 * (a : ℝ))), integral_const_mul,
      poisson_integral_count_sq, poisson_integral_count, integral_const]
    simp only [probReal_univ, one_smul]
    ring

theorem coxCountLaw_eq_withDensity (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (t : ℝ) :
    coxCountLaw ρ t = (coxCountLaw ρ 0).withDensity
      (fun z => ENNReal.ofReal (Real.exp (coxLogRatio t z))) := by
  have hm : Measurable (fun z : ℝ≥0 × ℕ => ENNReal.ofReal (Real.exp (coxLogRatio t z))) := by
    unfold coxLogRatio
    fun_prop
  have hk : coxCountKernel t = (coxCountKernel 0).withDensity
      (fun a n => ENNReal.ofReal (Real.exp (coxLogRatio t (a, n)))) := by
    ext a : 1
    rw [Kernel.withDensity_apply _ hm]
    have hb : coxCountKernel 0 a = poissonMeasure a := by
      have hr : (NNReal.mk (Real.exp 0) (Real.exp_pos 0).le) * a = a := by
        apply NNReal.coe_injective
        change Real.exp 0 * (a : ℝ) = (a : ℝ)
        rw [Real.exp_zero, one_mul]
      exact congrArg poissonMeasure hr
    rw [hb]
    apply Measure.ext_of_singleton
    intro n
    rw [withDensity_apply _ (measurableSet_singleton n), lintegral_singleton]
    change (poissonMeasure (⟨Real.exp t, (Real.exp_pos t).le⟩ * a)) {n} = _
    rw [poissonMeasure_singleton, poissonMeasure_singleton,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have he : Real.exp (-(Real.exp t * (a : ℝ))) * Real.exp t ^ n =
        Real.exp (coxLogRatio t (a, n)) * Real.exp (-(a : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      unfold coxLogRatio
      congr 1
      ring
    calc
      Real.exp (-(Real.exp t * (a : ℝ))) * (Real.exp t * (a : ℝ)) ^ n /
          (n.factorial : ℝ) =
          (Real.exp (-(Real.exp t * (a : ℝ))) * Real.exp t ^ n) *
            (a : ℝ) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring
      _ = Real.exp (coxLogRatio t (a, n)) *
          (Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / (n.factorial : ℝ)) := by rw [he]; ring
  have : IsSFiniteKernel ((coxCountKernel 0).withDensity
      (fun a n => ENNReal.ofReal (Real.exp (coxLogRatio t (a, n))))) := by
    rw [← hk]
    infer_instance
  unfold coxCountLaw
  rw [hk, Measure.compProd_withDensity hm]

theorem hasDerivAt_coxLogRatio_zero (z : ℝ≥0 × ℕ) :
    HasDerivAt (fun t => coxLogRatio t z) (coxScore z) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).mul_const (z.2 : ℝ)
  have he := ((Real.hasDerivAt_exp 0).sub_const 1).mul_const (z.1 : ℝ)
  simpa only [coxLogRatio, coxScore, Real.exp_zero, one_mul, mul_one] using! h.fun_sub he

theorem integrable_coxExposure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    Integrable (fun z : ℝ≥0 × ℕ => (z.1 : ℝ)) (coxCountLaw ρ 0) := by
  unfold coxCountLaw
  refine (Measure.integrable_compProd_iff (by fun_prop)).2 ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun a => by
      simpa only [Prod.fst] using (integrable_const (μ := coxCountKernel 0 a) (a : ℝ))
  · simpa only [integral_const, probReal_univ, one_smul, Real.norm_eq_abs,
      NNReal.abs_eq] using hρ

theorem integral_coxExposure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, (z.1 : ℝ) ∂coxCountLaw ρ 0) = coxInformation ρ := by
  rw [coxCountLaw, Measure.integral_compProd (integrable_coxExposure ρ hρ)]
  simp only [integral_const, probReal_univ, one_smul, coxInformation]

theorem memLp_coxScore (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    MemLp coxScore 2 (coxCountLaw ρ 0) := by
  have hm : Measurable coxScore := by unfold coxScore; fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  unfold coxCountLaw
  refine (Measure.integrable_compProd_iff (hm.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun a => by
      have hb : coxCountKernel 0 a = poissonMeasure a := by
        have hr : (NNReal.mk (Real.exp 0) (Real.exp_pos 0).le) * a = a := by
          apply NNReal.coe_injective
          change Real.exp 0 * (a : ℝ) = (a : ℝ)
          rw [Real.exp_zero, one_mul]
        exact congrArg poissonMeasure hr
      rw [hb]
      exact (coxScore_conditional_moments a).1
  · have he (a : ℝ≥0) :
        (∫ n : ℕ, ‖coxScore (a, n) ^ 2‖ ∂coxCountKernel 0 a) = (a : ℝ) := by
      have hb : coxCountKernel 0 a = poissonMeasure a := by
        have hr : (NNReal.mk (Real.exp 0) (Real.exp_pos 0).le) * a = a := by
          apply NNReal.coe_injective
          change Real.exp 0 * (a : ℝ) = (a : ℝ)
          rw [Real.exp_zero, one_mul]
        exact congrArg poissonMeasure hr
      rw [hb]
      simp only [Real.norm_eq_abs, abs_sq]
      exact (coxScore_conditional_moments a).2.2
    simpa only [he] using hρ

theorem integral_coxScore (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, coxScore z ∂coxCountLaw ρ 0) = 0 := by
  rw [coxCountLaw, Measure.integral_compProd ((memLp_coxScore ρ hρ).integrable (by norm_num))]
  have he (a : ℝ≥0) : (∫ n : ℕ, coxScore (a, n) ∂coxCountKernel 0 a) = 0 := by
    have hb : coxCountKernel 0 a = poissonMeasure a := by
      have hr : (NNReal.mk (Real.exp 0) (Real.exp_pos 0).le) * a = a := by
        apply NNReal.coe_injective
        change Real.exp 0 * (a : ℝ) = (a : ℝ)
        rw [Real.exp_zero, one_mul]
      exact congrArg poissonMeasure hr
    rw [hb]
    exact (coxScore_conditional_moments a).2.1
  simp only [he, integral_zero]

theorem integral_coxScore_sq (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, coxScore z ^ 2 ∂coxCountLaw ρ 0) = coxInformation ρ := by
  rw [coxCountLaw, Measure.integral_compProd (memLp_coxScore ρ hρ).integrable_sq]
  have he (a : ℝ≥0) : (∫ n : ℕ, coxScore (a, n) ^ 2 ∂coxCountKernel 0 a) = (a : ℝ) := by
    have hb : coxCountKernel 0 a = poissonMeasure a := by
      have hr : (NNReal.mk (Real.exp 0) (Real.exp_pos 0).le) * a = a := by
        apply NNReal.coe_injective
        change Real.exp 0 * (a : ℝ) = (a : ℝ)
        rw [Real.exp_zero, one_mul]
      exact congrArg poissonMeasure hr
    rw [hb]
    exact (coxScore_conditional_moments a).2.2
  simp only [he, coxInformation]
end Rhone.Probability.Fisher
