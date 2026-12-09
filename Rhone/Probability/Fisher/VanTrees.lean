/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.KLIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Van Trees inequality for a joint Bayesian density -/

@[expose] public section

namespace Rhone.Probability.Fisher

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure BayesianDensity (μ : Measure Ω) where
  density : ℝ → Ω → ℝ
  derivative : ℝ → Ω → ℝ
  nonneg : ∀ θ x, 0 ≤ density θ x
  measurable : Measurable (fun z : ℝ × Ω => density z.1 z.2)
  hasDeriv : ∀ θ x, HasDerivAt (fun t => density t x) (derivative θ x) θ
  mass_inner_integrable : ∀ x, Integrable (fun θ => density θ x)
  marginal_integrable : Integrable (fun x => ∫ θ, density θ x) μ
  normalization : (∫ x, (∫ θ, density θ x) ∂μ) = 1
  information_inner_integrable : ∀ x, Integrable (fun θ => derivative θ x ^ 2 / density θ x)
  information_integrable : Integrable (fun x => ∫ θ, derivative θ x ^ 2 / density θ x) μ

structure BayesianEstimatorRegular (M : BayesianDensity μ) (T : Ω → ℝ) : Prop where
  measurable : Measurable T
  error_integrable : ∀ x, Integrable (fun θ => (T x - θ) * M.density θ x)
  cross_integrable : ∀ x, Integrable (fun θ => (T x - θ) * M.derivative θ x)
  risk_inner_integrable : ∀ x, Integrable (fun θ => (T x - θ) ^ 2 * M.density θ x)
  risk_integrable : Integrable (fun x => ∫ θ, (T x - θ) ^ 2 * M.density θ x) μ

noncomputable def bayesRisk (M : BayesianDensity μ) (T : Ω → ℝ) : ℝ :=
  ∫ x, (∫ θ, (T x - θ) ^ 2 * M.density θ x) ∂μ

noncomputable def jointScoreInformation (M : BayesianDensity μ) : ℝ :=
  ∫ x, fisherScoreIntegral (μ := volume) (fun t θ => M.density (θ + t) x) 0 ∂μ

theorem vanTrees_joint (M : BayesianDensity μ) (T : Ω → ℝ)
    (hT : BayesianEstimatorRegular M T) :
    1 ≤ bayesRisk M T * jointScoreInformation M := by
  have hzero (θ : ℝ) (x : Ω) (hq : M.density θ x = 0) : M.derivative θ x = 0 := by
    have hmin : IsLocalMin (fun t => M.density t x) θ :=
      Filter.Eventually.of_forall fun t => by simpa [hq] using M.nonneg t x
    exact (M.hasDeriv θ x).deriv.symm.trans hmin.deriv_eq_zero
  have hcross (x : Ω) :
      (∫ θ, (T x - θ) * M.derivative θ x) = ∫ θ, M.density θ x := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun θ => T x - θ) (u' := fun _ => (-1 : ℝ))
      (v := fun θ => M.density θ x) (v' := fun θ => M.derivative θ x)
      (fun θ _ => by simpa only [id_eq] using (hasDerivAt_id θ).const_sub (T x))
      (fun θ _ => M.hasDeriv θ x)
      (hT.cross_integrable x)
      ((M.mass_inner_integrable x).const_mul' (-1))
      (hT.error_integrable x)
    simpa only [neg_one_mul, integral_neg, neg_neg] using h
  have hpoint (t θ : ℝ) (x : Ω) :
      0 ≤ t ^ 2 * ((T x - θ) ^ 2 * M.density θ x) -
        2 * t * ((T x - θ) * M.derivative θ x) +
        M.derivative θ x ^ 2 / M.density θ x := by
    by_cases hq : M.density θ x = 0
    · simp [hq, hzero θ x hq]
    · have hsq : 0 ≤ (t * (T x - θ) * M.density θ x - M.derivative θ x) ^ 2 /
          M.density θ x := div_nonneg (sq_nonneg _) (M.nonneg θ x)
      convert hsq using 1
      field_simp [hq]
      ring
  have hinner (t : ℝ) (x : Ω) :
      0 ≤ t ^ 2 * (∫ θ, (T x - θ) ^ 2 * M.density θ x) -
        2 * t * (∫ θ, M.density θ x) +
        ∫ θ, M.derivative θ x ^ 2 / M.density θ x := by
    have h := integral_nonneg (μ := volume)
      (f := fun θ : ℝ => t ^ 2 * ((T x - θ) ^ 2 * M.density θ x) -
        2 * t * ((T x - θ) * M.derivative θ x) +
        M.derivative θ x ^ 2 / M.density θ x) (fun θ => hpoint t θ x)
    rw [integral_add ((hT.risk_inner_integrable x).const_mul (t ^ 2) |>.sub'
      ((hT.cross_integrable x).const_mul (2 * t))) (M.information_inner_integrable x),
      integral_sub ((hT.risk_inner_integrable x).const_mul (t ^ 2))
        ((hT.cross_integrable x).const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hcross x] at h
    exact h
  have houter (t : ℝ) :
      0 ≤ bayesRisk M T * (t * t) + (-2) * t +
        ∫ x, (∫ θ, M.derivative θ x ^ 2 / M.density θ x) ∂μ := by
    have h := integral_nonneg (μ := μ)
      (f := fun x : Ω => t ^ 2 * (∫ θ, (T x - θ) ^ 2 * M.density θ x) -
        2 * t * (∫ θ, M.density θ x) +
        ∫ θ, M.derivative θ x ^ 2 / M.density θ x) (fun x => hinner t x)
    rw [integral_add ((hT.risk_integrable.const_mul (t ^ 2)).sub'
      (M.marginal_integrable.const_mul (2 * t))) M.information_integrable,
      integral_sub (hT.risk_integrable.const_mul (t ^ 2))
        (M.marginal_integrable.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, M.normalization] at h
    dsimp [bayesRisk]
    nlinarith only [h]
  have hinfo : jointScoreInformation M =
      ∫ x, (∫ θ, M.derivative θ x ^ 2 / M.density θ x) ∂μ := by
    unfold jointScoreInformation fisherScoreIntegral
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun θ => by
        have hd : HasDerivAt (fun t => M.density (θ + t) x) (M.derivative θ x) 0 := by
          simpa only [Function.comp_apply, mul_one, id_eq] using!
            (M.hasDeriv θ x).comp_of_eq 0
            ((hasDerivAt_id (0 : ℝ)).const_add θ) (by simp)
        simp [hd.deriv]
  rw [hinfo]
  have hd := discrim_le_zero houter
  dsimp [discrim] at hd
  nlinarith only [hd]

end Rhone.Probability.Fisher
