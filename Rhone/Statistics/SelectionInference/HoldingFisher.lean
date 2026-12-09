/-
Provenance:
  source: https://github.com/leanprover-community/mathlib4
  commit: c55e6e786f49471c72fbddbec5415808896aec1e
  path: Mathlib/Probability/Distributions/Exponential.lean
  license: Apache-2.0
  authors: Claus Clausen, Patrick Massot
  bib: mathlib4_c55e6e786f49
  declarations: Rhone.Statistics.HoldingFisher.holdingLogLikelihood_eq_logPDF
    <- ProbabilityTheory.exponentialPDF_eq
  changes: Adapt only the density-expansion argument to the real log likelihood; the remaining
    holding-clock statements are new.

Copyright (c) 2023 Claus Clausen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claus Clausen, Patrick Massot
-/
module
public import Rhone.Probability.Fisher.KLFinite
public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Coalescent.ContinuousTimeGenealogy.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Fisher information in exponential holding clocks -/

@[expose] public section
namespace Rhone.Statistics.HoldingFisher
open MeasureTheory ProbabilityTheory
open Rhone.Probability.FiniteDivergence
open scoped BigOperators

noncomputable def holdingLogLikelihood (r t : ℝ) : ℝ := Real.log r - r * t

noncomputable def holdingScore (r dr t : ℝ) : ℝ := dr / r * (1 - r * t)

noncomputable def exponentialScoreInformation (r : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t, (deriv (fun s => Real.log (exponentialPDFReal (r s) t)) θ) ^ 2
    ∂expMeasure (r θ)

noncomputable def jumpHoldScoreInformation {α : Type*} [Fintype α]
    (q : ℝ → FiniteLaw α) (r : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ a, (q θ).mass a *
    ∫ t, (deriv (fun s => Real.log (exponentialPDFReal (r s) t * (q s).mass a)) θ) ^ 2
      ∂expMeasure (r θ)

theorem holdingLogLikelihood_eq_logPDF {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    holdingLogLikelihood r t = Real.log (exponentialPDFReal r t) := by
  have hpdf : exponentialPDFReal r t = r * Real.exp (-(r * t)) := by
    simp [exponentialPDFReal, gammaPDFReal, ht, Real.Gamma_one]
  rw [hpdf, Real.log_mul hr.ne' (Real.exp_ne_zero _), Real.log_exp]
  rfl

theorem hasDerivAt_holdingLogLikelihood {r : ℝ → ℝ} {dr θ : ℝ}
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ) (t : ℝ) :
    HasDerivAt (fun s => holdingLogLikelihood (r s) t) (holdingScore (r θ) dr t) θ := by
  unfold holdingLogLikelihood
  convert (hd.log hr.ne').sub (hd.mul_const t) using 1
  unfold holdingScore
  field_simp [hr.ne']

theorem hasDerivAt_logPDF_ae {r : ℝ → ℝ} {dr θ : ℝ}
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ) :
    ∀ᵐ t ∂expMeasure (r θ),
      HasDerivAt (fun s => Real.log (exponentialPDFReal (r s) t))
        (holdingScore (r θ) dr t) θ := by
  filter_upwards [Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure hr] with t ht
  have hpos : ∀ᶠ s in nhds θ, 0 < r s :=
    hd.continuousAt.eventually (lt_mem_nhds hr)
  apply (hasDerivAt_holdingLogLikelihood hr hd t).congr_of_eventuallyEq
  exact hpos.mono fun s hs => (holdingLogLikelihood_eq_logPDF hs ht).symm

theorem holdingScore_integrable {r : ℝ} (hr : 0 < r) (dr : ℝ) :
    Integrable (holdingScore r dr) (expMeasure r) := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hnonneg := Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure hr
  have hid : Integrable (fun t : ℝ => t) (expMeasure r) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_id_expMeasure hr]
    exact ENNReal.ofReal_lt_top
  change Integrable (fun t : ℝ => dr / r * (1 - r * t)) (expMeasure r)
  exact
    ((integrable_const (1 : ℝ)).sub (hid.const_mul r)).const_mul (dr / r)

theorem holdingScore_sq_integrable {r : ℝ} (hr : 0 < r) (dr : ℝ) :
    Integrable (fun t => (holdingScore r dr t) ^ 2) (expMeasure r) := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hn := Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure hr
  have he : ∀ᵐ t ∂expMeasure r,
      ENNReal.ofReal (t ^ 2) = ENNReal.ofReal t * ENNReal.ofReal t := by
    filter_upwards [hn] with t ht
    rw [sq, ENNReal.ofReal_mul ht]
  have ht2 : Integrable (fun t : ℝ => t ^ 2) (expMeasure r) := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => sq_nonneg t)).2 ?_⟩
    rw [lintegral_congr_ae he,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_sq_expMeasure hr]
    finiteness
  have hb : Integrable (fun t : ℝ => 2 * (dr / r) ^ 2 + (2 * dr ^ 2) * t ^ 2)
      (expMeasure r) := by
    exact (integrable_const _).add (ht2.const_mul _)
  refine hb.mono' (by unfold holdingScore; fun_prop) ?_
  filter_upwards [] with t
  have hs : holdingScore r dr t = dr / r - dr * t := by
    unfold holdingScore
    field_simp [hr.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs]
  nlinarith [sq_nonneg (dr / r + dr * t)]

theorem integral_holdingScore {r : ℝ} (hr : 0 < r) (dr : ℝ) :
    (∫ t, holdingScore r dr t ∂expMeasure r) = 0 := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hn := Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure hr
  have hi : Integrable (fun t : ℝ => t) (expMeasure r) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_id_expMeasure hr]
    exact ENNReal.ofReal_lt_top
  have hm : (∫ t : ℝ, t ∂expMeasure r) = r⁻¹ := by
    rw [integral_eq_lintegral_of_nonneg_ae hn measurable_id.aestronglyMeasurable,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_id_expMeasure hr,
      ENNReal.toReal_ofReal (by positivity)]
  change (∫ t : ℝ, dr / r * (1 - r * t) ∂expMeasure r) = 0
  rw [integral_const_mul, integral_sub (integrable_const _) (hi.const_mul r)]
  rw [integral_const_mul, hm]
  simp [hr.ne']

theorem integral_holdingScore_sq {r : ℝ} (hr : 0 < r) (dr : ℝ) :
    (∫ t, (holdingScore r dr t) ^ 2 ∂expMeasure r) = (dr / r) ^ 2 := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hn := Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure hr
  have he : ∀ᵐ t ∂expMeasure r,
      ENNReal.ofReal (t ^ 2) = ENNReal.ofReal t * ENNReal.ofReal t := by
    filter_upwards [hn] with t ht
    rw [sq, ENNReal.ofReal_mul ht]
  have hi : Integrable (fun t : ℝ => t) (expMeasure r) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_id_expMeasure hr]
    exact ENNReal.ofReal_lt_top
  have hi2 : Integrable (fun t : ℝ => t ^ 2) (expMeasure r) := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => sq_nonneg t)).2 ?_⟩
    rw [lintegral_congr_ae he,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_sq_expMeasure hr]
    finiteness
  have hm : (∫ t : ℝ, t ∂expMeasure r) = r⁻¹ := by
    rw [integral_eq_lintegral_of_nonneg_ae hn measurable_id.aestronglyMeasurable,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_id_expMeasure hr,
      ENNReal.toReal_ofReal (by positivity)]
  have hm2 : (∫ t : ℝ, t ^ 2 ∂expMeasure r) = 2 * r⁻¹ * r⁻¹ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg t)
      (by fun_prop), lintegral_congr_ae he,
      Rhone.Coalescent.ContinuousTimeGenealogy.lintegral_sq_expMeasure hr]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)]
  have hpoly (t : ℝ) : (holdingScore r dr t) ^ 2 =
      (dr / r) ^ 2 * (1 - (2 * r) * t + r ^ 2 * t ^ 2) := by
    unfold holdingScore
    ring
  have hlin : Integrable (fun t : ℝ => 1 - (2 * r) * t) (expMeasure r) :=
    (integrable_const _).sub (hi.const_mul (2 * r))
  rw [integral_congr_ae (ae_of_all _ hpoly), integral_const_mul,
    integral_add hlin (hi2.const_mul (r ^ 2)),
    integral_sub (integrable_const _) (hi.const_mul (2 * r)),
    integral_const_mul, integral_const_mul, hm, hm2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp [hr.ne']
  ring

theorem integral_holdingScore_add_sq {r : ℝ} (hr : 0 < r) (dr c : ℝ) :
    (∫ t, (holdingScore r dr t + c) ^ 2 ∂expMeasure r) = (dr / r) ^ 2 + c ^ 2 := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hi := holdingScore_integrable hr dr
  have hi2 := holdingScore_sq_integrable hr dr
  have hpoly (t : ℝ) : (holdingScore r dr t + c) ^ 2 =
      ((holdingScore r dr t) ^ 2 + (2 * c) * holdingScore r dr t) + c ^ 2 := by ring
  have hlin : Integrable (fun t => (holdingScore r dr t) ^ 2 +
      (2 * c) * holdingScore r dr t) (expMeasure r) := hi2.add (hi.const_mul (2 * c))
  rw [integral_congr_ae (ae_of_all _ hpoly),
    integral_add hlin (integrable_const _),
    integral_add hi2 (hi.const_mul (2 * c)), integral_const_mul,
    integral_holdingScore_sq hr dr, integral_holdingScore hr dr]
  simp

theorem exponentialScoreInformation_eq {r : ℝ → ℝ} {dr θ : ℝ}
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ) :
    exponentialScoreInformation r θ = (dr / r θ) ^ 2 := by
  unfold exponentialScoreInformation
  have he := (hasDerivAt_logPDF_ae hr hd).mono fun t ht => congrArg (fun x : ℝ => x ^ 2) ht.deriv
  rw [integral_congr_ae he, integral_holdingScore_sq hr dr]

theorem exponentialScoreInformation_logScale {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    exponentialScoreInformation (fun s => r * Real.exp s) θ = 1 := by
  have hp : 0 < r * Real.exp θ := mul_pos hr (Real.exp_pos θ)
  rw [exponentialScoreInformation_eq (r := fun s => r * Real.exp s) (θ := θ) hp
    ((Real.hasDerivAt_exp θ).const_mul r)]
  simp [hp.ne']

theorem hasDerivAt_jumpHoldLogDensity_ae {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr dq θ : ℝ} (a : α)
    (hr : 0 < r θ) (ha : 0 < (q θ).mass a)
    (hd : HasDerivAt r dr θ) (hq : HasDerivAt (fun s => (q s).mass a) dq θ) :
    ∀ᵐ t ∂expMeasure (r θ),
      HasDerivAt (fun s => Real.log (exponentialPDFReal (r s) t * (q s).mass a))
        (holdingScore (r θ) dr t + dq / (q θ).mass a) θ := by
  have hrpos : ∀ᶠ s in nhds θ, 0 < r s := hd.continuousAt.eventually (lt_mem_nhds hr)
  have hqpos : ∀ᶠ s in nhds θ, 0 < (q s).mass a := hq.continuousAt.eventually (lt_mem_nhds ha)
  filter_upwards [hasDerivAt_logPDF_ae hr hd,
    Rhone.Coalescent.ContinuousTimeGenealogy.ae_nonneg_expMeasure hr] with t ht hn
  apply (ht.add (hq.log ha.ne')).congr_of_eventuallyEq
  filter_upwards [hrpos, hqpos] with s hs hqs
  have hpdf : exponentialPDFReal (r s) t = r s * Real.exp (-(r s * t)) := by
    simp [exponentialPDFReal, gammaPDFReal, hn, Real.Gamma_one]
  exact Real.log_mul (by rw [hpdf]; positivity) hqs.ne' 

theorem jumpHoldScoreInformation_eq {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) :
    jumpHoldScoreInformation q r θ = (dr / r θ) ^ 2 +
      Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ := by
  classical
  have hterm (a : α) :
      (q θ).mass a * (∫ t, (deriv (fun s =>
        Real.log (exponentialPDFReal (r s) t * (q s).mass a)) θ) ^ 2 ∂expMeasure (r θ)) =
        (q θ).mass a * (dr / r θ) ^ 2 + (dq a) ^ 2 / (q θ).mass a := by
    by_cases hp : (q θ).mass a = 0
    · simp [hp]
    have hpos : 0 < (q θ).mass a := lt_of_le_of_ne ((q θ).nonneg a) (Ne.symm hp)
    have he := (hasDerivAt_jumpHoldLogDensity_ae q a hr hpos hd (hq a)).mono
      fun t ht => congrArg (fun x : ℝ => x ^ 2) ht.deriv
    rw [integral_congr_ae he, integral_holdingScore_add_sq hr dr (dq a / (q θ).mass a)]
    field_simp [hp]
  have hfi : Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ =
      ∑ a, (dq a) ^ 2 / (q θ).mass a := by
    unfold Rhone.Probability.Fisher.fisherScore
    exact Finset.sum_congr rfl fun a _ => by rw [(hq a).deriv]
  unfold jumpHoldScoreInformation
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (q θ).total, one_mul, hfi]

theorem jumpHoldScoreInformation_eq_rates {α : Type*} [Fintype α] (q : ℝ → FiniteLaw α)
    {r : ℝ → ℝ} {dr θ : ℝ} (dq : α → ℝ)
    (hr : 0 < r θ) (hd : HasDerivAt r dr θ)
    (hq : ∀ a, HasDerivAt (fun s => (q s).mass a) (dq a) θ) :
    jumpHoldScoreInformation q r θ =
      ∑ a, (dr * (q θ).mass a + r θ * dq a) ^ 2 / ((r θ) ^ 2 * (q θ).mass a) := by
  classical
  have hsumdiff : HasDerivAt (fun s => ∑ a, (q s).mass a) (∑ a, dq a) θ :=
    HasDerivAt.fun_sum fun a _ => hq a
  have hsumconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (∑ a, dq a) θ := by
    simpa only [FiniteLaw.total] using hsumdiff
  have hsum : ∑ a, dq a = 0 := hsumconst.unique (hasDerivAt_const θ (1 : ℝ))
  have hzero (a : α) (ha : (q θ).mass a = 0) : dq a = 0 := by
    have hmin : IsLocalMin (fun s : ℝ => (q s).mass a) θ :=
      Filter.Eventually.of_forall fun s => by simpa [ha] using (q s).nonneg a
    exact hmin.hasDerivAt_eq_zero (hq a)
  have hterm (a : α) :
      (dr * (q θ).mass a + r θ * dq a) ^ 2 / ((r θ) ^ 2 * (q θ).mass a) =
        (q θ).mass a * (dr / r θ) ^ 2 + (2 * dr / r θ) * dq a +
          (dq a) ^ 2 / (q θ).mass a := by
    by_cases hp : (q θ).mass a = 0
    · simp [hp, hzero a hp]
    · field_simp [hp, hr.ne']
      ring
  have htotal : (∑ a, (dr * (q θ).mass a + r θ * dq a) ^ 2 /
      ((r θ) ^ 2 * (q θ).mass a)) =
        (dr / r θ) ^ 2 + ∑ a, (dq a) ^ 2 / (q θ).mass a := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, (q θ).total, hsum]
    simp
  have hfi : Rhone.Probability.Fisher.fisherScore (fun s a => (q s).mass a) θ =
      ∑ a, (dq a) ^ 2 / (q θ).mass a := by
    unfold Rhone.Probability.Fisher.fisherScore
    exact Finset.sum_congr rfl fun a _ => by rw [(hq a).deriv]
  rw [jumpHoldScoreInformation_eq q dq hr hd hq, htotal, hfi]

end Rhone.Statistics.HoldingFisher
