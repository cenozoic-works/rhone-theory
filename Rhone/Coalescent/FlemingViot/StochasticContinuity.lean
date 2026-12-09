/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.CoordinateLaw
public import Rhone.Coalescent.FlemingViot.FirstMoment
public import Rhone.Coalescent.FlemingViot.MomentIdentification
public import Rhone.Probability.Kernel.KernelCoordinateTimeGrid
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Right stochastic continuity of the neutral Λ coordinate law -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Rhone.Probability Filter Topology
open scoped NNReal ENNReal

local notation "I" => Set.Icc (0 : ℝ) 1

variable {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)

theorem integral_lambdaFVIntervalTransition_sq_sub (t : ℝ≥0) (x : I) :
    ∫ y : I, ((y : ℝ) - (x : ℝ)) ^ 2 ∂(lambdaFVIntervalTransition hΛ t x) =
      lambdaFVMoment Λ t x 2 - (x : ℝ) ^ 2 := by
  let μ := lambdaFVIntervalTransition hΛ t x
  have h₁ : Integrable (fun y : I => (y : ℝ)) μ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun y : I => (y : ℝ) ^ 2) μ :=
    (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ y : I, ((y : ℝ) - (x : ℝ)) ^ 2 ∂μ) = _
  simp_rw [show ∀ y : I, ((y : ℝ) - (x : ℝ)) ^ 2 =
    (y : ℝ) ^ 2 - (2 * (x : ℝ)) * (y : ℝ) + (x : ℝ) ^ 2 by intro y; ring]
  have hmul : Integrable (fun y : I => (2 * (x : ℝ)) * (y : ℝ)) μ := h₁.const_mul _
  have hsub : Integrable (fun y : I => (y : ℝ) ^ 2 - (2 * (x : ℝ)) * (y : ℝ)) μ :=
    h₂.sub hmul
  rw [integral_add hsub (integrable_const ((x : ℝ) ^ 2)),
    integral_sub h₂ hmul, integral_const_mul, integral_const]
  change (∫ y : I, (y : ℝ) ^ 2 ∂(lambdaFVIntervalTransition hΛ t x)) -
      (2 * (x : ℝ)) * (∫ y : I, (y : ℝ) ∂(lambdaFVIntervalTransition hΛ t x)) +
      μ.real Set.univ • (x : ℝ) ^ 2 = _
  rw [integral_lambdaFVIntervalTransition_pow, integral_lambdaFVIntervalTransition_id]
  have : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (lambdaFVIntervalTransition hΛ t x))
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

private theorem eventually_lambdaFVMoment_inc_sq_lt (Λ : Measure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ x : I, lambdaFVMoment Λ t x 2 - (x : ℝ) ^ 2 < δ := by
  have hcont : Continuous (fun p : ℝ≥0 × I =>
      lambdaFVMoment Λ p.1 p.2 2 - (p.2 : ℝ) ^ 2) :=
    (continuous_lambdaFVMoment Λ 2).sub ((continuous_subtype_val.comp continuous_snd).pow 2)
  have h (x : I) : ∀ᶠ p : ℝ≥0 × I in 𝓝 (0, x),
      lambdaFVMoment Λ p.1 p.2 2 - (p.2 : ℝ) ^ 2 < δ := by
    have hz : lambdaFVMoment Λ 0 x 2 - (x : ℝ) ^ 2 = 0 := by rw [lambdaFVMoment_at_zero, sub_self]
    have ht : Tendsto (fun p : ℝ≥0 × I =>
        lambdaFVMoment Λ p.1 p.2 2 - (p.2 : ℝ) ^ 2) (𝓝 (0, x)) (𝓝 0) := by
      convert hcont.tendsto (0, x) using 1
      rw [hz]
    exact ht.eventually (gt_mem_nhds hδ)
  simpa using (isCompact_univ (X := I)).eventually_forall_of_forall_eventually
    (P := fun t x => lambdaFVMoment Λ t x 2 - (x : ℝ) ^ 2 < δ) (fun x _ => h x)

theorem lambdaFVCoordinateLaw_right_stochasticallyContinuous (x : I) (s : ℝ≥0) :
    TendstoInMeasure (lambdaFVCoordinateLaw hΛ x) (fun t ω => (ω t : ℝ))
      (𝓝[Set.Ioi s] s) (fun ω => (ω s : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let L := lambdaFVCoordinateLaw hΛ x
  let G (t : ℝ≥0) (ω : ℝ≥0 → I) := ENNReal.ofReal (((ω t : ℝ) - (ω s : ℝ)) ^ 2)
  have hsq : Tendsto (fun t => ∫⁻ ω, G t ω ∂L) (𝓝[Set.Ioi s] s) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro η hη
    by_cases hη' : η = ⊤
    · subst η
      exact Eventually.of_forall fun _ => le_top
    let δ := η.toReal
    have hδ : 0 < δ := ENNReal.toReal_pos hη.ne' hη'
    have hδη : ENNReal.ofReal δ = η := ENNReal.ofReal_toReal hη'
    have htime : Tendsto (fun t : ℝ≥0 => t - s) (𝓝[Set.Ioi s] s) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 => t - s) := continuous_id.sub continuous_const
      have ht := (hc.tendsto s).mono_left (nhdsWithin_le_nhds (s := Set.Ioi s))
      simpa only [tsub_self] using ht
    filter_upwards [htime.eventually (eventually_lambdaFVMoment_inc_sq_lt Λ hδ),
        self_mem_nhdsWithin]
      with t ht hst
    have pair := kernelCoordinateLaw_lintegral_pair (lambdaFVIntervalTransition hΛ) x
      (lambdaFVCoordinateLaw_projective hΛ x) hst
      (F := fun yz => ENNReal.ofReal (((yz.2 : ℝ) - (yz.1 : ℝ)) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp
        ((((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)).pow 2).measurable))
    change (∫⁻ ω, G t ω ∂L) ≤ η
    change (∫⁻ ω, G t ω ∂L) = _ at pair
    rw [pair]
    refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal δ) fun y => ?_) ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_lambdaFVIntervalTransition_sq_sub]
        exact ENNReal.ofReal_le_ofReal (ht y).le
      · have hh : Continuous (fun z : I => ((z : ℝ) - (y : ℝ)) ^ 2) :=
          (continuous_subtype_val.sub continuous_const).pow 2
        exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ae_of_all _ fun _ => sq_nonneg _
    · rw [lintegral_const, measure_univ, mul_one, hδη]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t => (∫⁻ ω, G t ω ∂L) / ENNReal.ofReal (ε ^ 2))
      (𝓝[Set.Ioi s] s) (𝓝 0) from ?_) (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun t => ?_)
  · simpa using ENNReal.Tendsto.div_const hsq
      (Or.inr (show ENNReal.ofReal (ε ^ 2) ≠ 0 by positivity))
  · have hm : Measurable (G t) := ENNReal.continuous_ofReal.measurable.comp
      ((((measurable_subtype_coe.comp (measurable_pi_apply t)).sub
        (measurable_subtype_coe.comp (measurable_pi_apply s))).pow_const 2))
    refine (measure_mono (t := {ω | ENNReal.ofReal (ε ^ 2) ≤ G t ω}) fun ω hω => ?_).trans
      (meas_ge_le_lintegral_div hm.aemeasurable (by positivity) ENNReal.ofReal_ne_top)
    change ε ≤ dist (ω t : ℝ) (ω s : ℝ) at hω
    rw [Real.dist_eq] at hω
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ hε.le hω 2
    simpa only [sq_abs] using h

end Rhone.Coalescent
