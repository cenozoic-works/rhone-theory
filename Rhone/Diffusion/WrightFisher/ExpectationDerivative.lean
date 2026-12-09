/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.StationaryPathLaw

/-! # Time derivative of polynomial expectations under the selected Wright–Fisher path law -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Rhone.Probability Filter Set Polynomial
open scoped NNReal ENNReal BoundedContinuousFunction Topology

theorem IsWrightFisherSelectionMutationInitialLaw.hasDerivAt_polynomial_expectation
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (p : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => ∫ w, p.eval (w u.toNNReal) ∂Q)
      (∫ w, wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z)
        (w t.toNNReal) ∂Q) t := by
  let : IsProbabilityMeasure Q := hQ.1
  let G : ℝ → ℝ := wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z)
  have hG : Continuous G := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  let F : C(ℝ≥0, ℝ) → ℝ → ℝ := fun w u => G (clampUnit (w u.toNNReal))
  have hF : Continuous (Function.uncurry F) :=
    hG.comp (continuous_clampUnit.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hFb (w : C(ℝ≥0, ℝ)) (u : ℝ) : ‖F w u‖ ≤ C := hC _ (clampUnit_mem _)
  have hF' (u : ℝ) : Continuous (fun w => F w u) :=
    hF.comp (continuous_id.prodMk continuous_const)
  let a : ℝ → ℝ := fun u => ∫ w, F w u ∂Q
  have ha : Continuous a := by
    refine continuous_of_dominated (fun u => (hF' u).aestronglyMeasurable)
      (fun u => Eventually.of_forall fun w => hFb w u) (integrable_const C) ?_
    exact Eventually.of_forall fun w => hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hp (u : ℝ≥0) : Integrable (fun w => p.eval (w u)) Q := by
    apply Integrable.of_bound (p.continuous.comp (continuous_eval_const u)).aestronglyMeasurable B
    filter_upwards [hQ.2.2.1] with w hw
    exact hB _ (hw u)
  have heq (u : ℝ) (hu : 0 ≤ u) :
      (∫ w, p.eval (w u.toNNReal) ∂Q) = (∫ w, p.eval (w 0) ∂Q) + ∫ v in 0..u, a v := by
    have hm := hQ.2.2.2 _ ⟨p, rfl⟩ 0 u.toNNReal (by positivity) 0
      (fun _ => 0) (fun _ => le_rfl) 1
    simp only [NNReal.coe_zero, Real.coe_toNNReal _ hu, BoundedContinuousFunction.coe_one,
      Pi.one_apply, mul_one] at hm
    have hclamp : (fun w => p.eval (w u.toNNReal) - p.eval (w 0) -
          ∫ v in 0..u, G (w v.toNNReal)) =ᵐ[Q]
        fun w => p.eval (w u.toNNReal) - p.eval (w 0) - ∫ v in 0..u, F w v := by
      filter_upwards [hQ.2.2.1] with w hw
      congr 1
      exact intervalIntegral.integral_congr fun v _ => by simp [F, clampUnit_of_mem (hw _)]
    rw [integral_congr_ae hclamp] at hm
    have hFint : Integrable (fun w => ∫ v in 0..u, F w v) Q := by
      have hcont : Continuous (fun w => ∫ v in 0..u, F w v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F) hF 0 u
      exact Integrable.of_bound hcont.aestronglyMeasurable (C * |u - 0|)
        (Eventually.of_forall fun w =>
          intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hFb w v))
    rw [integral_sub (f := fun w => p.eval (w u.toNNReal) - p.eval (w 0))
      (g := fun w => ∫ v in 0..u, F w v) ((hp u.toNNReal).sub (hp 0)) hFint,
      integral_sub (hp u.toNNReal) (hp 0)] at hm
    have hswap : ∫ w, (∫ v in 0..u, F w v) ∂Q = ∫ v in 0..u, a v := by
      simp_rw [intervalIntegral.integral_of_le hu]
      rw [integral_integral_swap]
      exact Integrable.of_bound hF.aestronglyMeasurable C
        (Eventually.of_forall fun wu => hFb wu.1 wu.2)
    rw [hswap] at hm
    linarith
  have hd := (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).const_add
      (∫ w, p.eval (w 0) ∂Q)
  have hactual : HasDerivAt (fun u : ℝ => ∫ w, p.eval (w u.toNNReal) ∂Q) (a t) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact heq u hu.le
  refine hactual.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards [hQ.2.2.1] with w hw
  exact congrArg G (clampUnit_of_mem (hw _))

end Rhone.Diffusion
