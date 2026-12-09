/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.GroundStateDynkin
public import Rhone.Probability.ContinuousPathStoppedTests

/-! # Smooth Wright–Fisher Dynkin identities with bounded stopped-history tests -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Rhone.Probability
open scoped NNReal

theorem IsWrightFisherSelectionMutationInitialLaw.integral_dynkin_mul_stopped_path
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s t : ℝ≥0) (hst : s ≤ t)
    (H : C(ℝ≥0, ℝ) → ℝ) (hH : Measurable H) (B : ℝ) (hB : ∀ w, |H w| ≤ B) :
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t, wfSelectionMutationGenerator sigma theta1 theta2 f
        (w u.toNNReal)) * H (stopContinuousPath s w) ∂P) = 0 := by
  let : IsProbabilityMeasure P := hP.1
  let G := wfSelectionMutationGenerator sigma theta1 theta2 f
  let D (w : C(ℝ≥0, ℝ)) := f (w t) - f (w s) -
    ∫ u in (s : ℝ)..t, G (w u.toNNReal)
  have hG : Continuous G := by
    have hfd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have := hfd.continuous_deriv_one
    have := hfd.continuous
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2 f x)
    simp only [wfSelectionMutationGenerator, wfGenerator]
    fun_prop
  have hJ : Continuous (fun w : C(ℝ≥0, ℝ) => ∫ u in (s : ℝ)..t, G (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => G (w u.toNNReal))
      (hG.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  have hD : Continuous D := by
    exact ((hf.continuous.comp (continuous_eval_const t)).sub
      (hf.continuous.comp (continuous_eval_const s))).sub hJ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hDi : Integrable D P := by
    apply Integrable.of_bound hD.aestronglyMeasurable (C + C + K * |(t : ℝ) - s|)
    filter_upwards [hP.2.2.1] with w hw
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hC _ (hw t)) (hC _ (hw s))))
      (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hK _ (hw _)))
  exact integral_mul_stoppedPath_eq_zero_of_cylinders hDi hP.2.2.1 s
    (hP.martingale_contDiff hf s t hst) H hH B hB

end Rhone.Diffusion
