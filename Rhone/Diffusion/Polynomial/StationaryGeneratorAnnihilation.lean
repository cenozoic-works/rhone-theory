/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Generator annihilation by a stationary path marginal -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal

theorem integral_eq_zero_of_stationary_path_defect
    {P : MeasureTheory.Measure C(ℝ≥0, ℝ)} [MeasureTheory.IsProbabilityMeasure P]
    (hsupport : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Set.Icc (0 : ℝ) 1)
    (hstat : ∀ t : ℝ≥0,
      P.map (fun w => w t) = P.map (fun w => w (0 : ℝ≥0)))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hdefect :
      (∫ w, f (w (1 : ℝ≥0)) - f (w (0 : ℝ≥0)) -
        (∫ u in (0 : ℝ)..1, g (w u.toNNReal)) ∂P) = 0) :
    (∫ x, g x ∂(P.map (fun w => w (0 : ℝ≥0)))) = 0 := by
  have hmarg : ∀ (t : ℝ≥0) (F : ℝ → ℝ), Continuous F →
      ∫ w, F (w t) ∂P = ∫ x, F x ∂(P.map (fun w => w (0 : ℝ≥0))) := by
    intro t F hF
    rw [← integral_map (continuous_eval_const t).aemeasurable hF.aestronglyMeasurable,
      hstat t]
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  have hif : ∀ t : ℝ≥0, Integrable (fun w : C(ℝ≥0, ℝ) => f (w t)) P := by
    intro t
    refine Integrable.mono' (integrable_const Bf)
      (hf.comp (continuous_eval_const t)).aestronglyMeasurable ?_
    filter_upwards [hsupport] with w hw
    exact hBf _ (hw t)
  have hjoint : Continuous fun p : C(ℝ≥0, ℝ) × ℝ => g (p.1 p.2.toNNReal) :=
    hg.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hci : Continuous fun w : C(ℝ≥0, ℝ) =>
      ∫ u in (0 : ℝ)..1, g (w u.toNNReal) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => g (w u.toNNReal)) hjoint _ _
  have hii : Integrable (fun w : C(ℝ≥0, ℝ) =>
      ∫ u in (0 : ℝ)..1, g (w u.toNNReal)) P := by
    refine Integrable.mono' (integrable_const (Bg * |(1 : ℝ) - 0|))
      hci.aestronglyMeasurable ?_
    filter_upwards [hsupport] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hBg _ (hw _)
  have e1 := integral_sub ((hif 1).sub (hif 0)) hii
  have e2 := integral_sub (hif 1) (hif 0)
  simp only [Pi.sub_apply] at e1
  rw [e1, e2, hmarg 1 f hf, hmarg 0 f hf,
    sub_self, zero_sub, neg_eq_zero] at hdefect
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  have hprod : Integrable (Function.uncurry fun (w : C(ℝ≥0, ℝ)) (u : ℝ) =>
      g (w u.toNNReal)) (P.prod μ) := by
    refine Integrable.mono' (integrable_const Bg) hjoint.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂(P.prod μ), ∀ t, p.1 t ∈ Icc (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ)).ae hsupport
    filter_upwards [hae] with p hp
    exact hBg _ (hp _)
  have hswap := integral_integral_swap hprod
  have hin : ∀ w : C(ℝ≥0, ℝ), ∫ u in (0 : ℝ)..1, g (w u.toNNReal) =
      ∫ u, g (w u.toNNReal) ∂μ := fun w =>
    intervalIntegral.integral_of_le zero_le_one
  simp_rw [hin] at hdefect
  rw [hswap] at hdefect
  simp_rw [hmarg _ g hg] at hdefect
  rw [integral_const, hμ] at hdefect
  simpa using hdefect

end Rhone.Diffusion
