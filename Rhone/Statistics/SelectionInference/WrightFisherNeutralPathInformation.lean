/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherDiffusionSelectionSign
public import Rhone.Diffusion.GeneratorC2
public import Rhone.Diffusion.WrightFisher.PolynomialEigenfunctionRegression
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Expected information on genic selection in a neutral frequency trajectory -/

@[expose] public section
namespace Rhone.Statistics

open Rhone.Diffusion Rhone.Probability MeasureTheory Polynomial Set InformationTheory
open scoped NNReal BoundedContinuousFunction

theorem wfGenic_neutral_mean_heterozygosity {x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x P) (t : ℝ≥0) :
    (∫ w, w t*(1-w t) ∂P) = Real.exp (-(t:ℝ))*(x*(1-x)) := by
  have := hP.isProbabilityMeasure
  let p : ℝ[X] := X*(1-X)
  have hp (y : ℝ) : p.eval y = y*(1-y) := by simp [p]
  have he (z : ℝ) (_ : z ∈ Icc 0 1) : wfSelectionMutationGenerator 0 0 0 (fun y => p.eval y) z =
      -(1:ℝ)*p.eval z := by
    simp only [hp,wfSelectionMutationGenerator,zero_mul,sub_zero,zero_div,add_zero,wfGenerator_mul_one_sub]
    ring
  have h := hP.toInitialLaw.polynomial_eigenfunction_regression p he 0 t t.coe_nonneg
    0 (fun i => i.elim0) (fun i => i.elim0) 1
  have h₀ : (∫ w : C(ℝ≥0,ℝ), w 0*(1-w 0) ∂P) = x*(1-x) := by
    calc _ = ∫ _ : C(ℝ≥0,ℝ), x*(1-x) ∂P := integral_congr_ae (hP.start.mono fun _ h => by rw [h])
         _ = _ := by simp
  simpa [hp,h₀] using h

theorem wfGenic_expected_neutral_path_information {x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x P) (T : ℝ≥0) :
    (∫ w, wfObservedHeterozygosity T w ∂P) = (1-Real.exp (-(T:ℝ)))*(x*(1-x)) := by
  have := hP.isProbabilityMeasure
  let V (u : ℝ) (w : C(ℝ≥0,ℝ)) := w u.toNNReal*(1-w u.toNNReal)
  have hX : Continuous (fun p : ℝ × C(ℝ≥0,ℝ) => p.2 p.1.toNNReal) :=
    continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
  have hV : Continuous (Function.uncurry V) := hX.mul (continuous_const.sub hX)
  have ht : (0:ℝ) ≤ T := T.property
  have hprod : Integrable (Function.uncurry V) ((volume.restrict (uIoc (0:ℝ) T)).prod P) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) T)) := by rw [uIoc_of_le ht]; infer_instance
    apply Integrable.of_bound hV.aestronglyMeasurable 1
    apply (Measure.ae_prod_iff_ae_ae (isClosed_le hV.norm continuous_const).measurableSet).2
    filter_upwards with u
    filter_upwards [hP.mem] with w hw
    have h := hw u.toNNReal
    change ‖w u.toNNReal*(1-w u.toNNReal)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2))]
    nlinarith [sq_nonneg (w u.toNNReal-1/2)]
  change (∫ w, (∫ u in (0:ℝ)..(T:ℝ), V u w) ∂P) = _
  rw [← intervalIntegral_integral_swap hprod]
  calc
    _ = ∫ u in (0:ℝ)..(T:ℝ), Real.exp (-u)*(x*(1-x)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hU : 0 ≤ u := (le_inf (le_refl 0) ht).trans hu.1
      simpa only [V,Real.coe_toNNReal _ hU] using wfGenic_neutral_mean_heterozygosity hP u.toNNReal
    _ = _ := by rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_neg]; simp

theorem wfGenic_neutral_mean_frequency {x : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x P) (T : ℝ≥0) :
    (∫ w, w T ∂P) = x := by
  have := hP.isProbabilityMeasure
  have he (z : ℝ) (_ : z ∈ Icc 0 1) : wfSelectionMutationGenerator 0 0 0
      (fun y => (X : ℝ[X]).eval y) z = -(0:ℝ)*(X : ℝ[X]).eval z := by
    simp [wfSelectionMutationGenerator,wfGenerator_id]
  have h := hP.toInitialLaw.polynomial_eigenfunction_regression X he 0 T T.coe_nonneg
    0 (fun i => i.elim0) (fun i => i.elim0) 1
  simpa [integral_congr_ae hP.start] using h

theorem wfObservedHeterozygosity_bounds (T : ℝ≥0) (w : C(ℝ≥0,ℝ))
    (hw : ∀ u, w u ∈ Icc (0:ℝ) 1) : wfObservedHeterozygosity T w ∈ Icc 0 (T:ℝ) := by
  let V (u : ℝ) := w u.toNNReal*(1-w u.toNNReal)
  have hW := w.continuous.comp continuous_real_toNNReal
  have hV : Continuous V := hW.mul (continuous_const.sub hW)
  constructor
  · exact intervalIntegral.integral_nonneg T.property (fun u _ =>
      mul_nonneg (hw _).1 (sub_nonneg.mpr (hw _).2))
  · have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ => (1:ℝ)) T.property
        (hV.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun u _ => show V u ≤ 1 by unfold V; nlinarith [sq_nonneg (w u.toNNReal-1/2)])
    simpa [wfObservedHeterozygosity,V] using h

private theorem wfSelected_frequency_integrable {x s : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (T : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0,ℝ) => w T) P := by
  have := hP.isProbabilityMeasure
  apply Integrable.of_bound (continuous_eval_const T).aestronglyMeasurable 1
  filter_upwards [hP.mem] with w hw
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hw T).1] using (hw T).2

private theorem wfSelected_occupation_integrable {x s : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (T : ℝ≥0) :
    Integrable (wfObservedHeterozygosity T) P := by
  have := hP.isProbabilityMeasure
  apply Integrable.of_bound (continuous_wfObservedHeterozygosity T).aestronglyMeasurable (T:ℝ)
  filter_upwards [hP.mem] with w hw
  have h := wfObservedHeterozygosity_bounds T w hw
  simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem wfGenic_mean_displacement {x s : ℝ} {P : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P) (T : ℝ≥0) :
    (∫ w, w T ∂P)-x = s*(∫ w, wfObservedHeterozygosity T w ∂P) := by
  have := hP.isProbabilityMeasure
  have hm := hP.martingale (fun y => (X : ℝ[X]).eval y) ⟨X,rfl⟩ 0 T T.coe_nonneg
    0 Fin.elim0 (fun i => i.elim0) (BoundedContinuousFunction.const _ 1)
  have hgen (z : ℝ) : wfSelectionMutationGenerator s 0 0 (fun y => y) z = s*(z*(1-z)) := by
    simp [wfSelectionMutationGenerator,wfGenerator_id]
    ring
  simp only [eval_X,hgen,NNReal.coe_zero,intervalIntegral.integral_const_mul,
    BoundedContinuousFunction.const_apply,mul_one] at hm
  change (∫ w, (w T-w 0)-s*wfObservedHeterozygosity T w ∂P) = 0 at hm
  have hd : Integrable (fun w : C(ℝ≥0,ℝ) => w T-w 0) P :=
    (wfSelected_frequency_integrable hP T).sub (wfSelected_frequency_integrable hP 0)
  rw [integral_sub hd
      ((wfSelected_occupation_integrable hP T).const_mul s),
    integral_sub (wfSelected_frequency_integrable hP T) (wfSelected_frequency_integrable hP 0),
    integral_const_mul,integral_congr_ae hP.start] at hm
  simpa using sub_eq_zero.mp hm

theorem wfGenic_selection_kl {x s r : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw r 0 0 x Q) (T : ℝ≥0) :
    klDiv (P.map (stopContinuousPath T)) (Q.map (stopContinuousPath T)) =
      ENNReal.ofReal ((s-r)^2/2*(∫ w, wfObservedHeterozygosity T w ∂P)) := by
  have := hP.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  let S := stopContinuousPath T
  let L := P.map S
  let M := Q.map S
  have hS : Measurable S := (continuous_stopContinuousPath T).measurable
  have : IsProbabilityMeasure L := ⟨by simp [L,Measure.map_apply hS MeasurableSet.univ]⟩
  have : IsProbabilityMeasure M := ⟨by simp [M,Measure.map_apply hS MeasurableSet.univ]⟩
  let K (w : C(ℝ≥0,ℝ)) := (s-r)*(w T-x)-(s^2-r^2)/2*wfObservedHeterozygosity T w
  have hK : Continuous K := (continuous_const.mul ((continuous_eval_const T).sub continuous_const)).sub
    (continuous_const.mul (continuous_wfObservedHeterozygosity T))
  let g (w : C(ℝ≥0,ℝ)) := ENNReal.ofReal (Real.exp (K w))
  have hg : Measurable g := hK.rexp.measurable.ennreal_ofReal
  have hKS (w : C(ℝ≥0,ℝ)) : K (S w) = K w := by
    have he : (S w) T = w T := congrArg w (min_self T)
    simp only [K,he,S,wfObservedHeterozygosity_stop]
  have hLM : L = M.withDensity g := by
    have h := wfGenic_path_likelihood hQ hP T
    have he : P.map S = (Q.withDensity g).map S := h
    ext A hA
    change (P.map S) A = ((Q.map S).withDensity g) A
    rw [he,Measure.map_apply hS hA,withDensity_apply _ (hS hA),withDensity_apply _ hA,
      setLIntegral_map hA hg hS]
    simp only [g,hKS]
  have hac : L ≪ M := hLM ▸ withDensity_absolutelyContinuous M g
  have hRN : L.rnDeriv M =ᵐ[M] g := by rw [hLM]; exact Measure.rnDeriv_withDensity M hg
  have hll : llr L M =ᵐ[L] K := by
    filter_upwards [hac.ae_le hRN] with w hw
    rw [llr,hw,show g w = ENNReal.ofReal (Real.exp (K w)) from rfl,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp]
  have hXint := wfSelected_frequency_integrable hP T
  have hHint := wfSelected_occupation_integrable hP T
  have hD := hXint.sub (integrable_const x)
  have hKP : Integrable K P := (hD.const_mul (s-r)).sub (hHint.const_mul _)
  have hKL : Integrable K L := (integrable_map_measure hK.aestronglyMeasurable hS.aemeasurable).2
    (by simpa only [Function.comp_def,hKS] using hKP)
  change klDiv L M = _
  rw [klDiv_of_ac_of_integrable hac (hKL.congr hll.symm),integral_congr_ae hll]
  have hInt : (∫ w, K w ∂L) = ∫ w, K w ∂P := by
    change (∫ w, K w ∂P.map S) = _
    rw [integral_map hS.aemeasurable hK.aestronglyMeasurable]
    simp only [hKS]
  rw [hInt,show (∫ w, K w ∂P) = _ from integral_sub (hD.const_mul (s-r)) (hHint.const_mul ((s^2-r^2)/2))]
  rw [integral_const_mul,integral_const_mul,integral_sub hXint (integrable_const x)]
  simp only [integral_const,probReal_univ,one_smul,add_sub_cancel_right]
  rw [wfGenic_mean_displacement hP T]
  congr 1
  ring

theorem wfGenic_neutral_selected_kl {x σ : ℝ} {P Q : Measure C(ℝ≥0,ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x P)
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x Q) (T : ℝ≥0) :
    klDiv (P.map (stopContinuousPath T)) (Q.map (stopContinuousPath T)) =
      ENNReal.ofReal (σ^2/2*((1-Real.exp (-(T:ℝ)))*(x*(1-x)))) := by
  rw [wfGenic_selection_kl hP hQ T,wfGenic_expected_neutral_path_information hP T]
  simp

end Rhone.Statistics
