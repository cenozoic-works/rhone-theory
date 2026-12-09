/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.ContinuousCylinderLowerAbsorption
public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.KimuraScaleGeometry
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection

/-!
# Absorption at a boundary with no inward mutation -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Rhone.Probability
open scoped NNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_boundary_absorbing_ae
    {sigma theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 theta2 x P)
    (h2 : 0 ≤ theta2) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0 := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨hf, m, M, hm, hM, hg⟩ := kimuraFixationFn_geometry sigma
  let f : C(ℝ, ℝ) := ⟨kimuraFixationFn sigma, hf.continuous⟩
  let F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun w => f.comp w
  have hFc : Continuous F := f.continuous_postcomp
  let Q : Measure C(ℝ≥0, ℝ) := P.map F
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hgen (z : ℝ) :
      wfSelectionMutationGenerator sigma 0 theta2 (kimuraFixationFn sigma) z =
        -(theta2 * z * deriv (kimuraFixationFn sigma) z) / 2 := by
    have hz := wfGeneratorSel_kimuraFixationFn sigma z
    dsimp only [wfSelectionMutationGenerator, wfGeneratorSel] at *
    nlinarith only [hz]
  have hsign (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      wfSelectionMutationGenerator sigma 0 theta2 (kimuraFixationFn sigma) z ≤ 0 := by
    rw [hgen]
    have hd : 0 ≤ deriv (kimuraFixationFn sigma) z := hm.le.trans (hg z hz).1
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg h2 hz.1) hd)) (by norm_num)
  have hqmem : ∀ᵐ v ∂Q, ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1 := by
    have hs : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hFc.measurable.aemeasurable hs).2
    filter_upwards [hP.mem] with w hw
    intro t
    change kimuraFixationFn sigma (w t) ∈ Icc (0 : ℝ) 1
    have hh := hg (w t) (hw t)
    constructor
    · exact (mul_nonneg hm.le (hw t).1).trans hh.2.2.1
    · have hp := mul_nonneg hm.le (sub_nonneg.mpr (hw t).2)
      linarith [hh.2.2.2.2.1]
  have hqSuper : ∀ s t : ℝ≥0, s ≤ t →
      ∀ k : ℕ, ∀ r : Fin k → ℝ≥0, (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∀ z, 0 ≤ h z) →
        (∫ v, (v t - v s) * h (fun j => v (r j)) ∂Q) ≤ 0 := by
    intro s t hst k r hr h hnon
    let c : C((Fin k → ℝ), (Fin k → ℝ)) :=
      ⟨fun z j => kimuraFixationFn sigma (z j),
        continuous_pi fun j => hf.continuous.comp (continuous_apply j)⟩
    have hh := hP.martingale_contDiff hf s t hst k r hr (h.compContinuous c)
    have hc : Continuous (fun v : C(ℝ≥0, ℝ) =>
        (v t - v s) * h (fun j => v (r j))) :=
      ((continuous_eval_const t).sub (continuous_eval_const s)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ v, (v t - v s) * h (fun j => v (r j)) ∂P.map F) ≤ 0
    rw [integral_map hFc.measurable.aemeasurable hc.aestronglyMeasurable]
    let A := wfSelectionMutationGenerator sigma 0 theta2 (kimuraFixationFn sigma)
    let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => kimuraFixationFn sigma (w (r j)))
    let J : C(ℝ≥0, ℝ) → ℝ := fun w =>
      ∫ u in (s : ℝ)..t, A (w u.toNNReal)
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun j => hf.continuous.comp (continuous_eval_const (r j)))
    have hAg : Continuous A := by
      change Continuous (fun z =>
        wfSelectionMutationGenerator sigma 0 theta2 (kimuraFixationFn sigma) z)
      simp_rw [hgen]
      have hd : Continuous (deriv (kimuraFixationFn sigma)) :=
        (hf.deriv' (n := 1)).continuous
      exact ((continuous_const.mul continuous_id).mul hd).neg.div_const 2
    have hJc : Continuous J :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => A (w u.toNNReal))
        (hAg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hAg.continuousOn
    have hgi (v : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ℝ) =>
        kimuraFixationFn sigma (w v)) P := by
      apply Integrable.mono' (integrable_const |B|)
        (hf.continuous.comp (continuous_eval_const v)).aestronglyMeasurable
      filter_upwards [hP.mem] with w hw
      exact (hB (w v) (hw v)).trans (le_abs_self B)
    have hJi : Integrable J P := by
      apply Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable
      filter_upwards [hP.mem] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    have hHb : ∀ᵐ w ∂P, ‖H w‖ ≤ ‖h‖ :=
      ae_of_all _ fun w => h.norm_coe_le_norm _
    have hbaseI := ((hgi t).sub (hgi s)).mul_bdd hHc.aestronglyMeasurable hHb
    have hdefI := (((hgi t).sub (hgi s)).sub hJi).mul_bdd
      hHc.aestronglyMeasurable hHb
    have hcmp : (∫ w, (kimuraFixationFn sigma (w t) -
        kimuraFixationFn sigma (w s)) * H w ∂P) ≤
        ∫ w, (kimuraFixationFn sigma (w t) -
          kimuraFixationFn sigma (w s) - J w) * H w ∂P := by
      apply integral_mono_ae hbaseI hdefI
      filter_upwards [hP.mem] with w hw
      have hJnon : J w ≤ 0 := by
        dsimp only [J]
        rw [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
        exact integral_nonpos_of_ae (ae_of_all _ fun u => hsign _ (hw _))
      apply mul_le_mul_of_nonneg_right _ (hnon _)
      change kimuraFixationFn sigma (w t) - kimuraFixationFn sigma (w s) ≤
        kimuraFixationFn sigma (w t) - kimuraFixationFn sigma (w s) - J w
      linarith only [hJnon]
    have heq : (∫ w, (kimuraFixationFn sigma (w t) -
        kimuraFixationFn sigma (w s) - J w) * H w ∂P) = 0 := by
      simpa only [J, A, H, c, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk] using hh
    change (∫ w, (kimuraFixationFn sigma (w t) -
      kimuraFixationFn sigma (w s)) * H w ∂P) ≤ 0
    exact hcmp.trans_eq heq
  have ha := lower_absorbing_ae_of_coordinate_supermartingale hqmem hqSuper
  have hap := ae_of_ae_map hFc.measurable.aemeasurable ha
  filter_upwards [hap, hP.mem] with w hw hmem
  intro s t hst hs
  have hh := hw s t hst (by
    change kimuraFixationFn sigma (w s) = 0
    rw [hs]
    exact kimuraFixationFn_zero sigma)
  change kimuraFixationFn sigma (w t) = 0 at hh
  have hb := (hg (w t) (hmem t)).2.2.1
  have hnon := (hmem t).1
  have hz : m * w t ≤ m * 0 := by simpa only [hh, mul_zero] using hb
  exact le_antisymm ((mul_le_mul_iff_right₀ hm).mp (by simpa only [mul_comm] using hz)) hnon

theorem IsWrightFisherSelectionMutationDiffusionLaw.upper_boundary_absorbing_ae
    {sigma theta1 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 0 x P)
    (h1 : 0 ≤ theta1) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s = 1 → w t = 1 := by
  have ha := hP.reflect.lower_boundary_absorbing_ae h1
  have hap := ae_of_ae_map continuous_wfSMReflectPath.measurable.aemeasurable ha
  filter_upwards [hap] with w hw
  intro s t hst hs
  have hh := hw s t hst (by change 1 - w s = 0; rw [hs]; ring)
  change 1 - w t = 0 at hh
  linarith only [hh]

end Rhone.Diffusion
