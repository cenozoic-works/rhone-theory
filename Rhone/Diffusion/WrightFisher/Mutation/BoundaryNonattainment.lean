/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.Boundary.ContinuousCylinderDriftMaximal

/-!
# C2 crossing bounds for Wright–Fisher mutation-boundary nonattainment -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.contDiff_crossing_probability_le
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (hc : 0 ≤ c)
    (hNonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f z)
    (hA : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      wfSelectionMutationGenerator s theta1 theta2 f z ≤ c)
    (T : ℝ≥0) (eps : ℝ) (heps : 0 < eps) :
    P {w | ∃ t : ℝ≥0, t ≤ T ∧ eps < f (w t)} ≤
      ENNReal.ofReal ((f x + c * T) / eps) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let A := wfSelectionMutationGenerator s theta1 theta2 f
  have hfc : Continuous f := hf.continuous
  have hAc : Continuous A := by
    have hd : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) f from hf) |>.2.2
    have hdc : Continuous (deriv f) := hd.continuous
    have hd2 := continuous_deriv_deriv_of_contDiff_two hf
    change Continuous (fun z => z * (1-z) / 2 * deriv (deriv f) z +
      (s*z*(1-z)+(theta1*(1-z)-theta2*z)/2) * deriv f z)
    fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc.continuousOn
  have hfi (t : ℝ≥0) : Integrable (fun w : E => f (w t)) P := by
    apply Integrable.mono' (integrable_const |B|)
      (hfc.comp (continuous_eval_const t)).aestronglyMeasurable
    filter_upwards [hP.mem] with w hw
    exact (hB (w t) (hw t)).trans (le_abs_self B)
  have hDrift (a b : ℝ≥0) (hab : a ≤ b)
      (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ a)
      (h : (Fin k → ℝ) →ᵇ ℝ) (hh : ∀ z, 0 ≤ h z) :
      (∫ w : E, (f (w b)-f (w a))*h (fun j => w (r j)) ∂P) ≤
        c * ((b : ℝ)-a) * ∫ w, h (fun j => w (r j)) ∂P := by
    let H : E → ℝ := fun w => h (fun j => w (r j))
    let J : E → ℝ := fun w => ∫ u in (a : ℝ)..b, A (w u.toNNReal)
    have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
    have hHb : ∀ᵐ w ∂P, ‖H w‖ ≤ ‖h‖ := ae_of_all _ fun _ => h.norm_coe_le_norm _
    have hHi : Integrable H P := Integrable.of_bound hHc.aestronglyMeasurable ‖h‖ hHb
    have hJc : Continuous J :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => A (w u.toNNReal))
        (hAc.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    have hJi : Integrable J P := by
      apply Integrable.mono' (integrable_const (|D| * |(b : ℝ)-a|)) hJc.aestronglyMeasurable
      filter_upwards [hP.mem] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    have hDelta : Integrable (fun w : E => (f (w b)-f (w a))*H w) P := by
      simpa only [Pi.sub_apply] using
        ((hfi b).sub (hfi a)).mul_bdd hHc.aestronglyMeasurable hHb
    have hJH := hJi.mul_bdd hHc.aestronglyMeasurable hHb
    have hm := hP.martingale_contDiff hf a b hab k r hr h
    have hzero : (∫ w, ((f (w b)-f (w a))*H w - J w*H w) ∂P) = 0 := by
      simpa only [H, J, A, sub_mul] using hm
    rw [integral_sub hDelta hJH] at hzero
    have hp : ∀ᵐ w ∂P, J w * H w ≤ (c * ((b : ℝ)-a)) * H w := by
      filter_upwards [hP.mem] with w hw
      apply mul_le_mul_of_nonneg_right _ (hh _)
      have hJint : IntervalIntegrable (fun u : ℝ => A (w u.toNNReal)) volume a b :=
        (hAc.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
      have hi := intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hab)
        hJint (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume a b)
        (fun u _ => hA _ (hw _))
      simpa only [J, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
    have hi := integral_mono_ae hJH (hHi.const_mul (c * ((b : ℝ)-a))) hp
    rw [integral_const_mul] at hi
    change (∫ w, (f (w b)-f (w a))*H w ∂P) ≤ _
    linarith
  let e : C(ℝ, Fin 1 → ℝ) := ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩
  let F : E → C(ℝ≥0, Fin 1 → ℝ) := fun w => e.comp w
  have hFc : Continuous F := e.continuous_postcomp
  let Q : Measure C(ℝ≥0, Fin 1 → ℝ) := P.map F
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let S : (Fin 1 → ℝ) → ℝ := fun z => f (z 0)
  have hSc : Continuous S := hfc.comp (continuous_apply 0)
  have hNonnegQ : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, 0 ≤ S (w t) := by
    have hset : MeasurableSet {w : C(ℝ≥0, Fin 1 → ℝ) | ∀ t : ℝ≥0, 0 ≤ S (w t)} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Ici.preimage
        (hSc.comp (continuous_eval_const t))).measurableSet
    apply (ae_map_iff hFc.measurable.aemeasurable hset).2
    filter_upwards [hP.mem] with w hw
    exact fun t => hNonneg _ (hw t)
  have hStartQ : ∀ᵐ w ∂Q, S (w 0) = f x := by
    apply (ae_map_iff hFc.measurable.aemeasurable
      ((isClosed_eq (hSc.comp (continuous_eval_const 0)) continuous_const).measurableSet)).2
    filter_upwards [hP.start] with w hw
    change f (w 0) = f x
    rw [hw]
  have hIntQ (t : ℝ≥0) : Integrable (fun w => S (w t)) Q := by
    apply (integrable_map_measure (hSc.comp (continuous_eval_const t)).aestronglyMeasurable
      hFc.measurable.aemeasurable).2
    exact hfi t
  have hDriftQ (a b : ℝ≥0) (hab : a ≤ b) (k : ℕ)
      (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ a)
      (h : (Fin k → Fin 1 → ℝ) →ᵇ ℝ) (hh : ∀ z, 0 ≤ h z) :
      (∫ w, (S (w b)-S (w a))*h (fun j => w (r j)) ∂Q) ≤
        c * ((b : ℝ)-a) * ∫ w, h (fun j => w (r j)) ∂Q := by
    let v : C((Fin k → ℝ), (Fin k → Fin 1 → ℝ)) :=
      ⟨fun z j _ => z j, continuous_pi fun j => continuous_pi fun _ => continuous_apply j⟩
    have hc1 : Continuous (fun w : C(ℝ≥0, Fin 1 → ℝ) =>
      (S (w b)-S (w a))*h (fun j => w (r j))) := by fun_prop
    have hc2 : Continuous (fun w : C(ℝ≥0, Fin 1 → ℝ) => h (fun j => w (r j))) := by fun_prop
    change (∫ w, (S (w b)-S (w a))*h (fun j => w (r j)) ∂P.map F) ≤
      c * ((b : ℝ)-a) * ∫ w, h (fun j => w (r j)) ∂P.map F
    rw [integral_map hFc.measurable.aemeasurable hc1.aestronglyMeasurable,
      integral_map hFc.measurable.aemeasurable hc2.aestronglyMeasurable]
    exact hDrift a b hab k r hr (h.compContinuous v) (fun z => hh _)
  have hbound := cylinder_additive_drift_crossing_probability_le
    (P := Q) inferInstance S hSc (f x) c hc hNonnegQ hStartQ hIntQ hDriftQ T eps heps
  change (P.map F) {w | ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} ≤ _ at hbound
  have hAm : MeasurableSet {w : C(ℝ≥0, Fin 1 → ℝ) |
      ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} := by
    have hclosed : IsClosed {w : C(ℝ≥0, Fin 1 → ℝ) |
        ∀ t : Icc (0 : ℝ≥0) T, S (w t) ≤ eps} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le
        (hSc.comp (continuous_eval_const (t : ℝ≥0))) continuous_const
    have heq : {w : C(ℝ≥0, Fin 1 → ℝ) | ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} =
        {w : C(ℝ≥0, Fin 1 → ℝ) | ∀ t : Icc (0 : ℝ≥0) T, S (w t) ≤ eps}ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_le, Subtype.exists, mem_Icc,
        exists_prop]
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ⟨zero_le, ht⟩, h⟩
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht.2, h⟩
    rw [heq]
    exact hclosed.measurableSet.compl
  rw [Measure.map_apply hFc.measurable hAm] at hbound
  exact hbound

end Rhone.Diffusion
