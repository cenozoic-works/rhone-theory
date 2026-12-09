/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.Boundary.ContinuousCylinderDriftMaximal
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# History-weighted C2 crossing after a deterministic time -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.weighted_shift_contDiff_crossing_probability_le
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (hc : 0 ≤ c)
    (hNonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f z)
    (hA : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      wfSelectionMutationGenerator s theta1 theta2 f z ≤ c)
    (b : ℝ →ᵇ ℝ) (hb0 : ∀ z, 0 ≤ b z) (hb1 : ∀ z, b z ≤ 1)
    (K : ℝ) (hInitial : ∀ z ∈ Set.Icc (0 : ℝ) 1, b z * f z ≤ K)
    (a T : ℝ≥0) (eps : ℝ) (heps : 0 < eps) :
    P {w | ∃ u : ℝ≥0, u ≤ T ∧
      eps < b (w a) * (f (w (a + u)) - f (w a)) + K} ≤
      ENNReal.ofReal ((K + c * T) / eps) := by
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
  let shift : C(ℝ≥0, ℝ≥0) := ⟨fun t => a+t, continuous_const.add continuous_id⟩
  let e0 : C(ℝ, Fin 2 → ℝ) := ⟨fun z => ![z, 0], by fun_prop⟩
  let e1 : C(ℝ, Fin 2 → ℝ) := ⟨fun z => ![0, z], by fun_prop⟩
  let F0 : E → C(ℝ≥0, Fin 2 → ℝ) := fun w => e0.comp (w.comp shift)
  let F1 : E → C(ℝ≥0, Fin 2 → ℝ) := fun w => ContinuousMap.const ℝ≥0 (e1 (w a))
  let F : E → C(ℝ≥0, Fin 2 → ℝ) := fun w => F0 w + F1 w
  have hF0c : Continuous F0 := e0.continuous_postcomp.comp
    (ContinuousMap.continuous_precomp shift)
  have hF1c : Continuous F1 := ContinuousMap.continuous_const'.comp
    (e1.continuous.comp (continuous_eval_const a))
  have hFc : Continuous F := hF0c.add hF1c
  have hFEval (w : E) (t : ℝ≥0) : F w t = ![w (a+t), w a] := by
    ext i
    fin_cases i <;> simp [F, F0, F1, e0, e1, shift]
  let Q : Measure C(ℝ≥0, Fin 2 → ℝ) := P.map F
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let S : (Fin 2 → ℝ) → ℝ := fun z => b (z 1) * (f (z 0)-f (z 1)) + K
  have hSc : Continuous S := by dsimp only [S]; fun_prop
  have hScore (w : E) (t : ℝ≥0) :
      S (F w t) = b (w a)*(f (w (a+t))-f (w a))+K := by
    rw [hFEval]
    rfl
  have hNonnegQ : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, 0 ≤ S (w t) := by
    have hset : MeasurableSet {w : C(ℝ≥0, Fin 2 → ℝ) | ∀ t : ℝ≥0, 0 ≤ S (w t)} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Ici.preimage
        (hSc.comp (continuous_eval_const t))).measurableSet
    apply (ae_map_iff hFc.measurable.aemeasurable hset).2
    filter_upwards [hP.mem] with w hw
    intro t
    rw [hScore]
    have hi := hInitial (w a) (hw a)
    have hh := mul_nonneg (hb0 (w a)) (hNonneg _ (hw (a+t)))
    nlinarith
  have hStartQ : ∀ᵐ w ∂Q, S (w 0) = K := by
    apply (ae_map_iff hFc.measurable.aemeasurable
      ((isClosed_eq (hSc.comp (continuous_eval_const 0)) continuous_const).measurableSet)).2
    exact ae_of_all _ fun w => by
      change S (F w 0) = K
      rw [hScore]
      simp
  have hIntQ (t : ℝ≥0) : Integrable (fun w => S (w t)) Q := by
    apply (integrable_map_measure (hSc.comp (continuous_eval_const t)).aestronglyMeasurable
      hFc.measurable.aemeasurable).2
    have hd : Integrable (fun w : E => f (w (a+t))-f (w a)) P := by
      convert (hfi (a+t)).sub (hfi a) using 1
    have hbb : ∀ᵐ w ∂P, ‖b (w a)‖ ≤ 1 := ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
      exact hb1 _
    have hi := (hd.bdd_mul (b.continuous.comp (continuous_eval_const a)).aestronglyMeasurable
      hbb).add (integrable_const K)
    apply hi.congr
    exact ae_of_all _ fun w => by
      change b (w a)*(f (w (a+t))-f (w a))+K = S (F w t)
      rw [hScore]
  have hDriftQ (u v : ℝ≥0) (huv : u ≤ v) (k : ℕ)
      (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ u)
      (h : (Fin k → Fin 2 → ℝ) →ᵇ ℝ) (hh : ∀ z, 0 ≤ h z) :
      (∫ w, (S (w v)-S (w u))*h (fun j => w (r j)) ∂Q) ≤
        c*((v : ℝ)-u)*∫ w, h (fun j => w (r j)) ∂Q := by
    let R : Fin (k+1) → ℝ≥0 := Fin.lastCases a (fun j => a+r j)
    let V : C((Fin (k+1) → ℝ), (Fin k → Fin 2 → ℝ)) :=
      ⟨fun z j => ![z j.castSucc, z (Fin.last k)], by fun_prop⟩
    let E0 : C((Fin (k+1) → ℝ), ℝ) :=
      ⟨fun z => z (Fin.last k), continuous_apply _⟩
    let H : (Fin (k+1) → ℝ) →ᵇ ℝ := (b.compContinuous E0) * (h.compContinuous V)
    have hH0 (z) : 0 ≤ H z := mul_nonneg (hb0 _) (hh _)
    have hR : ∀ j, R j ≤ a+u := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [R, Fin.lastCases_last] using
          (le_add_of_nonneg_right (show 0 ≤ u from zero_le) : a ≤ a+u)
      · simpa only [R, Fin.lastCases_castSucc] using add_le_add (le_refl a) (hr i)
    have hRep (w : E) :
        H (fun j => w (R j)) = b (w a)*h (fun j => F w (r j)) := by
      change b (w (R (Fin.last k))) *
        h (fun j => ![w (R j.castSucc), w (R (Fin.last k))]) = _
      simp only [R, Fin.lastCases_last, Fin.lastCases_castSucc, hFEval]
    let HR : C(E, (Fin (k+1) → ℝ)) :=
      ⟨fun w j => w (R j), continuous_pi fun j => continuous_eval_const _⟩
    let HV : C(E, (Fin k → Fin 2 → ℝ)) :=
      ⟨fun w j => F w (r j), continuous_pi fun j => (continuous_eval_const _).comp hFc⟩
    have hHi : Integrable (fun w : E => H (fun j => w (R j))) P :=
      (H.compContinuous HR).integrable P
    have hhi : Integrable (fun w : E => h (fun j => F w (r j))) P :=
      (h.compContinuous HV).integrable P
    have hBint : (∫ w : E, H (fun j => w (R j)) ∂P) ≤
        ∫ w : E, h (fun j => F w (r j)) ∂P := by
      apply integral_mono hHi hhi
      intro w
      change H (fun j => w (R j)) ≤ h (fun j => F w (r j))
      rw [hRep]
      exact mul_le_of_le_one_left (hh _) (hb1 _)
    have hi := hDrift (a+u) (a+v) (add_le_add le_rfl huv) (k+1) R hR H hH0
    have hElapsed : ((a+v : ℝ≥0) : ℝ)-(a+u : ℝ≥0) = (v : ℝ)-u := by
      simp only [NNReal.coe_add]
      ring
    rw [hElapsed] at hi
    have hc1 : Continuous (fun w : C(ℝ≥0, Fin 2 → ℝ) =>
        (S (w v)-S (w u))*h (fun j => w (r j))) := by fun_prop
    have hc2 : Continuous (fun w : C(ℝ≥0, Fin 2 → ℝ) => h (fun j => w (r j))) := by
      fun_prop
    change (∫ w, (S (w v)-S (w u))*h (fun j => w (r j)) ∂P.map F) ≤
      c*((v : ℝ)-u)*∫ w, h (fun j => w (r j)) ∂P.map F
    rw [integral_map hFc.measurable.aemeasurable hc1.aestronglyMeasurable,
      integral_map hFc.measurable.aemeasurable hc2.aestronglyMeasurable]
    have heq : (fun w : E => (S (F w v)-S (F w u))*h (fun j => F w (r j))) =
        fun w : E => (f (w (a+v))-f (w (a+u)))*H (fun j => w (R j)) := by
      funext w
      rw [hScore, hScore, hRep]
      ring
    rw [heq]
    exact hi.trans (mul_le_mul_of_nonneg_left hBint
      (mul_nonneg hc (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))))
  have hbound := cylinder_additive_drift_crossing_probability_le
    (P := Q) inferInstance S hSc K c hc hNonnegQ hStartQ hIntQ hDriftQ T eps heps
  change (P.map F) {w | ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} ≤ _ at hbound
  have hAm : MeasurableSet {w : C(ℝ≥0, Fin 2 → ℝ) |
      ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} := by
    have hclosed : IsClosed {w : C(ℝ≥0, Fin 2 → ℝ) |
        ∀ t : Icc (0 : ℝ≥0) T, S (w t) ≤ eps} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le
        (hSc.comp (continuous_eval_const (t : ℝ≥0))) continuous_const
    have heq : {w : C(ℝ≥0, Fin 2 → ℝ) | ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} =
        {w : C(ℝ≥0, Fin 2 → ℝ) | ∀ t : Icc (0 : ℝ≥0) T, S (w t) ≤ eps}ᶜ := by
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
  convert hbound using 1
  congr 1
  ext w
  simp only [mem_preimage, mem_ofPred_eq, hScore]

end Rhone.Diffusion
