/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.FiniteDensity

/-! # Finite entropy from arbitrary Wright–Fisher starts at positive times -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Set InformationTheory Rhone.Probability
open scoped NNReal ENNReal

private theorem smul_measure_mono (c : ℝ≥0∞) {P Q : Measure ℝ} (h : P ≤ Q) :
    c • P ≤ c • Q := fun s => mul_le_mul_of_nonneg_left (h s) bot_le

theorem selected_endpoint_uniform_upper_at_positive_time
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
      ∀ t : ℝ≥0, τ ≤ t → Q.map (fun w => w t) ≤ M • wrightMeasureSel sigma a b := by
  obtain ⟨p, _, h, horth⟩ := exists_neutral_normalized_eigenpolynomial_family ha hb
  obtain ⟨B, hB0, hB, hSum⟩ := exists_neutral_spectral_summable_majorant ha hb p
    (fun n => (h n).1.le) (fun n => (h n).2.2)
  let S (n : ℕ) := Real.exp (-(wfNeutralEigenvalue a b n) * (τ : ℝ)) * B n ^ 2
  let C := ∑' n, S n
  let r := |sigma| + (sigma ^ 2 / 8 + |sigma| * max a b / 2) * (τ : ℝ)
  let l := ENNReal.ofReal (Real.exp (-r))
  let u := ENNReal.ofReal (Real.exp r)
  let d := ENNReal.ofReal (Real.exp (2 * |sigma|))
  let M := u * (ENNReal.ofReal C * d)
  have hM : M < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hInv : u * l = 1 := by
    dsimp only [u, l]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hFixed {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
      (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q) :
      Q.map (fun w => w τ) ≤ M • wrightMeasureSel sigma a b := by
    let : IsProbabilityMeasure Q := hQ.1
    let P := Q.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma a b τ w)⁻¹)
    let β := betaMeasure a b
    let π := wrightMeasureSel sigma a b
    let X (w : C(ℝ≥0, ℝ)) := w τ
    have hX : Measurable X := ContinuousMap.measurable_eval _
    have h0 : Measurable (fun w : C(ℝ≥0, ℝ) => w (0 : ℝ≥0)) :=
      ContinuousMap.measurable_eval _
    have hμ (n : ℕ) : |∫ x, (p n).eval x ∂μ| ≤ B n := by
      rw [← hQ.2.1, integral_map h0.aemeasurable (p n).continuous.aestronglyMeasurable]
      have hh := norm_integral_le_of_norm_le_const (μ := Q)
        (f := fun w => (p n).eval (w (0 : ℝ≥0)))
        (hQ.2.2.1.mono fun w hw => by simpa only [Real.norm_eq_abs] using hB n _ (hw 0))
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
    have hD (y : ℝ) : wfNeutralEndpointDensity a b p μ τ y ≤ C := by
      let F (n : ℕ) := Real.exp (-(wfNeutralEigenvalue a b n) * (τ : ℝ)) *
        (∫ x, (p n).eval x ∂μ) * (p n).eval (clampUnit y)
      have hF (n : ℕ) : ‖F n‖ ≤ S n := by
        simp only [F, S, Real.norm_eq_abs, abs_mul, Real.abs_exp]
        rw [mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hμ n) (hB n _ (clampUnit_mem y)) (abs_nonneg _) (hB0 n))
          (Real.exp_pos _).le
      have hS := hSum τ (show 0 < (τ : ℝ) from hτ)
      exact (hS.of_norm_bounded hF).tsum_le_tsum
        (fun n => (le_abs_self (F n)).trans (by simpa only [Real.norm_eq_abs] using hF n)) hS
    obtain ⟨_, _, hDensity⟩ := (hQ.reverseGroundWeight_windowLaw ha.le hb.le τ)
      |>.neutral_endpoint_eq_spectral_density ha hb p (fun n => (h n).1)
        (fun n => (h n).2.1) (fun n => (h n).2.2) horth hτ le_rfl
    have hPU : P.map X ≤ ENNReal.ofReal C • β := by
      change P.map X = _ at hDensity
      rw [hDensity, ← withDensity_const]
      exact withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (hD y))
    have hLP : l • Q ≤ P := by
      rw [← withDensity_const]
      apply withDensity_mono
      filter_upwards [hQ.2.2.1] with w hw
      apply ENNReal.ofReal_le_ofReal
      have hh := (wfSelectionGroundWeight_bounds sigma ha.le hb.le τ hw).2
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hh
    have hL := Measure.map_mono hLP hX
    rw [Measure.map_smul _ hX.aemeasurable] at hL
    have hU := smul_measure_mono u hL
    rw [smul_smul, hInv, one_smul] at hU
    have hbπ : β ≤ d • π := (beta_between_wrightMeasureSel_smul sigma ha hb).2
    calc
      Q.map X ≤ u • P.map X := hU
      _ ≤ u • (ENNReal.ofReal C • β) := smul_measure_mono _ hPU
      _ ≤ u • (ENNReal.ofReal C • (d • π)) := smul_measure_mono _ (smul_measure_mono _ hbπ)
      _ = _ := by simp only [smul_smul, M, π]
  refine ⟨M, hM, ?_⟩
  intro μ Q hQ t ht
  have hUpper := hFixed (hQ.shift (t - τ))
  have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w τ) := ContinuousMap.measurable_eval _
  have hShift : Continuous (wfSMShiftPath (t - τ)) :=
    ContinuousMap.continuous_precomp ⟨fun z => t - τ + z, continuous_const.add continuous_id⟩
  have hcomp : (fun w : C(ℝ≥0, ℝ) => w τ) ∘ wfSMShiftPath (t - τ) = fun w => w t := by
    funext w
    change w (t - τ + τ) = w t
    rw [tsub_add_cancel_of_le ht]
  rwa [Measure.map_map heval hShift.measurable, hcomp] at hUpper

private theorem klDiv_finite_and_le_of_upper_density {ν π : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π] {M : ℝ≥0∞} (hM : M < ∞)
    (hU : ν ≤ M • π) : klDiv ν π ≠ ∞ ∧ (klDiv ν π).toReal ≤ Real.log M.toReal := by
  have hac : ν ≪ π := by
    intro s hs
    exact nonpos_iff_eq_zero.mp ((hU s).trans (by
      simp only [Measure.smul_apply, hs, smul_zero, le_refl]))
  let r := ν.rnDeriv π
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hHigh : r ≤ᵐ[π] (fun _ => M) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const,
      Measure.withDensity_rnDeriv_eq ν π hac]
    exact hU s
  have hbnd : ∀ᵐ x ∂π, (r x).toReal ∈ Icc 0 M.toReal := by
    filter_upwards [hHigh] with x hx
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hM.ne hx⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_klFun.continuousOn (s := Icc 0 M.toReal))
  have hI : Integrable (fun x => klFun (r x).toReal) π := by
    apply Integrable.of_bound (measurable_klFun.comp hr.ennreal_toReal).aestronglyMeasurable C
    filter_upwards [hbnd] with x hx
    exact hC _ hx
  have hllr := (integrable_klFun_rnDeriv_iff hac).mp hI
  refine ⟨klDiv_ne_top_iff.mpr ⟨hac, hllr⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  have hle : llr ν π ≤ᵐ[ν] (fun _ => Real.log M.toReal) := by
    filter_upwards [hac.ae_le hHigh, Measure.rnDeriv_pos hac] with x hx hp
    change Real.log (r x).toReal ≤ Real.log M.toReal
    exact Real.log_le_log (ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top hM.ne hx))
      (ENNReal.toReal_mono hM.ne hx)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hllr (integrable_const _) hle

theorem selected_positive_time_uniform_relativeEntropy_bound
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q →
      ∀ t : ℝ≥0, τ ≤ t →
        let D := klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma a b)
        D ≠ ∞ ∧ D.toReal ≤ Real.log M.toReal := by
  obtain ⟨M, hM, hBound⟩ := selected_endpoint_uniform_upper_at_positive_time sigma ha hb hτ
  refine ⟨M, hM, ?_⟩
  intro μ Q hQ t ht
  let : IsProbabilityMeasure (wrightMeasureSel sigma a b) :=
    isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure (Q.map (fun w => w t)) := (Measure.isProbabilityMeasure_map_iff
    (ContinuousMap.measurable_eval t).aemeasurable).2 inferInstance
  exact klDiv_finite_and_le_of_upper_density hM (hBound hQ t ht)

theorem IsWrightFisherSelectionMutationInitialLaw.selected_positive_time_relativeEntropy_ne_top
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    {t : ℝ≥0} (ht : 0 < t) :
    klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma a b) ≠ ∞ := by
  obtain ⟨_, _, hBound⟩ := selected_positive_time_uniform_relativeEntropy_bound sigma ha hb ht
  exact (hBound hQ t le_rfl).1

theorem IsWrightFisherSelectionMutationInitialLaw.selected_relativeEntropy_antitone
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q) :
    Antitone (fun t : ℝ≥0 => klDiv (Q.map (fun w => w t)) (wrightMeasureSel sigma a b)) := by
  intro s t hst
  let π := wrightMeasureSel sigma a b
  let ν := Q.map (fun w => w s)
  change klDiv (Q.map (fun w => w t)) π ≤ klDiv ν π
  by_cases htop : klDiv ν π = ∞
  · rw [htop]
    exact le_top
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (ContinuousMap.measurable_eval s).aemeasurable).2 inferInstance
  have hac := (klDiv_ne_top_iff.mp htop).1
  have h := (hQ.shift s).kl_antitone_of_initial_absolutelyContinuous ha hb hac
    (show (0 : ℝ≥0) ≤ t - s from zero_le)
  have hShift : Continuous (wfSMShiftPath s) :=
    ContinuousMap.continuous_precomp ⟨fun z => s + z, continuous_const.add continuous_id⟩
  have heval (u : ℝ≥0) : Measurable (fun w : C(ℝ≥0, ℝ) => w u) :=
    ContinuousMap.measurable_eval _
  have hcomp (u : ℝ≥0) :
      (fun w : C(ℝ≥0, ℝ) => w u) ∘ wfSMShiftPath s = fun w => w (s + u) := rfl
  dsimp only at h
  rw [Measure.map_map (heval _) hShift.measurable, hcomp, add_tsub_cancel_of_le hst,
    Measure.map_map (heval _) hShift.measurable, hcomp, add_zero] at h
  exact h

end Rhone.Diffusion
