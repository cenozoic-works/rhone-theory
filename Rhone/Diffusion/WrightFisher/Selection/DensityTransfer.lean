/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.CoherentWindowLaw

/-! # Transferring neutral marginal bounds to selected Wright–Fisher laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem measure_ennreal_smul_mono {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ≥0∞) {μ ν : Measure Ω} (h : μ ≤ ν) : c • μ ≤ c • ν := by
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h s) bot_le

theorem wrightMeasureSel_between_beta_smul
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ENNReal.ofReal (Real.exp (-2 * |sigma|)) • betaMeasure theta1 theta2 ≤
      wrightMeasureSel sigma theta1 theta2 ∧
    wrightMeasureSel sigma theta1 theta2 ≤
      ENNReal.ofReal (Real.exp (2 * |sigma|)) • betaMeasure theta1 theta2 := by
  let β := betaMeasure theta1 theta2
  let : IsProbabilityMeasure β := isProbabilityMeasureBeta h1 h2
  have hβ : ∀ᵐ x ∂β, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (betaMeasure_Icc_compl theta1 theta2)
  let w (x : ℝ) := Real.exp (2 * sigma * x)
  let L := Real.exp (sigma - |sigma|)
  let U := Real.exp (sigma + |sigma|)
  let Z := ∫ x, w x ∂β
  have hL : 0 < L := Real.exp_pos _
  have hU : 0 < U := Real.exp_pos _
  have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : L ≤ w x ∧ w x ≤ U := by
    have hh : sigma - |sigma| ≤ 2 * sigma * x ∧ 2 * sigma * x ≤ sigma + |sigma| := by
      by_cases hs : 0 ≤ sigma
      · rw [abs_of_nonneg hs]
        exact ⟨by nlinarith [mul_nonneg hs hx.1],
          by nlinarith [mul_le_mul_of_nonneg_left hx.2 hs]⟩
      · have hs' : sigma < 0 := lt_of_not_ge hs
        rw [abs_of_neg hs']
        exact ⟨by nlinarith [mul_le_mul_of_nonpos_left hx.2 hs'.le],
          by nlinarith [mul_nonpos_of_nonpos_of_nonneg hs'.le hx.1]⟩
    exact ⟨Real.exp_le_exp.mpr hh.1, Real.exp_le_exp.mpr hh.2⟩
  have hwI : Integrable w β := by
    have hc : Continuous w := by unfold w; fun_prop
    have hres : β.restrict (Icc (0 : ℝ) 1) = β := Measure.restrict_eq_self_of_ae_mem hβ
    rw [← hres]
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hZl : L ≤ Z := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae (integrable_const L) hwI (hβ.mono fun x hx => (hw x hx).1)
  have hZu : Z ≤ U := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae hwI (integrable_const U) (hβ.mono fun x hx => (hw x hx).2)
  have hZ : 0 < Z := hL.trans_le hZl
  have hLU : Real.exp (-2 * |sigma|) * U = L := by
    rw [show U = Real.exp (sigma + |sigma|) from rfl, ← Real.exp_add]
    congr 1
    ring
  have hUL : Real.exp (2 * |sigma|) * L = U := by
    rw [show L = Real.exp (sigma - |sigma|) from rfl, ← Real.exp_add]
    congr 1
    ring
  have hden (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Real.exp (-2 * |sigma|) ≤ w x / Z ∧ w x / Z ≤ Real.exp (2 * |sigma|) := by
    constructor
    · rw [le_div_iff₀ hZ]
      exact (mul_le_mul_of_nonneg_left hZu (Real.exp_pos _).le).trans
        (hLU.le.trans (hw x hx).1)
    · rw [div_le_iff₀ hZ]
      exact (hw x hx).2.trans
        (hUL.ge.trans (mul_le_mul_of_nonneg_left hZl (Real.exp_pos _).le))
  change ENNReal.ofReal (Real.exp (-2 * |sigma|)) • β ≤
    β.withDensity (fun x => ENNReal.ofReal (w x / Z)) ∧
    β.withDensity (fun x => ENNReal.ofReal (w x / Z)) ≤
      ENNReal.ofReal (Real.exp (2 * |sigma|)) • β
  constructor
  · rw [← withDensity_const]
    exact withDensity_mono (hβ.mono fun x hx => ENNReal.ofReal_le_ofReal (hden x hx).1)
  · rw [← withDensity_const]
    exact withDensity_mono (hβ.mono fun x hx => ENNReal.ofReal_le_ofReal (hden x hx).2)

theorem beta_between_wrightMeasureSel_smul
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ENNReal.ofReal (Real.exp (-2 * |sigma|)) • wrightMeasureSel sigma theta1 theta2 ≤
      betaMeasure theta1 theta2 ∧
    betaMeasure theta1 theta2 ≤
      ENNReal.ofReal (Real.exp (2 * |sigma|)) • wrightMeasureSel sigma theta1 theta2 := by
  obtain ⟨hL, hU⟩ := wrightMeasureSel_between_beta_smul sigma h1 h2
  have hInv : ENNReal.ofReal (Real.exp (-2 * |sigma|)) *
      ENNReal.ofReal (Real.exp (2 * |sigma|)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have hLow := measure_ennreal_smul_mono (ENNReal.ofReal (Real.exp (-2 * |sigma|))) hU
  have hHigh := measure_ennreal_smul_mono (ENNReal.ofReal (Real.exp (2 * |sigma|))) hL
  rw [smul_smul, hInv, one_smul] at hLow
  rw [smul_smul, mul_comm, hInv, one_smul] at hHigh
  exact ⟨hLow, hHigh⟩

noncomputable def wfSelectionStationaryComparisonRadius
    (sigma theta1 theta2 : ℝ) (T : ℝ≥0) : ℝ :=
  |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (T : ℝ) + 2 * |sigma|

theorem IsWrightFisherSelectionMutationInitialLaw.selected_marginal_minorization_of_neutral
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (h1 : 0 < theta1) (h2 : 0 < theta2) (T : ℝ≥0) {m : ℝ≥0∞}
    (hm : m • betaMeasure theta1 theta2 ≤ P.map (fun w => w T)) :
    (m * ENNReal.ofReal (Real.exp (-wfSelectionStationaryComparisonRadius
      sigma theta1 theta2 T))) • wrightMeasureSel sigma theta1 theta2 ≤
      Q.map (fun w => w T) := by
  let β := betaMeasure theta1 theta2
  let π := wrightMeasureSel sigma theta1 theta2
  let r := |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (T : ℝ)
  let a := ENNReal.ofReal (Real.exp (-r))
  let b := ENNReal.ofReal (Real.exp (-2 * |sigma|))
  have hb : b • π ≤ β := (beta_between_wrightMeasureSel_smul sigma h1 h2).1
  have hc : a * b = ENNReal.ofReal
      (Real.exp (-wfSelectionStationaryComparisonRadius sigma theta1 theta2 T)) := by
    dsimp only [a, b, wfSelectionStationaryComparisonRadius, r]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  calc
    _ = a • (m • (b • π)) := by
      rw [smul_smul, smul_smul, ← hc]
      congr 1
      ac_rfl
    _ ≤ a • (m • β) := measure_ennreal_smul_mono a (measure_ennreal_smul_mono m hb)
    _ ≤ a • (P.map (fun w => w T)) := measure_ennreal_smul_mono a hm
    _ ≤ _ := (hP.selected_eval_between_neutral_smul hQ h1.le h2.le T).1

theorem IsWrightFisherSelectionMutationInitialLaw.selected_marginal_upper_of_neutral
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (h1 : 0 < theta1) (h2 : 0 < theta2) (T : ℝ≥0) {M : ℝ≥0∞}
    (hM : P.map (fun w => w T) ≤ M • betaMeasure theta1 theta2) :
    Q.map (fun w => w T) ≤
      (M * ENNReal.ofReal (Real.exp (wfSelectionStationaryComparisonRadius
        sigma theta1 theta2 T))) • wrightMeasureSel sigma theta1 theta2 := by
  let β := betaMeasure theta1 theta2
  let π := wrightMeasureSel sigma theta1 theta2
  let r := |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (T : ℝ)
  let a := ENNReal.ofReal (Real.exp r)
  let b := ENNReal.ofReal (Real.exp (2 * |sigma|))
  have hb : β ≤ b • π := (beta_between_wrightMeasureSel_smul sigma h1 h2).2
  have hc : a * b = ENNReal.ofReal
      (Real.exp (wfSelectionStationaryComparisonRadius sigma theta1 theta2 T)) := by
    dsimp only [a, b, wfSelectionStationaryComparisonRadius, r]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  calc
    _ ≤ a • (P.map (fun w => w T)) := (hP.selected_eval_between_neutral_smul hQ h1.le h2.le T).2
    _ ≤ a • (M • β) := measure_ennreal_smul_mono a hM
    _ ≤ a • (M • (b • π)) := measure_ennreal_smul_mono a (measure_ennreal_smul_mono M hb)
    _ = _ := by
      rw [smul_smul, smul_smul, ← hc]
      congr 1
      ac_rfl

theorem IsWrightFisherSelectionMutationInitialLaw.selected_marginal_rnDeriv_bounds_of_neutral
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ Q)
    (h1 : 0 < theta1) (h2 : 0 < theta2) (T : ℝ≥0) {m M : ℝ≥0∞}
    (hac : P.map (fun w => w T) ≪ betaMeasure theta1 theta2)
    (hb : ∀ᵐ x ∂betaMeasure theta1 theta2,
      m ≤ (P.map (fun w => w T)).rnDeriv (betaMeasure theta1 theta2) x ∧
        (P.map (fun w => w T)).rnDeriv (betaMeasure theta1 theta2) x ≤ M) :
    let R := wfSelectionStationaryComparisonRadius sigma theta1 theta2 T
    let π := wrightMeasureSel sigma theta1 theta2
    let ν := Q.map (fun w => w T)
    ν ≪ π ∧ ∀ᵐ x ∂π, m * ENNReal.ofReal (Real.exp (-R)) ≤ ν.rnDeriv π x ∧
      ν.rnDeriv π x ≤ M * ENNReal.ofReal (Real.exp R) := by
  intro R π ν
  let β := betaMeasure theta1 theta2
  let ν₀ := P.map (fun w => w T)
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure Q := hQ.1
  let : IsProbabilityMeasure β := isProbabilityMeasureBeta h1 h2
  let : IsProbabilityMeasure π := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hEval : Measurable (fun w : C(ℝ≥0, ℝ) => w T) := ContinuousMap.measurable_eval T
  let : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2 inferInstance
  have hν₀ := Measure.withDensity_rnDeriv_eq ν₀ β hac
  have hml : m • β ≤ ν₀ := by
    rw [← withDensity_const, ← hν₀]
    exact withDensity_mono (hb.mono fun _ hx => hx.1)
  have hMu : ν₀ ≤ M • β := by
    rw [← withDensity_const, ← hν₀]
    exact withDensity_mono (hb.mono fun _ hx => hx.2)
  let lower := m * ENNReal.ofReal (Real.exp (-R))
  let upper := M * ENNReal.ofReal (Real.exp R)
  have hLower : lower • π ≤ ν := hP.selected_marginal_minorization_of_neutral hQ h1 h2 T hml
  have hUpper : ν ≤ upper • π := hP.selected_marginal_upper_of_neutral hQ h1 h2 T hMu
  have hν : ν ≪ π := by
    intro s hs
    exact nonpos_iff_eq_zero.mp ((hUpper s).trans (by
      simp only [Measure.smul_apply, hs, smul_zero, le_refl]))
  refine ⟨hν, ?_⟩
  let d := ν.rnDeriv π
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hDensity : π.withDensity d = ν := Measure.withDensity_rnDeriv_eq ν π hν
  have hLow : (fun _ => lower) ≤ᵐ[π] d := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hDensity]
    exact hLower s
  have hHigh : d ≤ᵐ[π] (fun _ => upper) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hd
    intro s hs _
    rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, withDensity_const, hDensity]
    exact hUpper s
  exact hLow.and hHigh

end Rhone.Diffusion
