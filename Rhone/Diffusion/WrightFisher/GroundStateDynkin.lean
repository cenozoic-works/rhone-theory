/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.GroundState
public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.WrightFisher.StationaryPathLaw

/-! # Smooth and ground-state Dynkin identities for Wright–Fisher path laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationInitialLaw.martingale_contDiff
    {sigma theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 μ P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t,
        wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂P) = 0 := by
  let : IsProbabilityMeasure P := hP.1
  exact wfSelectionMutation_martingale_contDiff_of_polynomial hP.2.2.1 hP.2.2.2
    hf s t hst k r hr h

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_groundState_martingale_contDiff
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, (Real.exp (sigma * w t) * f (w t) - Real.exp (sigma * w s) * f (w s) -
      ∫ u in (s : ℝ)..t, Real.exp (sigma * w u.toNNReal) *
        (wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal) +
          wfSelectionGroundPotential sigma theta1 theta2 (w u.toNNReal) * f (w u.toNNReal))) *
      h (fun j => w (r j)) ∂P) = 0 := by
  have hg : ContDiff ℝ 2 (fun x => Real.exp (sigma * x) * f x) := by fun_prop
  have hd := hP.martingale_contDiff hg s t hst k r hr h
  simp_rw [wfSelectionMutationGenerator_groundState_mul sigma theta1 theta2 hf] at hd
  exact hd

noncomputable def wfSelectionGroundWeight
    (sigma theta1 theta2 : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (sigma * (w t - w 0) -
    ∫ u in (0 : ℝ)..(t : ℝ), wfSelectionGroundPotential sigma theta1 theta2 (w u.toNNReal))

theorem continuous_wfSelectionGroundWeight
    (sigma theta1 theta2 : ℝ) (t : ℝ≥0) :
    Continuous (wfSelectionGroundWeight sigma theta1 theta2 t) := by
  have hV : Continuous (wfSelectionGroundPotential sigma theta1 theta2) := by
    unfold wfSelectionGroundPotential
    fun_prop
  have hI : Continuous (fun w : C(ℝ≥0, ℝ) =>
      ∫ u in (0 : ℝ)..(t : ℝ), wfSelectionGroundPotential sigma theta1 theta2 (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => wfSelectionGroundPotential sigma theta1 theta2
        (w u.toNNReal))
      (hV.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  unfold wfSelectionGroundWeight
  exact Real.continuous_exp.comp ((continuous_const.mul
    ((continuous_eval_const t).sub (continuous_eval_const 0))).sub hI)

theorem wfSelectionGroundWeight_bounds
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0)
    {w : C(ℝ≥0, ℝ)} (hw : ∀ s, w s ∈ Set.Icc (0 : ℝ) 1) :
    let radius := |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (t : ℝ)
    Real.exp (-radius) ≤ wfSelectionGroundWeight sigma theta1 theta2 t w ∧
      wfSelectionGroundWeight sigma theta1 theta2 t w ≤ Real.exp radius := by
  intro radius
  have hstate : |w t - w 0| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hw t).1, (hw 0).2], by linarith [(hw t).2, (hw 0).1]⟩
  have hdelta : |sigma * (w t - w 0)| ≤ |sigma| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hstate
  have hInt :
      |∫ u in (0 : ℝ)..(t : ℝ), wfSelectionGroundPotential sigma theta1 theta2 (w u.toNNReal)| ≤
      (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (t : ℝ) := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t : ℝ))
        (f := fun u => wfSelectionGroundPotential sigma theta1 theta2 (w u.toNNReal))
        (fun u _ => by
          rw [Real.norm_eq_abs]
          exact wfSelectionGroundPotential_abs_le sigma h1 h2 (hw u.toNNReal)))
  unfold wfSelectionGroundWeight
  rw [Real.exp_le_exp, Real.exp_le_exp]
  exact abs_le.mp ((abs_sub _ _).trans (add_le_add hdelta hInt))

theorem IsWrightFisherSelectionMutationInitialLaw.neutral_groundWeight_tilt_marginal_bounds
    {theta1 theta2 : ℝ} {μ : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 μ P)
    (sigma : ℝ) (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0) :
    let radius := |sigma| + (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2) * (t : ℝ)
    let Qt := P.withDensity (fun w =>
      ENNReal.ofReal (wfSelectionGroundWeight sigma theta1 theta2 t w))
    ENNReal.ofReal (Real.exp (-radius)) • (P.map (fun w => w t)) ≤ Qt.map (fun w => w t) ∧
      Qt.map (fun w => w t) ≤ ENNReal.ofReal (Real.exp radius) • (P.map (fun w => w t)) := by
  intro radius Qt
  have hBounds : ∀ᵐ w ∂P,
      Real.exp (-radius) ≤ wfSelectionGroundWeight sigma theta1 theta2 t w ∧
        wfSelectionGroundWeight sigma theta1 theta2 t w ≤ Real.exp radius :=
    hP.2.2.1.mono fun _ hw => wfSelectionGroundWeight_bounds sigma h1 h2 t hw
  have hLower : ENNReal.ofReal (Real.exp (-radius)) • P ≤ Qt := by
    rw [← withDensity_const]
    exact withDensity_mono (hBounds.mono fun _ hw => ENNReal.ofReal_le_ofReal hw.1)
  have hUpper : Qt ≤ ENNReal.ofReal (Real.exp radius) • P := by
    rw [← withDensity_const]
    exact withDensity_mono (hBounds.mono fun _ hw => ENNReal.ofReal_le_ofReal hw.2)
  have heval : Measurable (fun w : C(ℝ≥0, ℝ) => w t) := ContinuousMap.measurable_eval _
  have hLowerMap := Measure.map_mono hLower heval
  have hUpperMap := Measure.map_mono hUpper heval
  rw [Measure.map_smul _ heval.aemeasurable] at hLowerMap hUpperMap
  exact ⟨hLowerMap, hUpperMap⟩

end Rhone.Diffusion
