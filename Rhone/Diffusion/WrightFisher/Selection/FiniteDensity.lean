/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.AllInitialEntropy
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Finite-time selected Wright–Fisher densities from arbitrary initial laws -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Set Polynomial Rhone.Probability
open scoped NNReal ENNReal

private theorem weighted_map_eq_withDensity_condDistrib
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (P.withDensity (fun w => F (X w, Y w))).map X =
      (P.map X).withDensity (fun y => ∫⁻ z, F (y, z) ∂condDistrib Y X P y) := by
  ext s hs
  rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs), withDensity_apply _ hs]
  have hJ : Measurable (fun w => (X w, Y w)) := hX.prodMk hY
  have hProd : MeasurableSet (s ×ˢ (univ : Set ℝ)) := hs.prod MeasurableSet.univ
  calc
    _ = ∫⁻ z in s ×ˢ (univ : Set ℝ), F z ∂P.map (fun w => (X w, Y w)) := by
      rw [← lintegral_indicator hProd, lintegral_map (hF.indicator hProd) hJ,
        ← lintegral_indicator (hX hs)]
      congr 1
      funext w
      by_cases hw : X w ∈ s <;> simp [hw]
    _ = _ := by
      rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
        Measure.setLIntegral_compProd hF hs MeasurableSet.univ]
      simp only [Measure.restrict_univ]

noncomputable def wfSelectionPathPotential (sigma a b : ℝ) (t : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  sigma * w 0 + ∫ u in (0 : ℝ)..(t : ℝ), wfSelectionGroundPotential sigma a b (w u.toNNReal)

theorem continuous_wfSelectionPathPotential (sigma a b : ℝ) (t : ℝ≥0) :
    Continuous (wfSelectionPathPotential sigma a b t) := by
  have hV : Continuous (wfSelectionGroundPotential sigma a b) := by
    unfold wfSelectionGroundPotential
    fun_prop
  have hI : Continuous (fun w : C(ℝ≥0, ℝ) =>
      ∫ u in (0 : ℝ)..(t : ℝ), wfSelectionGroundPotential sigma a b (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => wfSelectionGroundPotential sigma a b
        (w u.toNNReal))
      (hV.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  exact (continuous_const.mul (continuous_eval_const 0)).add hI

noncomputable def wfSelectionConditionalWeight (sigma a b : ℝ) (t : ℝ≥0)
    (P : Measure C(ℝ≥0, ℝ)) [IsFiniteMeasure P] (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (sigma * y - z))
    ∂condDistrib (wfSelectionPathPotential sigma a b t) (fun w => w t) P y

theorem measurable_wfSelectionConditionalWeight (sigma a b : ℝ) (t : ℝ≥0)
    (P : Measure C(ℝ≥0, ℝ)) [IsFiniteMeasure P] :
    Measurable (wfSelectionConditionalWeight sigma a b t P) := by
  unfold wfSelectionConditionalWeight
  apply Measurable.lintegral_kernel_prod_right'
    (f := fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (sigma * z.1 - z.2)))
  exact (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).sub
    continuous_snd)).measurable.ennreal_ofReal

theorem IsWrightFisherSelectionMutationInitialLaw.selected_endpoint_eq_weighted_spectral_density
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    (p : ℕ → ℝ[X]) (hdeg : ∀ n, (p n).natDegree = n)
    (heigen : ∀ n, wfMutationPolynomialGenerator a b (p n) =
      -C (wfNeutralEigenvalue a b n) * p n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1)
    (horth : ∀ n m, n ≠ m → (∫ y, (p n).eval y * (p m).eval y ∂betaMeasure a b) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    let P := Q.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma a b t w)⁻¹)
    letI : IsProbabilityMeasure P := (hQ.reverseGroundWeight_windowLaw ha.le hb.le t).1
    Q.map (fun w => w t) = (betaMeasure a b).withDensity
      (fun y => ENNReal.ofReal (wfNeutralEndpointDensity a b p μ t y) *
        wfSelectionConditionalWeight sigma a b t P y) := by
  intro P
  let : IsProbabilityMeasure P := (hQ.reverseGroundWeight_windowLaw ha.le hb.le t).1
  let W := wfSelectionGroundWeight sigma a b t
  let X (w : C(ℝ≥0, ℝ)) := w t
  let Y := wfSelectionPathPotential sigma a b t
  let F (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (sigma * z.1 - z.2))
  let D := wfNeutralEndpointDensity a b p μ t
  have hX : Measurable X := ContinuousMap.measurable_eval _
  have hY : Measurable Y := (continuous_wfSelectionPathPotential sigma a b t).measurable
  have hF : Measurable F := by
    unfold F
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).sub
      continuous_snd)).measurable.ennreal_ofReal
  have hW : Measurable W := (continuous_wfSelectionGroundWeight sigma a b t).measurable
  have hp := hQ.reverseGroundWeight_windowLaw ha.le hb.le t
  obtain ⟨hD, _, hd⟩ :=
    hp.neutral_endpoint_eq_spectral_density ha hb p hdeg heigen hnorm horth ht le_rfl
  have hWF (w : C(ℝ≥0, ℝ)) : ENNReal.ofReal (W w) = F (X w, Y w) := by
    dsimp only [W, F, X, Y, wfSelectionGroundWeight, wfSelectionPathPotential]
    congr 2
    ring
  have hEq : P.withDensity (fun w => F (X w, Y w)) = Q := by
    simp_rw [← hWF]
    change (Q.withDensity (fun w => ENNReal.ofReal (W w)⁻¹)).withDensity
      (fun w => ENNReal.ofReal (W w)) = _
    have hWinv : Measurable (fun w => ENNReal.ofReal (W w)⁻¹) :=
      hW.inv.ennreal_ofReal
    rw [← withDensity_mul _ hWinv hW.ennreal_ofReal]
    have hmul : (fun w => ENNReal.ofReal (W w)⁻¹) * (fun w => ENNReal.ofReal (W w)) = 1 := by
      funext w
      have hpos : 0 < W w := Real.exp_pos _
      simp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
        ENNReal.ofReal_one]
    rw [hmul, withDensity_one]
  change Q.map X = (betaMeasure a b).withDensity _
  conv_lhs => rw [← hEq, weighted_map_eq_withDensity_condDistrib hX hY hF]
  change (P.map X).withDensity (wfSelectionConditionalWeight sigma a b t P) = _
  rw [show P.map X = (betaMeasure a b).withDensity (fun y => ENNReal.ofReal (D y)) from hd,
    ← withDensity_mul _ hD.measurable.ennreal_ofReal
      (measurable_wfSelectionConditionalWeight sigma a b t P)]
  rfl

theorem IsWrightFisherSelectionMutationInitialLaw.selected_endpoint_absolutelyContinuous_beta
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q) {t : ℝ≥0} (ht : 0 < t) :
    Q.map (fun w => w t) ≪ betaMeasure a b := by
  obtain ⟨p, _, h, horth⟩ := exists_neutral_normalized_eigenpolynomial_family ha hb
  rw [hQ.selected_endpoint_eq_weighted_spectral_density ha hb p (fun n => (h n).1)
    (fun n => (h n).2.1) (fun n => (h n).2.2) horth ht]
  exact withDensity_absolutelyContinuous _ _

theorem IsWrightFisherSelectionMutationInitialLaw.selected_endpoint_absolutelyContinuous_volume
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q) {t : ℝ≥0} (ht : 0 < t) :
    Q.map (fun w => w t) ≪ volume :=
  (hQ.selected_endpoint_absolutelyContinuous_beta ha hb ht).trans
    (withDensity_absolutelyContinuous _ _)

theorem IsWrightFisherSelectionMutationDiffusionLaw.selected_transition_eq_weighted_spectral_density
    {sigma a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationDiffusionLaw sigma a b x Q)
    (p : ℕ → ℝ[X]) (hdeg : ∀ n, (p n).natDegree = n)
    (heigen : ∀ n, wfMutationPolynomialGenerator a b (p n) =
      -C (wfNeutralEigenvalue a b n) * p n)
    (hnorm : ∀ n, (∫ y, (p n).eval y ^ 2 ∂betaMeasure a b) = 1)
    (horth : ∀ n m, n ≠ m → (∫ y, (p n).eval y * (p m).eval y ∂betaMeasure a b) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    let K (y : ℝ) := ∑' n, Real.exp (-(wfNeutralEigenvalue a b n) * (t : ℝ)) *
      (p n).eval x * (p n).eval (clampUnit y)
    ∃ (P : Measure C(ℝ≥0, ℝ)) (hP : IsWrightFisherSelectionMutationWindowLaw 0 a b t
      (Measure.dirac x) P),
      P = Q.withDensity (fun w => ENNReal.ofReal (wfSelectionGroundWeight sigma a b t w)⁻¹) ∧
        letI : IsProbabilityMeasure P := hP.1
        Q.map (fun w => w t) = (betaMeasure a b).withDensity
          (fun y => ENNReal.ofReal (K y) * wfSelectionConditionalWeight sigma a b t P y) := by
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hInit : IsWrightFisherSelectionMutationInitialLaw sigma a b (Measure.dirac x) Q := by
    refine ⟨inferInstance, ?_, hQ.mem, hQ.martingale⟩
    rw [Measure.map_congr hQ.start, Measure.map_const, measure_univ, one_smul]
  intro K
  refine ⟨_, hInit.reverseGroundWeight_windowLaw ha.le hb.le t, rfl, ?_⟩
  have hK : wfNeutralEndpointDensity a b p (Measure.dirac x) t = K := by
    funext y
    simp only [wfNeutralEndpointDensity, K, integral_dirac]
  simpa only [hK] using
    hInit.selected_endpoint_eq_weighted_spectral_density ha hb p hdeg heigen hnorm horth ht

theorem IsWrightFisherSelectionMutationInitialLaw.selected_endpoint_singleton_eq_zero
    {sigma a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : IsWrightFisherSelectionMutationInitialLaw sigma a b μ Q)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) : Q.map (fun w => w t) {x} = 0 :=
  hQ.selected_endpoint_absolutelyContinuous_volume ha hb ht (measure_singleton x)

end Rhone.Diffusion
