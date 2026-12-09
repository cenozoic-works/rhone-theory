/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.TerminalDiversityBackgroundAverage
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Terminal diversity integrated over initial marker frequencies. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- Source: maynard_smith_haigh1974, “sec. 3, p. 29”. -/
theorem twoLocus_successful_terminal_diversity_frequency_average_error_le
    (p c sigma : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hc : 0 ≤ c) (hSigma : 1 ≤ sigma)
    (P : Fin 2 → ProbabilityTheory.Kernel ℝ C(ℝ≥0, Fin 2 × Fin 2 → ℝ))
    (hP : ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P i q) ∧
      (∀ᵐ w ∂P i q, w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P i q, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P i q) = 0))
    (T : ℝ≥0) :
    let gain : ℝ := 1 - ∫ t in (0 : ℝ)..1,
      Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
    let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
    let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
      wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
    let Q : Fin 2 → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := fun i q =>
      ProbabilityTheory.cond (P i q)
        ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
    let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
      2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
    let average : ℝ → ℝ := fun q => (1 - q) * (∫ w, Hterminal w ∂Q 0 q) +
      q * (∫ w, Hterminal w ∂Q 1 q)
    let kappa := kimuraFixationFn (sigma / 2) p
    let L := 1 - p * Real.exp T / (1 - p + p * Real.exp T)
    let M := (T : ℝ) * Real.exp (2 * (9 * c + 5) * T) / sigma
    let lifetime := max (∫ z in (0 : ℝ)..1,
      (2 * kimuraFixationFn (sigma / 2) (min p z) *
        (1 - kimuraFixationFn (sigma / 2) (max p z))) /
      (z * (1 - z) * deriv (kimuraFixationFn (sigma / 2)) z)) 0 / 2
    let meanError := 2 * L + 4 * Real.sqrt M + 2 * (1 - kappa)
    let squareError := 4 * L + 8 * Real.sqrt M + 5 * (1 - kappa) +
      8 * M + 2 * L ^ 2 + (lifetime + (T : ℝ) / sigma) / (2 * kappa)
    StronglyMeasurable average ∧
      IntervalIntegrable average volume p (1 - p) ∧
      |(∫ q in p..(1 - p), average q) -
        gain * (2 - gain) * ((1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3)| ≤
          (1 - 2 * p) * (2 * meanError + 2 * squareError) ∧
      |(∫ q in p..(1 - p), average q) / (1 - 2 * p) -
        gain * (2 - gain) *
          (((1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3) / (1 - 2 * p))| ≤
            2 * meanError + 2 * squareError ∧
      |(∫ q in p..(1 - p), average q) - gain * (2 - gain) / 3| ≤
        (1 - 2 * p) * (2 * meanError + 2 * squareError) + 2 * p ^ 2 := by
  intro gain B tau Q Hterminal average kappa L M lifetime meanError squareError
  have hpab : p ≤ 1-p := by linarith [hp.2]
  have hlen : 0 < 1-2*p := by linarith [hp.2]
  let E := 2*meanError+2*squareError
  let profile : ℝ → ℝ := fun q => 2*q*(1-q)*gain*(2-gain)
  let coefficient : ℝ := gain*(2-gain)*((1:ℝ)/3-2*p^2+(4/3:ℝ)*p^3)
  have hPoint (q : ℝ) (hq : q ∈ Icc p (1-p)) : |average q-profile q| ≤ E := by
    have hb := twoLocus_successful_terminal_diversity_background_average_error_le
      p q c sigma hp hq hc hSigma (fun i => P i q) (hP q hq) T
    exact hb.2.1
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hPoint p ⟨le_rfl,hpab⟩)
  have hHalf : Measurable (twoLocusFavoredHalfPath (KA := 2) (KB := 2) (0 : Fin 2)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) =>
      MvPolynomial.eval (w ((1/2:ℝ≥0)*t)) (margA (KB := 2) (0:Fin 2)))
    exact (MvPolynomial.continuous_eval _).measurable.comp (ContinuousMap.measurable_eval _)
  have hTau : Measurable tau := (measurable_wfFirstBoundaryTime.comp hHalf).div_const 2
  have hBm : Measurable B := by dsimp only [B]; fun_prop
  have hEval : Measurable (fun w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) => w (tau w).toNNReal) :=
    continuous_eval.measurable.comp (measurable_id.prodMk hTau.ennreal_toNNReal)
  have hH : StronglyMeasurable Hterminal := by
    dsimp only [Hterminal]
    exact ((hBm.comp hEval).const_mul 2 |>.mul
      (measurable_const.sub (hBm.comp hEval))).stronglyMeasurable
  let F : Set C(ℝ≥0,Fin 2 × Fin 2 → ℝ) :=
    (twoLocusFavoredHalfPath (KA := 2) (KB := 2) (0:Fin 2)) ⁻¹' wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero.preimage hHalf
  have hConditional (i : Fin 2) : StronglyMeasurable
      (fun q : ℝ => ∫ w, Hterminal w ∂Q i q) := by
    have hRestricted : StronglyMeasurable
        (fun q : ℝ => ∫ w, Hterminal w ∂(P i).restrict hF q) :=
      hH.integral_kernel
    have hMass := ((P i).measurable_coe hF).inv.ennreal_toReal.stronglyMeasurable
    have hProduct := hMass.mul hRestricted
    convert hProduct using 1
    funext q
    dsimp only [Q]
    rw [ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul]
    rfl
  have hAverage : StronglyMeasurable average := by
    exact ((stronglyMeasurable_const.sub stronglyMeasurable_id).mul
      (hConditional 0)).add (stronglyMeasurable_id.mul (hConditional 1))
  have hProfile : Continuous profile := by dsimp only [profile]; fun_prop
  have hDifference : IntervalIntegrable (fun q => average q-profile q) volume p (1-p) := by
    apply (intervalIntegrable_const (c := E)).mono_fun'
      (hAverage.sub hProfile.stronglyMeasurable).aestronglyMeasurable
    rw [uIoc_of_le hpab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    rw [Real.norm_eq_abs]
    exact hPoint q ⟨hq.1.le,hq.2⟩
  have hInt : IntervalIntegrable average volume p (1-p) := by
    simpa only [sub_add_cancel] using hDifference.add (hProfile.intervalIntegrable p (1-p))
  have hAnalytic := maynardSmithHaigh_diversity_profile_log_error_and_averages
    p p c hp ⟨le_rfl,hpab⟩ hc
  have hAnalyticInt := hAnalytic.2.2.2.2.2.2.1
  have hTrunc := hAnalytic.2.2.2.2.2.2.2
  change 0 ≤ gain*(2-gain)/3 -
    (∫ q in p..(1-p), (1-q)*(2*(q*gain)*(1-q*gain))+
      q*(2*((1-q)*gain)*(1-(1-q)*gain))) ∧
    gain*(2-gain)/3 -
    (∫ q in p..(1-p), (1-q)*(2*(q*gain)*(1-q*gain))+
      q*(2*((1-q)*gain)*(1-(1-q)*gain))) ≤ 2*p^2 at hTrunc
  change (∫ q in p..(1-p), (1-q)*(2*(q*gain)*(1-q*gain))+
      q*(2*((1-q)*gain)*(1-(1-q)*gain))) = coefficient at hAnalyticInt
  rw [hAnalyticInt] at hTrunc
  have hProfileInt : (∫ q in p..(1-p),profile q) = coefficient := by
    rw [← hAnalyticInt]
    apply intervalIntegral.integral_congr
    intro q hq
    have hq' : q ∈ Icc p (1-p) := by simpa only [uIcc_of_le hpab] using hq
    have ha := maynardSmithHaigh_diversity_profile_log_error_and_averages p q c hp hq' hc
    exact ha.2.2.2.2.1.symm
  have hError : |(∫ q in p..(1-p),average q)-coefficient| ≤ (1-2*p)*E := by
    rw [← hProfileInt,← intervalIntegral.integral_sub hInt (hProfile.intervalIntegrable p (1-p))]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := p) (b := 1-p) (C := E) (f := fun q => average q-profile q) (fun q hq => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1-p-p by linarith only [hlen])] at hb
      nlinarith only [hb]
    · rw [Real.norm_eq_abs]
      rw [uIoc_of_le hpab] at hq
      exact hPoint q ⟨hq.1.le,hq.2⟩
  have hNormalized : |(∫ q in p..(1-p),average q)/(1-2*p)-
      gain*(2-gain)*(((1:ℝ)/3-2*p^2+(4/3:ℝ)*p^3)/(1-2*p))| ≤ E := by
    have he : (∫ q in p..(1-p),average q)/(1-2*p)-
        gain*(2-gain)*(((1:ℝ)/3-2*p^2+(4/3:ℝ)*p^3)/(1-2*p)) =
        ((∫ q in p..(1-p),average q)-coefficient)/(1-2*p) := by
      dsimp only [coefficient]
      ring
    rw [he,abs_div,abs_of_pos hlen]
    exact (div_le_iff₀ hlen).mpr (by nlinarith only [hError])
  have hExtension : |(∫ q in p..(1-p),average q)-gain*(2-gain)/3| ≤
      (1-2*p)*E+2*p^2 := by
    calc
      _ ≤ |(∫ q in p..(1-p),average q)-coefficient|+
          |coefficient-gain*(2-gain)/3| := abs_sub_le _ _ _
      _ = |(∫ q in p..(1-p),average q)-coefficient|+
          (gain*(2-gain)/3-coefficient) := by
        rw [abs_sub_comm coefficient,abs_of_nonneg hTrunc.1]
      _ ≤ _ := add_le_add hError hTrunc.2
  exact ⟨hAverage,hInt,hError,hNormalized,hExtension⟩

end Rhone.Diffusion
