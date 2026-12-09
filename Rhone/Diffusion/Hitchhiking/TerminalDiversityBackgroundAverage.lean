/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerFiniteQuadraticProfile
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityProfile

/-! # Successful terminal diversity averaged over founder backgrounds. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- Source: maynard_smith_haigh1974, “sec. 3, pp. 28–29”. -/
theorem twoLocus_successful_terminal_diversity_background_average_error_le
    (p q c sigma : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq : q ∈ Set.Icc p (1 - p)) (hc : 0 ≤ c) (hSigma : 1 ≤ sigma)
    (P : Fin 2 → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ))
    (hP :
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P i) ∧
      (∀ᵐ w ∂P i, w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P i, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P i) = 0))
    (T : ℝ≥0) :
    let gain : ℝ := 1 - ∫ t in (0 : ℝ)..1,
      Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
    let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
    let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
      wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
    let Q : Fin 2 → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := fun i =>
      ProbabilityTheory.cond (P i)
        ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
    let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
      2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
    let average := (1 - q) * (∫ w, Hterminal w ∂Q 0) +
      q * (∫ w, Hterminal w ∂Q 1)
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
    (∀ i : Fin 2, Integrable Hterminal (Q i)) ∧
      |average - 2 * q * (1 - q) * gain * (2 - gain)| ≤
        2 * meanError + 2 * squareError ∧
      average ≤ 2 * q * (1 - q) + 2 * meanError + 2 * squareError := by
  intro gain B tau Q Hterminal average kappa L M lifetime meanError squareError
  have hpOne : p ≤ 1 := by linarith [hp.2]
  have hpm : 0 < 1-p := by linarith [hp.2]
  have hq0 : 0 ≤ q := hp.1.le.trans hq.1
  have hq1 : q ≤ 1 := hq.2.trans (by linarith [hp.1])
  have hBack0 : q/(1-p) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hq0 hpm.le,(div_le_one hpm).mpr hq.2⟩
  have hBack1 : (1-q)/(1-p) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hq1) hpm.le,(div_le_one hpm).mpr ?_⟩
    linarith only [hq.1]
  have h0 := twoLocus_successful_terminal_marker_quadratic_error_le
    p (q/(1-p)) c sigma ⟨hp.1,hpOne⟩ hBack0 hc hSigma (P 0) (by simpa using hP 0) T
  have h1 := twoLocus_successful_terminal_marker_quadratic_error_le
    p ((1-q)/(1-p)) c sigma ⟨hp.1,hpOne⟩ hBack1 hc hSigma (P 1) (by simpa using hP 1) T
  have hInt0 : Integrable Hterminal (Q 0) := h0.2.1
  have hInt1 : Integrable Hterminal (Q 1) := h1.2.1
  have hd0 := h0.2.2.2
  have hd1 := h1.2.2.2
  change |(∫ w, Hterminal w ∂Q 0)-
    2*(q/(1-p)*(1-p)*gain)*(1-q/(1-p)*(1-p)*gain)| ≤
      2*meanError+2*squareError at hd0
  change |(∫ w, Hterminal w ∂Q 1)-
    2*((1-q)/(1-p)*(1-p)*gain)*(1-(1-q)/(1-p)*(1-p)*gain)| ≤
      2*meanError+2*squareError at hd1
  have hCancel0 : q/(1-p)*(1-p)*gain=q*gain := by field_simp
  have hCancel1 : (1-q)/(1-p)*(1-p)*gain=(1-q)*gain := by field_simp
  rw [hCancel0] at hd0
  rw [hCancel1] at hd1
  have hAnalytic := maynardSmithHaigh_diversity_profile_log_error_and_averages p q c hp hq hc
  have hAverage := hAnalytic.2.2.2.2.1
  have hDecrease := hAnalytic.2.2.2.2.2.1
  change (1-q)*(2*(q*gain)*(1-q*gain))+
    q*(2*((1-q)*gain)*(1-(1-q)*gain)) = 2*q*(1-q)*gain*(2-gain) at hAverage
  change (1-q)*(2*(q*gain)*(1-q*gain))+
    q*(2*((1-q)*gain)*(1-(1-q)*gain)) ≤ 2*q*(1-q) at hDecrease
  have hWeighted : |average-2*q*(1-q)*gain*(2-gain)| ≤
      2*meanError+2*squareError := by
    rw [← hAverage]
    have hEq : average-((1-q)*(2*(q*gain)*(1-q*gain))+
        q*(2*((1-q)*gain)*(1-(1-q)*gain))) =
        (1-q)*((∫ w,Hterminal w ∂Q 0)-2*(q*gain)*(1-q*gain))+
        q*((∫ w,Hterminal w ∂Q 1)-2*((1-q)*gain)*(1-(1-q)*gain)) := by
      dsimp only [average]
      ring
    rw [hEq]
    calc
      _ ≤ |(1-q)*((∫ w,Hterminal w ∂Q 0)-2*(q*gain)*(1-q*gain))|+
          |q*((∫ w,Hterminal w ∂Q 1)-2*((1-q)*gain)*(1-(1-q)*gain))| := abs_add_le _ _
      _ = (1-q)*|(∫ w,Hterminal w ∂Q 0)-2*(q*gain)*(1-q*gain)|+
          q*|(∫ w,Hterminal w ∂Q 1)-2*((1-q)*gain)*(1-(1-q)*gain)| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq1),abs_of_nonneg hq0]
      _ ≤ (1-q)*(2*meanError+2*squareError)+q*(2*meanError+2*squareError) :=
        add_le_add (mul_le_mul_of_nonneg_left hd0 (sub_nonneg.mpr hq1))
          (mul_le_mul_of_nonneg_left hd1 hq0)
      _ = _ := by ring
  refine ⟨?_,hWeighted,?_⟩
  · intro i
    fin_cases i
    · exact hInt0
    · exact hInt1
  · have hu := (abs_le.mp hWeighted).2
    rw [hAverage] at hDecrease
    linarith only [hu,hDecrease]

end Rhone.Diffusion
