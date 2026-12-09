/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerFiniteProfile
public import Rhone.Diffusion.Polynomial.SimplexRowColumnQuadraticMean
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerSecondMomentTail
public import Rhone.Diffusion.WrightFisher.Selection.MeanAbsorptionTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite-selection quadratic marker profile error -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

set_option maxHeartbeats 400000 in
theorem twoLocus_successful_terminal_marker_quadratic_error_le
    (p q c sigma : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hSigma : 1 ≤ sigma)
    (P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ))
    (hP :
      IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - q), (1 - p) * q]] g.1 g.2) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P) = 0))
    (T : ℝ≥0) :
    let beta : ℝ := q * (1 - p) *
      (1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c)
    let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
    let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
      wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
    let Q := ProbabilityTheory.cond P
      ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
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
    Integrable (fun w => (B (w (tau w).toNNReal) - beta) ^ 2) Q ∧
      Integrable (fun w => 2 * B (w (tau w).toNNReal) *
        (1 - B (w (tau w).toNNReal))) Q ∧
      (∫ w, (B (w (tau w).toNNReal) - beta) ^ 2 ∂Q) ≤ squareError ∧
      |(∫ w, 2 * B (w (tau w).toNNReal) *
        (1 - B (w (tau w).toNNReal)) ∂Q) - 2 * beta * (1 - beta)| ≤
        2 * meanError + 2 * squareError := by
  classical
  intro beta B tau Q kappa L M lifetime meanError squareError
  have hConditioning {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (E : Set Ω) (hE : MeasurableSet E) (hμE : μ E ≠ 0)
      (g : Ω → ℝ) (hg : Measurable g)
      (hRange : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) 1) :
      Integrable g μ ∧ Integrable g (ProbabilityTheory.cond μ E) ∧
        |(∫ ω, g ω ∂ProbabilityTheory.cond μ E) - ∫ ω, g ω ∂μ| ≤
          1 - (μ E).toReal := by
    let Q := ProbabilityTheory.cond μ E
    have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hμE
    have hQRange : ∀ᵐ ω ∂Q, g ω ∈ Icc (0 : ℝ) 1 :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le hRange
    have hInt (ν : Measure Ω) [IsFiniteMeasure ν]
        (hν : ∀ᵐ ω ∂ν, g ω ∈ Icc (0 : ℝ) 1) : Integrable g ν := by
      refine Integrable.of_bound hg.aestronglyMeasurable 1 ?_
      filter_upwards [hν] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
      exact hω.2
    have hμi : Integrable g μ := hInt μ hRange
    have hQi : Integrable g Q := hInt Q hQRange
    let a : ℝ := (μ E).toReal
    let b : ℝ := ∫ ω, g ω ∂Q
    let r : ℝ := ∫ ω in Eᶜ, g ω ∂μ
    have ha : 0 < a := ENNReal.toReal_pos hμE (measure_ne_top μ E)
    have ha1 : a ≤ 1 := measureReal_le_one
    have hb0 : 0 ≤ b := integral_nonneg_of_ae (hQRange.mono fun _ hω => hω.1)
    have hb1 : b ≤ 1 := by
      calc
        b ≤ ∫ _ : Ω, (1 : ℝ) ∂Q :=
          integral_mono_ae hQi (integrable_const 1) (hQRange.mono fun _ hω => hω.2)
        _ = 1 := by simp
    have hr0 : 0 ≤ r :=
      integral_nonneg_of_ae ((ae_restrict_of_ae hRange).mono fun _ hω => hω.1)
    have hr1 : r ≤ 1 - a := by
      calc
        r ≤ ∫ _ : Ω in Eᶜ, (1 : ℝ) ∂μ :=
          integral_mono_ae hμi.integrableOn (integrable_const 1)
            ((ae_restrict_of_ae hRange).mono fun _ hω => hω.2)
        _ = μ.real Eᶜ := by simp
        _ = 1 - a := probReal_compl_eq_one_sub hE
    have hcond : b = (∫ ω in E, g ω ∂μ) / a := by
      dsimp only [b, Q, a, ProbabilityTheory.cond]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      exact inv_mul_eq_div _ _
    have hsplit : (∫ ω, g ω ∂μ) = a * b + r := by
      have he : a * b = ∫ ω in E, g ω ∂μ := by
        rw [hcond]
        field_simp
      rw [he]
      exact (integral_add_compl hE hμi).symm
    refine ⟨hμi, hQi, ?_⟩
    change |b - ∫ ω, g ω ∂μ| ≤ 1 - a
    rw [hsplit]
    apply abs_le.mpr
    constructor
    · have hnonneg : 0 ≤ (1 - a) * b := mul_nonneg (sub_nonneg.mpr ha1) hb0
      nlinarith only [hr1, hnonneg]
    · have hprod : (1 - a) * b ≤ 1 - a :=
        mul_le_of_le_one_right (sub_nonneg.mpr ha1) hb1
      nlinarith only [hr0, hprod]
  have hTrajectory (p q c : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
      (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
      let y : ℝ → ℝ := fun u => p * Real.exp u / (1 - p + p * Real.exp u)
      let Qf : ℝ → ℝ := fun u => c * q * ∫ v in (0 : ℝ)..u,
        (1 - y v) * Real.exp (-c * v)
      let Rb : ℝ → ℝ := fun u => Qf u + q * Real.exp (-c * u)
      ∃ Phi : C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
        (∀ t : ℝ≥0, Phi t = fun g : Fin 2 × Fin 2 =>
          ![![y t * (1 - Qf t), y t * Qf t],
            ![(1 - y t) * (1 - Rb t), (1 - y t) * Rb t]] g.1 g.2) ∧
        Phi 0 = (fun g : Fin 2 × Fin 2 =>
          ![![p, 0], ![(1 - p) * (1 - q), (1 - p) * q]] g.1 g.2) ∧
        (∀ t : ℝ≥0, Phi t ∈ gameteSimplex 2 2) ∧
        (∀ u : ℝ, 0 < u → ∀ g : Fin 2 × Fin 2,
          HasDerivAt (fun v : ℝ => Phi v.toNNReal g)
            (MvPolynomial.eval (Phi u.toNNReal)
              (twoLocusDrift 0 0 c (fun _ : Fin 2 => (1 / 2 : ℝ))
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (0 : Fin 2) 1 g)) u)
      := by
    dsimp only
    let y : ℝ → ℝ := fun u => p * Real.exp u / (1 - p + p * Real.exp u)
    let Qf : ℝ → ℝ := fun u => c * q * ∫ v in (0 : ℝ)..u,
      (1 - y v) * Real.exp (-c * v)
    let Rb : ℝ → ℝ := fun u => Qf u + q * Real.exp (-c * u)
    have hden (u : ℝ) : 0 < 1 - p + p * Real.exp u :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos hp.1 (Real.exp_pos u))
    have hy (u : ℝ) : y u ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (mul_nonneg hp.1.le (Real.exp_pos u).le) (hden u).le
      · exact (div_le_one (hden u)).mpr (by linarith [hp.2])
    have hy0 : y 0 = p := by simp [y, show 1 - p + p = 1 by ring]
    have hyD (u : ℝ) : HasDerivAt y (y u * (1 - y u)) u := by
      have hn := (Real.hasDerivAt_exp u).const_mul p
      have hd := (hasDerivAt_const u (1 - p)).add hn
      convert hn.div hd (ne_of_gt (hden u)) using 1
      dsimp [y]
      field_simp [(hden u).ne']
      ring
    have hyC : Continuous y := continuous_iff_continuousAt.mpr fun u => (hyD u).continuousAt
    have hE (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-c * v))
        (Real.exp (-c * u) * -c) u :=
      by simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul (-c)).exp
    have hEC : Continuous (fun v : ℝ => Real.exp (-c * v)) := by fun_prop
    have hIC : Continuous (fun v : ℝ => (1 - y v) * Real.exp (-c * v)) :=
      (continuous_const.sub hyC).mul hEC
    have hQD (u : ℝ) : HasDerivAt Qf
        (c * q * (1 - y u) * Real.exp (-c * u)) u := by
      convert (intervalIntegral.integral_hasDerivAt_right (hIC.intervalIntegrable 0 u)
        hIC.aestronglyMeasurable.stronglyMeasurableAtFilter hIC.continuousAt).const_mul (c * q)
        using 1
      ring
    have hQC : Continuous Qf := continuous_iff_continuousAt.mpr fun u => (hQD u).continuousAt
    have hRD (u : ℝ) : HasDerivAt Rb (- (c * q * y u * Real.exp (-c * u))) u := by
      convert (hQD u).add ((hE u).const_mul q) using 1
      ring
    have hRC : Continuous Rb := continuous_iff_continuousAt.mpr fun u => (hRD u).continuousAt
    have hQ0 : Qf 0 = 0 := by simp [Qf]
    have hR0 : Rb 0 = q := by simp [Rb, hQ0]
    have hQnonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Qf u := by
      exact mul_nonneg (mul_nonneg hc hq.1) (intervalIntegral.integral_nonneg hu
        fun v _ => mul_nonneg (sub_nonneg.mpr (hy v).2) (Real.exp_pos _).le)
    have hQR (u : ℝ) : Qf u ≤ Rb u := by
      dsimp only [Rb]
      exact le_add_of_nonneg_right (mul_nonneg hq.1 (Real.exp_pos _).le)
    have hRanti : Antitone Rb := antitone_of_hasDerivAt_nonpos hRD fun u => by
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg hc hq.1) (hy u).1)
        (Real.exp_pos _).le)
    have hRq {u : ℝ} (hu : 0 ≤ u) : Rb u ≤ q := by simpa only [hR0] using hRanti hu
    let f : ℝ → Fin 2 × Fin 2 → ℝ := fun u g =>
      ![![y u * (1 - Qf u), y u * Qf u],
        ![(1 - y u) * (1 - Rb u), (1 - y u) * Rb u]] g.1 g.2
    have hfC : Continuous f := by
      apply continuous_pi
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · change Continuous (fun u : ℝ => y u * (1 - Qf u))
        exact hyC.mul (continuous_const.sub hQC)
      · change Continuous (fun u : ℝ => y u * Qf u)
        exact hyC.mul hQC
      · change Continuous (fun u : ℝ => (1 - y u) * (1 - Rb u))
        exact (continuous_const.sub hyC).mul (continuous_const.sub hRC)
      · change Continuous (fun u : ℝ => (1 - y u) * Rb u)
        exact (continuous_const.sub hyC).mul hRC
    let Phi : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := ⟨fun t => f t, hfC.comp NNReal.continuous_coe⟩
    refine ⟨Phi, fun _ => rfl, ?_, ?_, ?_⟩
    · ext g
      rcases g with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [Phi, f, hy0, hQ0, hR0]
    · intro t
      constructor
      · rintro ⟨i, j⟩
        have hQ := hQnonneg t.coe_nonneg
        have hR : 0 ≤ Rb t := hQ.trans (hQR t)
        have hQ1 : Qf t ≤ 1 := (hQR t).trans ((hRq t.coe_nonneg).trans hq.2)
        have hR1 : Rb t ≤ 1 := (hRq t.coe_nonneg).trans hq.2
        fin_cases i <;> fin_cases j
        · change 0 ≤ y t * (1 - Qf t)
          exact mul_nonneg (hy t).1 (sub_nonneg.mpr hQ1)
        · change 0 ≤ y t * Qf t
          exact mul_nonneg (hy t).1 hQ
        · change 0 ≤ (1 - y t) * (1 - Rb t)
          exact mul_nonneg (sub_nonneg.mpr (hy t).2) (sub_nonneg.mpr hR1)
        · change 0 ≤ (1 - y t) * Rb t
          exact mul_nonneg (sub_nonneg.mpr (hy t).2) hR
      · simp only [Phi, ContinuousMap.coe_mk, f, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    · intro u hu g
      have heq : (fun v : ℝ => Phi v.toNNReal g) =ᶠ[nhds u] (fun v => f v g) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
        simp only [Phi, ContinuousMap.coe_mk, Real.coe_toNNReal v hv.le]
      have hRrel : Rb u = Qf u + q * Real.exp (-c * u) := rfl
      have hPhi : Phi u.toNNReal = f u := by
        simp only [Phi, ContinuousMap.coe_mk, Real.coe_toNNReal u hu.le]
      rcases g with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      all_goals
        apply HasDerivAt.congr_of_eventuallyEq _ heq
        rw [hPhi]
      · convert (hyD u).mul ((hasDerivAt_const u 1).sub (hQD u)) using 1 <;>
          (try funext v) <;> (try simp only [Pi.mul_apply, Pi.sub_apply]) <;>
          (simp [f, twoLocusDrift, neutralDrift, margA, margB, Fin.sum_univ_two, hRrel]; try ring)
      · convert (hyD u).mul (hQD u) using 1 <;>
          (try funext v) <;> (try simp only [Pi.mul_apply]) <;>
          (simp [f, twoLocusDrift, neutralDrift, margA, margB, Fin.sum_univ_two, hRrel]; try ring)
      · convert ((hasDerivAt_const u 1).sub (hyD u)).mul
          ((hasDerivAt_const u 1).sub (hRD u)) using 1 <;>
          (try funext v) <;> (try simp only [Pi.mul_apply, Pi.sub_apply]) <;>
          (simp [f, twoLocusDrift, neutralDrift, margA, margB, Fin.sum_univ_two, hRrel]; try ring)
      · convert ((hasDerivAt_const u 1).sub (hyD u)).mul (hRD u) using 1 <;>
          (try funext v) <;> (try simp only [Pi.mul_apply, Pi.sub_apply]) <;>
          (simp [f, twoLocusDrift, neutralDrift, margA, margB, Fin.sum_univ_two, hRrel]; try ring)
  have hProfileTail (p q c : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1)
      (hq : q ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
      let y : ℝ → ℝ := fun u => p * Real.exp u / (1 - p + p * Real.exp u)
      let Qf : ℝ → ℝ := fun u => c * q * ∫ v in (0 : ℝ)..u,
        (1 - y v) * Real.exp (-c * v)
      let b : ℝ → ℝ := fun u => Qf u + (1 - y u) * q * Real.exp (-c * u)
      Tendsto y atTop (𝓝 1) ∧
        (∀ u : ℝ, 0 ≤ u → |b u - q * (1 - p) *
          (1 - ∫ t in (0 : ℝ)..1,
            Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c)| ≤ 1 - y u) := by
    intro y Qf b
    have hden (u : ℝ) : 0 < 1 - p + p * Real.exp u :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos hp.1 (Real.exp_pos u))
    have hyc : Continuous y := by
      dsimp only [y]
      exact (continuous_const.mul Real.continuous_exp).div
        (continuous_const.add (continuous_const.mul Real.continuous_exp))
        (fun u => (hden u).ne')
    have hynormal (u : ℝ) : y u = p / (p + (1 - p) * Real.exp (-u)) := by
      rw [Real.exp_neg]
      dsimp only [y]
      have he := (Real.exp_pos u).ne'
      have hd : p + (1 - p) * (Real.exp u)⁻¹ ≠ 0 :=
        (add_pos_of_pos_of_nonneg hp.1
          (mul_nonneg (sub_nonneg.mpr hp.2) (inv_nonneg.mpr (Real.exp_pos u).le))).ne'
      apply (div_eq_div_iff (hden u).ne' hd).mpr
      field_simp [he]
      ring
    have hylim : Tendsto y atTop (𝓝 1) := by
      have hd : Tendsto (fun u : ℝ => p + (1 - p) * Real.exp (-u)) atTop
          (𝓝 (p + (1 - p) * 0)) := tendsto_const_nhds.add
        (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
      have he := (show Tendsto (fun _ : ℝ => p) atTop (𝓝 p) from
        tendsto_const_nhds).div hd (by simpa only [mul_zero, add_zero] using hp.1.ne')
      have he' : Tendsto (fun u : ℝ => p / (p + (1 - p) * Real.exp (-u))) atTop
          (𝓝 1) := by simpa only [Pi.div_def, mul_zero, add_zero, div_self hp.1.ne'] using he
      exact he'.congr' (Eventually.of_forall fun u => (hynormal u).symm)
    refine ⟨hylim, ?_⟩
    by_cases hp1 : p = 1
    · have hyone (u : ℝ) : y u = 1 := by simp [y, hp1]
      have hbone : b = fun _ => (0 : ℝ) := by
        funext u
        simp only [b, Qf, hyone, sub_self, zero_mul, intervalIntegral.integral_zero,
          mul_zero, add_zero]
      simp [hbone, hp1, hyone]
    have hpm : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp.2 hp1)
    have hyd (u : ℝ) : HasDerivAt y (y u * (1 - y u)) u := by
      have he := Real.hasDerivAt_exp u
      have hd := ((he.const_mul p).div
        ((hasDerivAt_const u (1 - p)).add (he.const_mul p)) (hden u).ne')
      change HasDerivAt y
        ((p * Real.exp u * (1 - p + p * Real.exp u) -
          p * Real.exp u * (0 + p * Real.exp u)) / (1 - p + p * Real.exp u) ^ 2) u at hd
      convert hd using 1
      dsimp only [y]
      field_simp [(hden u).ne']
      ring
    have hyzero : y 0 = p := by simp [y]
    have hypos (u : ℝ) : 0 < y u := div_pos (mul_pos hp.1 (Real.exp_pos u)) (hden u)
    have hylt (u : ℝ) : y u < 1 := by
      apply (div_lt_one (hden u)).mpr
      linarith
    have hyge (u : ℝ) (hu : 0 ≤ u) : p ≤ y u := by
      apply (le_div_iff₀ (hden u)).mpr
      have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
      nlinarith [mul_nonneg (mul_nonneg hp.1.le hpm.le) (sub_nonneg.mpr he)]
    let z : ℝ → ℝ := fun u => (y u - p) / (1 - p)
    have hzc : Continuous z := (hyc.sub continuous_const).div_const _
    have hzd (u : ℝ) : HasDerivAt z (y u * (1 - y u) / (1 - p)) u :=
      ((hyd u).sub_const p).div_const _
    have hz0 : z 0 = 0 := by simp only [z, hyzero, sub_self, zero_div]
    have hzunit (u : ℝ) (hu : 0 ≤ u) : z u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr (hyge u hu)) hpm.le, ?_⟩
      exact (div_le_one hpm).mpr (by linarith [hylt u])
    have hzlim : Tendsto z atTop (𝓝 1) := by
      have he := (hylim.sub_const p).div_const (1 - p)
      simpa only [div_self hpm.ne'] using he
    let a : ℝ → ℝ := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have hac : Continuous a := continuous_subtype_val.comp continuous_projIcc
    have haunit (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one t).property
    have hae (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a t = t := by
      dsimp only [a]
      rw [Set.projIcc_of_mem zero_le_one ht]
    let k : ℝ → ℝ := fun t => Real.rpow (p * (1 - a t) / (p + (1 - p) * a t)) c
    have hkc : Continuous k := by
      have hd (t : ℝ) : 0 < p + (1 - p) * a t :=
        add_pos_of_pos_of_nonneg hp.1 (mul_nonneg hpm.le (haunit t).1)
      exact ((continuous_const.mul (continuous_const.sub hac)).div
        (continuous_const.add (continuous_const.mul hac)) (fun t => (hd t).ne')).rpow_const
          (fun _ => Or.inr hc)
    have hkz (u : ℝ) (hu : 0 ≤ u) : k (z u) = Real.exp (-c * u) := by
      have hb : p * (1 - z u) / (p + (1 - p) * z u) = Real.exp (-u) := by
        rw [Real.exp_neg]
        dsimp only [z, y]
        field_simp [(hden u).ne', hpm.ne', (Real.exp_pos u).ne', hp.1.ne']
        ring
      dsimp only [k]
      rw [hae _ (hzunit u hu), hb, Real.rpow_eq_pow, ← Real.exp_mul]
      congr 1
      ring
    let H : ℝ → ℝ := fun u => (1 - y u) * Real.exp (-c * u)
    have hHc : Continuous H := (continuous_const.sub hyc).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hbd (u : ℝ) : HasDerivAt b (-q * Real.exp (-c * u) * y u * (1 - y u)) u := by
      have hE := (Real.hasDerivAt_exp (-c * u)).comp u
        ((hasDerivAt_id u).const_mul (-c))
      have hQ := ((hHc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul (c * q)
      have hb := hQ.add ((((hasDerivAt_const u 1).sub (hyd u)).mul_const q).mul hE)
      change HasDerivAt b (c * q * H u +
        ((0 - y u * (1 - y u)) * q * Real.exp (-c * u) +
          (1 - y u) * q * (Real.exp (-c * u) * (-c * 1)))) u at hb
      convert hb using 1
      dsimp only [H]
      ring
    let J : ℝ → ℝ := fun t => ∫ v in (0 : ℝ)..t, k v
    have hJd (t : ℝ) : HasDerivAt J (k t) t :=
      (hkc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hJc : Continuous J := continuous_iff_continuousAt.mpr fun t => (hJd t).continuousAt
    let W : ℝ → ℝ := fun u => b u + q * (1 - p) * J (z u)
    have hWc : Continuous W := by
      have hbc : Continuous b := continuous_iff_continuousAt.mpr fun u => (hbd u).continuousAt
      exact hbc.add (continuous_const.mul (hJc.comp hzc))
    have hWd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt W 0 u := by
      have hd := (hbd u).add (((hJd (z u)).comp u (hzd u)).const_mul (q * (1 - p)))
      change HasDerivAt W (-q * Real.exp (-c * u) * y u * (1 - y u) +
        q * (1 - p) * (k (z u) * (y u * (1 - y u) / (1 - p)))) u at hd
      convert hd using 1
      rw [hkz u hu]
      field_simp [hpm.ne']
      ring
    have hWeq (u : ℝ) (hu : 0 ≤ u) : W u = W 0 := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hWc.continuousOn
        (fun v hv => hWd v hv.1.le) (intervalIntegrable_const : IntervalIntegrable
          (fun _ : ℝ => (0 : ℝ)) volume 0 u)
      simpa only [intervalIntegral.integral_zero, sub_eq_zero] using he.symm
    have hbexpr (u : ℝ) (hu : 0 ≤ u) : b u = q * (1 - p) * (1 - J (z u)) := by
      have he := hWeq u hu
      have hb0 : b 0 = (1 - p) * q := by simp [b, Qf, hyzero]
      have hJ0 : J (z 0) = 0 := by simp [J, hz0]
      dsimp only [W] at he
      rw [hb0, hJ0, mul_zero, add_zero] at he
      linarith only [he]
    have hJend : J 1 = ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      dsimp only [k]
      rw [hae t ht']
    intro u hu
    have hku (t : ℝ) : k t ∈ Icc (0 : ℝ) 1 := by
      have hd : 0 < p + (1-p)*a t :=
        add_pos_of_pos_of_nonneg hp.1 (mul_nonneg hpm.le (haunit t).1)
      have hb0 : 0 ≤ p*(1-a t)/(p+(1-p)*a t) :=
        div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr (haunit t).2)) hd.le
      have hb1 : p*(1-a t)/(p+(1-p)*a t) ≤ 1 := by
        apply (div_le_one hd).mpr
        nlinarith [(haunit t).1]
      exact ⟨Real.rpow_nonneg hb0 c, Real.rpow_le_one hb0 hb1 hc⟩
    have hz := hzunit u hu
    have hJdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (_ : t ∈ uIcc (z u) 1) => hJd t) (hkc.intervalIntegrable (z u) 1)
    have hi0 : 0 ≤ J 1 - J (z u) := by
      rw [← hJdiff]
      exact intervalIntegral.integral_nonneg_of_forall hz.2 (fun t => (hku t).1)
    have hi1 : J 1 - J (z u) ≤ 1 - z u := by
      rw [← hJdiff]
      have hm := intervalIntegral.integral_mono_on (μ := volume) hz.2
        (hkc.intervalIntegrable (z u) 1) (intervalIntegrable_const (c := (1 : ℝ)))
        (fun t _ => (hku t).2)
      simpa using hm
    rw [hbexpr u hu, ← hJend]
    have heq : q*(1-p)*(1-J (z u)) - q*(1-p)*(1-J 1) =
        q*(1-p)*(J 1-J (z u)) := by ring
    rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hq.1 hpm.le) hi0)]
    calc
      _ ≤ q*(1-p)*(1-z u) := mul_le_mul_of_nonneg_left hi1 (mul_nonneg hq.1 hpm.le)
      _ = q*(1-y u) := by dsimp only [z]; field_simp; ring
      _ ≤ 1-y u := mul_le_of_le_one_left (sub_nonneg.mpr (hylt u).le) hq.2
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let x : G → ℝ := fun g =>
    ![![p, 0], ![(1-p)*(1-q), (1-p)*q]] g.1 g.2
  obtain ⟨phi, hFormula, hStart, hSimplex, hDeriv⟩ := hTrajectory p q c hp hq hc
  have hx : x ∈ gameteSimplex 2 2 := by simpa only [hStart] using hSimplex 0
  have hxp : MvPolynomial.eval x (margA (KB := 2) (0 : Fin 2)) = p := by
    simp [x, margA, Fin.sum_univ_two]
  have hTail := twoLocus_successful_terminal_marker_mean_tail_le sigma hSigma
    (mul_nonneg hc (zero_lt_one.trans_le hSigma).le)
    (x0 := ⟨x,hx⟩) (j := (1 : Fin 2)) hP (by rw [hxp]; exact hp.1)
  let Y : (G → ℝ) → ℝ := fun z => ∑ j : Fin 2, z (0,j)
  let y : ℝ → ℝ := fun u => p*Real.exp u/(1-p+p*Real.exp u)
  let Qf : ℝ → ℝ := fun u => c*q*∫ v in (0 : ℝ)..u, (1-y v)*Real.exp (-c*v)
  let b : ℝ → ℝ := fun u => Qf u+(1-y u)*q*Real.exp (-c*u)
  have hRow : Y (phi T) = y T := by
    rw [hFormula T]
    simp only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change y T*(1-Qf T)+y T*Qf T = y T
    ring
  have hCol : B (phi T) = b T := by
    rw [hFormula T]
    simp only [B, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change y T*Qf T+(1-y T)*(Qf T+q*Real.exp (-c*T)) = b T
    dsimp only [b]; ring
  let V : E → C(ℝ≥0,ℝ) := twoLocusFavoredHalfPath (0 : Fin 2)
  let F : Set E := V ⁻¹' wfFirstOneBeforeZero
  have hVm : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (MvPolynomial.continuous_eval (margA (KB := 2) (0 : Fin 2))).measurable.comp
      (ContinuousMap.measurable_eval ((1/2 : ℝ≥0)*u))
  have hFm : MeasurableSet F := hVm measurableSet_wfFirstOneBeforeZero
  have hnu : ∑ j : Fin 2, (1/2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
  have hscalar : IsWrightFisherSelectionMutationDiffusionLaw (sigma/2) 0 0 p (P.map V) := by
    have hh := twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
      (rho := c*sigma) (sigma := sigma) (piA := fun _ : Fin 2 => (1/2 : ℝ))
      (piB := fun _ : Fin 2 => (1/2 : ℝ)) (i0 := (0 : Fin 2)) hnu hP
    simpa [twoLocusFavoredHalfLaw, margA, Fin.sum_univ_two, V] using hh
  have hmass : P F = ENNReal.ofReal (kimuraFixationFn (sigma/2) p) := by
    have hh := hscalar.first_one_before_zero_probability
    change P.map V wfFirstOneBeforeZero = _ at hh
    rw [Measure.map_apply hVm measurableSet_wfFirstOneBeforeZero] at hh
    exact hh
  have hkpos : 0 < kimuraFixationFn (sigma/2) p := by
    obtain ⟨_,m,_,hm,_,hgeo⟩ := kimuraFixationFn_geometry (sigma/2)
    exact (mul_pos hm hp.1).trans_le (hgeo p ⟨hp.1.le,hp.2⟩).2.2.1
  have hpositive : P F ≠ 0 := by rw [hmass]; exact (ENNReal.ofReal_pos.mpr hkpos).ne'
  have hreal : (P F).toReal = kimuraFixationFn (sigma/2) p := by
    rw [hmass, ENNReal.toReal_ofReal hkpos.le]
  let : IsProbabilityMeasure P := hP.1
  let t : ℝ≥0 := ((T : ℝ)/sigma).toNNReal
  let m : ℝ := (T : ℝ)*Real.exp (2*(9*c+5)*T)/sigma
  have hm : 0 ≤ m := div_nonneg (mul_nonneg T.coe_nonneg (Real.exp_pos _).le)
    (zero_lt_one.trans_le hSigma).le
  have hFluid := twoLocus_fastTime_quadratic_mean_le hSigma hc hx hP
    phi hStart hSimplex hDeriv T
  have hBounds := twoLocus_rowColumn_quadratic_mean_le P (fun w : E => w t)
    (ContinuousMap.measurable_eval _)
    (hP.2.2.1.mono fun w hw => hw _) (phi T) (hSimplex T)
  have hUnit {z : G → ℝ} (hz : z ∈ gameteSimplex 2 2) :
      Y z ∈ Icc (0 : ℝ) 1 ∧ B z ∈ Icc (0 : ℝ) 1 := by
    have hs := hz.2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hs
    simp only [Y,B,Fin.sum_univ_two]
    have h00 := hz.1 (0,0)
    have h01 := hz.1 (0,1)
    have h10 := hz.1 (1,0)
    have h11 := hz.1 (1,1)
    constructor <;> constructor <;> linarith
  have hBound (a a0 : ℝ) (ha : (a-a0)^2 ≤ 2*∫ w : E, ∑ g : G,
      (w t g-phi T g)^2 ∂P) : |a-a0| ≤ 2*Real.sqrt m := by
    have hh : (a-a0)^2 ≤ 4*m := by
      calc
        _ ≤ _ := ha
        _ ≤ 2*(2*T*Real.exp (2*(9*c+5)*T)/sigma) :=
          mul_le_mul_of_nonneg_left hFluid (by norm_num)
        _ = _ := by dsimp only [m]; ring
    have hs := Real.sq_sqrt hm
    have hs0 := Real.sqrt_nonneg m
    have habs := sq_abs (a-a0)
    nlinarith [abs_nonneg (a-a0)]
  have hRawY : |(∫ w : E, Y (w t) ∂P)-y T| ≤ 2*Real.sqrt m := by
    rw [← hRow]
    exact hBound _ _ hBounds.2.2.2.1
  have hRawB : |(∫ w : E, B (w t) ∂P)-b T| ≤ 2*Real.sqrt m := by
    rw [← hCol]
    exact hBound _ _ hBounds.2.2.2.2
  have hYm : Measurable Y := by dsimp only [Y]; fun_prop
  have hBm : Measurable B := by dsimp only [B]; fun_prop
  have hCondY := (hConditioning P F hFm hpositive (fun w : E => Y (w t))
    (hYm.comp (ContinuousMap.measurable_eval _))
    (hP.2.2.1.mono fun w hw => (hUnit (hw t)).1)).2.2
  have hCondB := (hConditioning P F hFm hpositive (fun w : E => B (w t))
    (hBm.comp (ContinuousMap.measurable_eval _))
    (hP.2.2.1.mono fun w hw => (hUnit (hw t)).2)).2.2
  rw [hreal] at hCondY hCondB
  have hYerr : |(∫ w : E, Y (w t) ∂Q)-y T| ≤
      2*Real.sqrt m + (1-kimuraFixationFn (sigma/2) p) := by
    calc
      _ ≤ |(∫ w : E, Y (w t) ∂Q)-∫ w : E, Y (w t) ∂P| +
          |(∫ w : E, Y (w t) ∂P)-y T| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hCondY,hRawY]
  have hBerr : |(∫ w : E, B (w t) ∂Q)-b T| ≤
      2*Real.sqrt m + (1-kimuraFixationFn (sigma/2) p) := by
    calc
      _ ≤ |(∫ w : E, B (w t) ∂Q)-∫ w : E, B (w t) ∂P| +
          |(∫ w : E, B (w t) ∂P)-b T| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hCondB,hRawB]
  let : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hpositive
  have hFirst := twoLocus_successful_terminal_marker_mean_error_le
    p q c sigma hp hq hc hSigma P hP T
  change Integrable (fun w => B (w (tau w).toNNReal)) Q ∧
    |(∫ w, B (w (tau w).toNNReal) ∂Q)-beta| ≤ meanError at hFirst
  have hSecond := twoLocus_successful_terminal_marker_second_moment_tail_le sigma hSigma
    (mul_nonneg hc (zero_lt_one.trans_le hSigma).le)
    (x0 := ⟨x,hx⟩) (j := (1 : Fin 2)) hP (by rw [hxp]; exact hp.1)
  have hBeta : beta ∈ Icc (0 : ℝ) 1 := by
    have hrange (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        Real.rpow (p*(1-u)/(p+(1-p)*u)) c ∈ Icc (0 : ℝ) 1 := by
      have hd : 0 < p+(1-p)*u := add_pos_of_pos_of_nonneg hp.1
        (mul_nonneg (sub_nonneg.mpr hp.2) hu.1)
      have hb0 : 0 ≤ p*(1-u)/(p+(1-p)*u) :=
        div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hu.2)) hd.le
      have hb1 : p*(1-u)/(p+(1-p)*u) ≤ 1 := by
        apply (div_le_one hd).mpr
        nlinarith only [hu.1]
      exact ⟨Real.rpow_nonneg hb0 c,Real.rpow_le_one hb0 hb1 hc⟩
    have hi0 : 0 ≤ ∫ u in (0 : ℝ)..1,
        Real.rpow (p*(1-u)/(p+(1-p)*u)) c :=
      intervalIntegral.integral_nonneg zero_le_one (fun u hu => (hrange u hu).1)
    have hcont : ContinuousOn (fun u : ℝ => Real.rpow (p*(1-u)/(p+(1-p)*u)) c)
        (Icc (0 : ℝ) 1) := by
      apply ContinuousOn.rpow_const
      · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun u hu => (add_pos_of_pos_of_nonneg hp.1
            (mul_nonneg (sub_nonneg.mpr hp.2) hu.1)).ne')
      · exact fun _ _ => Or.inr hc
    have hi1 : (∫ u in (0 : ℝ)..1,
        Real.rpow (p*(1-u)/(p+(1-p)*u)) c) ≤ 1 := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (hcont.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (c := (1 : ℝ)))
        (fun u hu => (hrange u hu).2)
      simpa using hm
    have hqp0 : 0 ≤ q*(1-p) := mul_nonneg hq.1 (sub_nonneg.mpr hp.2)
    have hqp1 : q*(1-p) ≤ 1 :=
      (mul_le_of_le_one_left (sub_nonneg.mpr hp.2) hq.2).trans (by linarith [hp.1])
    dsimp only [beta]
    refine ⟨mul_nonneg hqp0 (sub_nonneg.mpr hi1), ?_⟩
    exact (mul_le_of_le_one_right hqp0 (by linarith only [hi0])).trans hqp1
  have hDet : |b T-beta| ≤ L := (hProfileTail p q c hp hq hc).2 T T.coe_nonneg
  have hL : 0 ≤ L := (abs_nonneg _).trans hDet
  have hDetSq : (b T-beta)^2 ≤ L^2 := by
    have hs := (sq_le_sq₀ (abs_nonneg (b T-beta)) hL).mpr hDet
    simpa only [sq_abs] using hs
  have hFiniteRange : ∀ᵐ w : E ∂P, (B (w t)-beta)^2 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hP.2.2.1] with w hw
    have hu := (hUnit (hw t)).2
    refine ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr ?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [hu.1,hu.2,hBeta.1,hBeta.2]
  have hCondCenter := hConditioning P F hFm hpositive (fun w : E => (B (w t)-beta)^2)
    (((hBm.comp (ContinuousMap.measurable_eval _)).sub_const beta).pow_const 2) hFiniteRange
  rw [hreal] at hCondCenter
  let A : (G → ℝ) → ℝ := fun z => ∑ g : G, (z g-phi T g)^2
  have hColumn (z : G → ℝ) : (B z-b T)^2 ≤ 2*A z := by
    rw [← hCol]
    dsimp only [G,B,A]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
    nlinarith only [sq_nonneg ((z (0,1)-phi T (0,1))-(z (1,1)-phi T (1,1))),
      sq_nonneg (z (0,0)-phi T (0,0)),sq_nonneg (z (1,0)-phi T (1,0))]
  have hPoint (z : G → ℝ) : (B z-beta)^2 ≤ 4*A z+2*L^2 := by
    nlinarith only [hColumn z,hDetSq,sq_nonneg ((B z-b T)-(b T-beta))]
  have hRawCenter : (∫ w : E, (B (w t)-beta)^2 ∂P) ≤ 8*M+2*L^2 := by
    have hm := integral_mono_ae hCondCenter.1
      ((hBounds.1.const_mul 4).add (integrable_const (2*L^2)))
      (Eventually.of_forall fun w : E => hPoint (w t))
    simp only [Pi.add_apply] at hm
    rw [integral_add (hBounds.1.const_mul 4) (integrable_const (2*L^2)),
      integral_const_mul] at hm
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hm
    have hf : (∫ w : E, A (w t) ∂P) ≤ 2*M := by
      exact hFluid.trans_eq (by dsimp only [M]; ring)
    change (∫ w : E, (B (w t)-beta)^2 ∂P) ≤
      4*(∫ w : E, A (w t) ∂P)+2*L^2 at hm
    linarith only [hm,hf]
  have hFiniteCenter : (∫ w : E, (B (w t)-beta)^2 ∂Q) ≤ 8*M+2*L^2+(1-kappa) := by
    have he := le_abs_self ((∫ w : E, (B (w t)-beta)^2 ∂Q)-
      ∫ w : E, (B (w t)-beta)^2 ∂P)
    linarith only [hCondCenter.2.2,hRawCenter,he]
  have hScalarFinite : (∫⁻ v, wfFirstBoundaryTime v ∂P.map V) ≠ ⊤ := by
    rw [hscalar.lintegral_firstBoundaryTime_eq_green]
    exact ENNReal.ofReal_ne_top
  have hScalarMean : (∫ v, (wfFirstBoundaryTime v).toReal ∂P.map V) =
      max (∫ z in (0 : ℝ)..1,
        (2*kimuraFixationFn (sigma/2) (min p z)*(1-kimuraFixationFn (sigma/2) (max p z)))/
          (z*(1-z)*deriv (kimuraFixationFn (sigma/2)) z)) 0 := by
    rw [integral_toReal measurable_wfFirstBoundaryTime.aemeasurable
      (ae_lt_top measurable_wfFirstBoundaryTime hScalarFinite),
      hscalar.lintegral_firstBoundaryTime_eq_green,ENNReal.toReal_ofReal']
  have hRawMean : (∫ w : E, (tau w).toReal ∂P) = lifetime := by
    have he : (∫ w : E, (tau w).toReal ∂P) =
        (∫ v, (wfFirstBoundaryTime v).toReal ∂P.map V)/2 := by
      rw [integral_map hVm.aemeasurable
        measurable_wfFirstBoundaryTime.ennreal_toReal.aestronglyMeasurable]
      dsimp only [tau,V]
      simp_rw [ENNReal.toReal_div,ENNReal.toReal_ofNat]
      exact integral_div 2 _
    rw [he,hScalarMean]
  have hTime : (t : ℝ) = (T : ℝ)/sigma := Real.coe_toNNReal _
    (div_nonneg T.coe_nonneg (zero_lt_one.trans_le hSigma).le)
  let tail := 1-∫ w : E, Y (w t) ∂Q
  let rem := (lifetime+(T : ℝ)/sigma)/(2*kappa)
  have hTailMean := (hTail.2 t).2.2
  simp only [margA,map_sum,eval_X] at hTailMean
  change |(∫ w : E, B (w (tau w).toNNReal) ∂Q)-∫ w : E, B (w t) ∂Q| ≤ tail at hTailMean
  have hTailSquare : |(∫ w : E, (B (w (tau w).toNNReal))^2 ∂Q)-
      ∫ w : E, (B (w t))^2 ∂Q| ≤ 2*tail+rem := by
    have he := (hSecond.2 t).2.2
    rw [hRawMean,hTime,hxp] at he
    simpa only [Y,margA,map_sum,eval_X,tail,rem,kappa] using he
  have hExpand (f : E → ℝ) (hf : Integrable f Q) (hf2 : Integrable (fun w => (f w)^2) Q) :
      Integrable (fun w => (f w-beta)^2) Q ∧
      (∫ w, (f w-beta)^2 ∂Q) =
        (∫ w, (f w)^2 ∂Q)-2*beta*(∫ w, f w ∂Q)+beta^2 := by
    have heq (w : E) : (f w-beta)^2 = (f w)^2-2*beta*f w+beta^2 := by ring
    have hi := (hf2.sub (hf.const_mul (2*beta))).add (integrable_const (beta^2))
    refine ⟨hi.congr (Eventually.of_forall fun w => (heq w).symm), ?_⟩
    simp_rw [heq]
    rw [integral_add (f := fun w : E => (f w)^2-2*beta*f w)
      (g := fun _ : E => beta^2) (hf2.sub (hf.const_mul (2*beta)))
      (integrable_const (beta^2)),
      integral_sub (f := fun w : E => (f w)^2) (g := fun w : E => 2*beta*f w)
        hf2 (hf.const_mul (2*beta)),integral_const_mul]
    simp
    rfl
  have hTerminal := hExpand (fun w : E => B (w (tau w).toNNReal)) hFirst.1 hSecond.1
  have hFinite := hExpand (fun w : E => B (w t)) (hTail.2 t).1 (hSecond.2 t).1
  let terminalVariance := ∫ w : E, (B (w (tau w).toNNReal)-beta)^2 ∂Q
  have hVarianceNonneg : 0 ≤ terminalVariance := integral_nonneg (fun _ => sq_nonneg _)
  have hMomentAlgebra (v v0 s s0 m m0 b tail rem : ℝ)
      (hv : v = s-2*b*m+b^2) (hv0 : v0 = s0-2*b*m0+b^2)
      (hm : -2*b*(m-m0) ≤ 2*tail) (hs : s-s0 ≤ 2*tail+rem) :
      v ≤ v0+4*tail+rem := by
    linarith only [hv,hv0,hm,hs]
  have hVariance : terminalVariance ≤ squareError := by
    let d := (∫ w : E, B (w (tau w).toNNReal) ∂Q)-∫ w : E, B (w t) ∂Q
    have hMeanTerm : -2*beta*d ≤ 2*tail := by
      calc
        _ = (2*beta)*(-d) := by ring
        _ ≤ (2*beta)*|d| := mul_le_mul_of_nonneg_left (neg_le_abs d)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hBeta.1)
        _ ≤ 2*|d| := mul_le_mul_of_nonneg_right
          (by linarith only [hBeta.2]) (abs_nonneg d)
        _ ≤ 2*tail := mul_le_mul_of_nonneg_left hTailMean (by norm_num)
    have hV : terminalVariance ≤ (∫ w : E, (B (w t)-beta)^2 ∂Q)+4*tail+rem := by
      exact hMomentAlgebra _ _ _ _ _ _ beta tail rem hTerminal.2 hFinite.2 hMeanTerm
        ((le_abs_self _).trans hTailSquare)
    have hY := neg_abs_le ((∫ w : E, Y (w t) ∂Q)-y T)
    have htail : tail ≤ L+2*Real.sqrt M+(1-kappa) := by
      dsimp only [tail,L]
      change |(∫ w : E, Y (w t) ∂Q)-y T| ≤ 2*Real.sqrt M+(1-kappa) at hYerr
      linarith only [hY,hYerr]
    dsimp only [squareError]
    change terminalVariance ≤ 4*L+8*Real.sqrt M+5*(1-kappa)+8*M+2*L^2+rem
    linarith only [hV,hFiniteCenter,htail]
  have hHInt : Integrable (fun w : E => 2*B (w (tau w).toNNReal)*
      (1-B (w (tau w).toNNReal))) Q := by
    have hi : Integrable (fun w : E => 2*B (w (tau w).toNNReal)-
        2*(B (w (tau w).toNNReal))^2) Q :=
      (hFirst.1.const_mul 2).sub (hSecond.1.const_mul 2)
    apply hi.congr
    filter_upwards with w
    generalize B (w (tau w).toNNReal) = z
    ring
  refine ⟨hTerminal.1,hHInt,hVariance,?_⟩
  have hHExpand : (∫ w : E, 2*B (w (tau w).toNNReal)*(1-B (w (tau w).toNNReal)) ∂Q)-
      2*beta*(1-beta) = 2*(1-2*beta)*((∫ w : E, B (w (tau w).toNNReal) ∂Q)-beta)-
        2*terminalVariance := by
    have heq (w : E) : 2*B (w (tau w).toNNReal)*(1-B (w (tau w).toNNReal)) =
        2*B (w (tau w).toNNReal)-2*(B (w (tau w).toNNReal))^2 := by ring
    simp_rw [heq]
    rw [integral_sub (hFirst.1.const_mul 2) (hSecond.1.const_mul 2),
      integral_const_mul,integral_const_mul]
    dsimp only [terminalVariance]
    rw [hTerminal.2]
    ring
  rw [hHExpand]
  have hcoef : |1-2*beta| ≤ 1 := abs_le.mpr ⟨by linarith only [hBeta.2],by linarith only [hBeta.1]⟩
  calc
    _ ≤ |2*(1-2*beta)*((∫ w : E, B (w (tau w).toNNReal) ∂Q)-beta)|+
        |2*terminalVariance| := abs_sub _ _
    _ = 2*|1-2*beta| * |(∫ w : E, B (w (tau w).toNNReal) ∂Q)-beta|+
        2*terminalVariance := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hVarianceNonneg]
      norm_num
    _ ≤ 2*|(∫ w : E, B (w (tau w).toNNReal) ∂Q)-beta|+2*terminalVariance := by
      nlinarith only [mul_le_mul_of_nonneg_right hcoef
        (abs_nonneg ((∫ w : E, B (w (tau w).toNNReal) ∂Q)-beta))]
    _ ≤ _ := by linarith only [hFirst.2,hVariance]

end Rhone.Diffusion
