/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerMeanTail
public import Rhone.Diffusion.TwoLocus.FastTimeFluid
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerFirstMomentProfile
public import Rhone.Diffusion.WrightFisher.Selection.StrongSelectionAbsorptionMean
public import Rhone.Diffusion.Hitchhiking.TerminalMarkerSecondMomentTail
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Successful terminal marker quadratic profile -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_quadratic_profile
    (p q c : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (P : ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ))
    (hP : ∀ sigma : ℝ, 1 ≤ sigma →
      IsProbabilityMeasure (P sigma) ∧
      (∀ᵐ w ∂P sigma, w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - q), (1 - p) * q]] g.1 g.2) ∧
      (∀ᵐ w ∂P sigma, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P sigma) = 0)) :
    let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
    let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
      wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
    let Q : ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := fun sigma =>
      ProbabilityTheory.cond (P sigma)
        ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
    let beta : ℝ := q * (1 - p) *
      (1 - ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c)
    (∀ sigma : ℝ, 1 ≤ sigma →
      Integrable (fun w => (B (w (tau w).toNNReal) - beta) ^ 2) (Q sigma) ∧
      Integrable (fun w =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))) (Q sigma)) ∧
      Filter.Tendsto
        (fun sigma : ℝ => ∫ w,
          (B (w (tau w).toNNReal) - beta) ^ 2 ∂Q sigma)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (fun sigma : ℝ => ∫ w,
          2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal)) ∂Q sigma)
        Filter.atTop (nhds (2 * beta * (1 - beta))) := by
  classical
  intro B tau Q beta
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
  have hProfileLimit (p q c : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1)
      (_hq : q ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
      let y : ℝ → ℝ := fun u => p * Real.exp u / (1 - p + p * Real.exp u)
      let Qf : ℝ → ℝ := fun u => c * q * ∫ v in (0 : ℝ)..u,
        (1 - y v) * Real.exp (-c * v)
      let b : ℝ → ℝ := fun u => Qf u + (1 - y u) * q * Real.exp (-c * u)
      Tendsto y atTop (𝓝 1) ∧
        Tendsto b atTop (𝓝 (q * (1 - p) *
          (1 - ∫ t in (0 : ℝ)..1,
            Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c))) := by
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
      simp only [hbone, hp1, sub_self, mul_zero, zero_mul]
      exact tendsto_const_nhds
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
    have hlim' : Tendsto (fun u => q * (1 - p) * (1 - J (z u))) atTop
        (𝓝 (q * (1 - p) * (1 - J 1))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hJc.continuousAt.tendsto.comp hzlim))
    rw [hJend] at hlim'
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (hbexpr u hu).symm
  have hQuadratic {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Fin 2 × Fin 2 → ℝ) (hX : Measurable X)
      (hmem : ∀ᵐ ω ∂μ, X ω ∈ Rhone.Diffusion.gameteSimplex 2 2)
      (z : Fin 2 × Fin 2 → ℝ) (hz : z ∈ Rhone.Diffusion.gameteSimplex 2 2) :
      Integrable (fun ω => ∑ g : Fin 2 × Fin 2, (X ω g - z g) ^ 2) μ ∧
        Integrable (fun ω => ∑ j : Fin 2, X ω (0, j)) μ ∧
        Integrable (fun ω => ∑ i : Fin 2, X ω (i, 1)) μ ∧
        ((∫ ω, (∑ j : Fin 2, X ω (0, j)) ∂μ) - ∑ j : Fin 2, z (0, j)) ^ 2 ≤
          2 * (∫ ω, (∑ g : Fin 2 × Fin 2, (X ω g - z g) ^ 2) ∂μ) ∧
        ((∫ ω, (∑ i : Fin 2, X ω (i, 1)) ∂μ) - ∑ i : Fin 2, z (i, 1)) ^ 2 ≤
          2 * (∫ ω, (∑ g : Fin 2 × Fin 2, (X ω g - z g) ^ 2) ∂μ) := by
    classical
    let G := Fin 2 × Fin 2
    let Y : (G → ℝ) → ℝ := fun x => ∑ j : Fin 2, x (0, j)
    let B : (G → ℝ) → ℝ := fun x => ∑ i : Fin 2, x (i, 1)
    let A : (G → ℝ) → ℝ := fun x => ∑ g : G, (x g - z g) ^ 2
    have hYc : Continuous Y := by dsimp only [Y]; fun_prop
    have hBc : Continuous B := by dsimp only [B]; fun_prop
    have hAc : Continuous A := by dsimp only [A]; fun_prop
    have hYunit : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, Y x ∈ Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨Finset.sum_nonneg fun j _ => hx.1 _, ?_⟩
      calc
        Y x ≤ ∑ i : Fin 2, ∑ j : Fin 2, x (i, j) := by
          change (∑ j : Fin 2, x (0, j)) ≤ ∑ i : Fin 2, ∑ j : Fin 2, x (i, j)
          exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hx.1 (i, j))
            (Finset.mem_univ (0 : Fin 2))
        _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
    have hBunit : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, B x ∈ Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨Finset.sum_nonneg fun i _ => hx.1 _, ?_⟩
      calc
        B x ≤ ∑ k : Fin 2, ∑ i : Fin 2, x (i, k) := by
          change (∑ i : Fin 2, x (i, 1)) ≤ ∑ k : Fin 2, ∑ i : Fin 2, x (i, k)
          exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => hx.1 (i, k))
            (Finset.mem_univ (1 : Fin 2))
        _ = 1 := by
          rw [Finset.sum_comm]
          simpa only [Fintype.sum_prod_type] using hx.2
    have hcoord (x : G → ℝ) (hx : x ∈ Rhone.Diffusion.gameteSimplex 2 2) (g : G) :
        x g ∈ Icc (0 : ℝ) 1 :=
      ⟨hx.1 g, (Finset.single_le_sum (fun a _ => hx.1 a) (Finset.mem_univ g)).trans_eq hx.2⟩
    have hAbs (x : G → ℝ) (hx : x ∈ Rhone.Diffusion.gameteSimplex 2 2) (g : G) :
        |x g - z g| ≤ 1 := by
      have hxg := hcoord x hx g
      have hzg := hcoord z hz g
      apply abs_le.mpr
      constructor <;> linarith only [hxg.1, hxg.2, hzg.1, hzg.2]
    have hA0 (x : G → ℝ) : 0 ≤ A x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hAb : ∀ᵐ ω ∂μ, ‖A (X ω)‖ ≤ 4 := by
      filter_upwards [hmem] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hA0 _)]
      calc
        A (X ω) ≤ ∑ _ : G, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro g _
          simpa only [sq_abs, one_pow] using
            pow_le_pow_left₀ (abs_nonneg (X ω g - z g)) (hAbs _ hω g) 2
        _ = 4 := by simp [G]
    have hAI : Integrable (fun ω => A (X ω)) μ :=
      Integrable.of_bound (hAc.measurable.comp hX).aestronglyMeasurable 4 hAb
    have hUnitI (L : (G → ℝ) → ℝ) (hL : Continuous L)
        (hLu : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, L x ∈ Icc (0 : ℝ) 1) :
        Integrable (fun ω => L (X ω)) μ := by
      refine Integrable.of_bound (hL.measurable.comp hX).aestronglyMeasurable 1 ?_
      filter_upwards [hmem] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hLu _ hω).1]
      exact (hLu _ hω).2
    have hLI (L : (G → ℝ) → ℝ) (hL : Continuous L)
        (hLu : ∀ x ∈ Rhone.Diffusion.gameteSimplex 2 2, L x ∈ Icc (0 : ℝ) 1) :
        MemLp (fun ω => L (X ω) - L z) 2 μ := by
      refine MemLp.of_bound ((hL.measurable.comp hX).sub_const (L z)).aestronglyMeasurable 1 ?_
      filter_upwards [hmem] with ω hω
      have hωL := hLu _ hω
      have hzL := hLu _ hz
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> linarith only [hωL.1, hωL.2, hzL.1, hzL.2]
    have hJensen (f : Ω → ℝ) (hf : MemLp f 2 μ) :
        (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
      have hv := ProbabilityTheory.variance_nonneg f μ
      rw [ProbabilityTheory.variance_eq_sub hf] at hv
      simpa only [Pi.pow_apply] using sub_nonneg.mp hv
    have hRow (x : G → ℝ) : (Y x - Y z) ^ 2 ≤ 2 * A x := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin 2 => x (0, j) - z (0, j)) (fun _ => (1 : ℝ))
      have hcs' : (∑ j : Fin 2, (x (0, j) - z (0, j))) ^ 2 ≤
          2 * ∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2 := by
        simpa [mul_comm] using hcs
      have hs : (∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2) ≤ A x := by
        have he : (∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2) ≤
            ∑ i : Fin 2, ∑ j : Fin 2, (x (i, j) - z (i, j)) ^ 2 := Finset.single_le_sum
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
            Finset.sum_nonneg fun j _ => sq_nonneg (x (i, j) - z (i, j)))
          (Finset.mem_univ (0 : Fin 2))
        change (∑ j : Fin 2, (x (0, j) - z (0, j)) ^ 2) ≤
          ∑ g : Fin 2 × Fin 2, (x g - z g) ^ 2
        rw [Fintype.sum_prod_type]
        exact he
      have hsub : Y x - Y z = ∑ j : Fin 2, (x (0, j) - z (0, j)) := by
        simp only [Y, Finset.sum_sub_distrib]
      rw [hsub]
      exact hcs'.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    have hCol (x : G → ℝ) : (B x - B z) ^ 2 ≤ 2 * A x := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin 2 => x (i, 1) - z (i, 1)) (fun _ => (1 : ℝ))
      have hcs' : (∑ i : Fin 2, (x (i, 1) - z (i, 1))) ^ 2 ≤
          2 * ∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2 := by
        simpa [mul_comm] using hcs
      have hs : (∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2) ≤ A x := by
        have he : (∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2) ≤
            ∑ j : Fin 2, ∑ i : Fin 2, (x (i, j) - z (i, j)) ^ 2 := Finset.single_le_sum
          (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
            Finset.sum_nonneg fun i _ => sq_nonneg (x (i, j) - z (i, j)))
          (Finset.mem_univ (1 : Fin 2))
        rw [Finset.sum_comm] at he
        change (∑ i : Fin 2, (x (i, 1) - z (i, 1)) ^ 2) ≤
          ∑ g : Fin 2 × Fin 2, (x g - z g) ^ 2
        rw [Fintype.sum_prod_type]
        exact he
      have hsub : B x - B z = ∑ i : Fin 2, (x (i, 1) - z (i, 1)) := by
        simp only [B, Finset.sum_sub_distrib]
      rw [hsub]
      exact hcs'.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    have hYi := hUnitI Y hYc hYunit
    have hBi := hUnitI B hBc hBunit
    have hYLp := hLI Y hYc hYunit
    have hBLp := hLI B hBc hBunit
    have hMeanBound (L : (G → ℝ) → ℝ) (hI : Integrable (fun ω => L (X ω)) μ)
        (hLp : MemLp (fun ω => L (X ω) - L z) 2 μ)
        (hPoint : ∀ x, (L x - L z) ^ 2 ≤ 2 * A x) :
        ((∫ ω, L (X ω) ∂μ) - L z) ^ 2 ≤ 2 * ∫ ω, A (X ω) ∂μ := by
      have he : (∫ ω, (L (X ω) - L z) ∂μ) = (∫ ω, L (X ω) ∂μ) - L z := by
        rw [integral_sub (f := fun ω : Ω => L (X ω)) (g := fun _ : Ω => L z)
          hI (integrable_const (L z))]
        simp
      have hj := hJensen (fun ω => L (X ω) - L z) hLp
      rw [he] at hj
      have hineq := integral_mono_ae hLp.integrable_sq (hAI.const_mul 2)
        (Eventually.of_forall fun ω => hPoint (X ω))
      rw [integral_const_mul] at hineq
      exact hj.trans hineq
    exact ⟨hAI, hYi, hBi, hMeanBound Y hYi hYLp hRow, hMeanBound B hBi hBLp hCol⟩
  have hSuccess (p q c : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
      (_hq : q ∈ Set.Icc (0 : ℝ) 1) (_hc : 0 ≤ c)
      (P : ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ))
      (hP : ∀ sigma : ℝ, 1 ≤ sigma →
        IsProbabilityMeasure (P sigma) ∧
        (∀ᵐ w ∂P sigma, w 0 = fun g : Fin 2 × Fin 2 =>
          ![![p, 0], ![(1 - p) * (1 - q), (1 - p) * q]] g.1 g.2) ∧
        (∀ᵐ w ∂P sigma, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
        (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
          ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
            (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 (c * sigma)
                  (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                  (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P sigma) = 0)) :
      let F := (twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero
      (∀ sigma : ℝ, 1 ≤ sigma → 0 < P sigma F) ∧
        Tendsto (fun sigma : ℝ => (P sigma).real F) atTop (𝓝 1) := by
    intro F
    let E := C(ℝ≥0, Fin 2 × Fin 2 → ℝ)
    let V : E → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath (0 : Fin 2)
    have hVm : Measurable V := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      change Measurable (fun w : E => MvPolynomial.eval
        (w ((1 / 2 : ℝ≥0) * u)) (margA (KB := 2) (0 : Fin 2)))
      exact (MvPolynomial.continuous_eval _).measurable.comp
        (ContinuousMap.measurable_eval ((1 / 2 : ℝ≥0) * u))
    have hnu : ∑ j : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
    have hscalar (sigma : ℝ) (hs : 1 ≤ sigma) :
        IsWrightFisherSelectionMutationDiffusionLaw (sigma / 2) 0 0 p ((P sigma).map V) := by
      have hh := twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
        (rho := c * sigma) (sigma := sigma)
        (piA := fun _ : Fin 2 => (1 / 2 : ℝ))
        (piB := fun _ : Fin 2 => (1 / 2 : ℝ)) (i0 := (0 : Fin 2))
        hnu (hP sigma hs)
      simpa [twoLocusFavoredHalfLaw, margA, Fin.sum_univ_two, V] using hh
    have hmass (sigma : ℝ) (hs : 1 ≤ sigma) :
        P sigma F = ENNReal.ofReal (kimuraFixationFn (sigma / 2) p) := by
      have hh := (hscalar sigma hs).first_one_before_zero_probability
      change ((P sigma).map V) wfFirstOneBeforeZero = _ at hh
      rw [Measure.map_apply hVm measurableSet_wfFirstOneBeforeZero] at hh
      exact hh
    have hkpos (sigma : ℝ) : 0 < kimuraFixationFn (sigma / 2) p := by
      obtain ⟨_, m, _, hm, _, hgeo⟩ := kimuraFixationFn_geometry (sigma / 2)
      exact (mul_pos hm hp.1).trans_le (hgeo p ⟨hp.1.le, hp.2⟩).2.2.1
    have hreal (sigma : ℝ) (hs : 1 ≤ sigma) :
        (P sigma).real F = kimuraFixationFn (sigma / 2) p := by
      rw [Measure.real, hmass sigma hs, ENNReal.toReal_ofReal (hkpos sigma).le]
    refine ⟨?_, ?_⟩
    · intro sigma hs
      rw [hmass sigma hs]
      exact ENNReal.ofReal_pos.mpr (hkpos sigma)
    have hratio (sigma : ℝ) (hs : 1 ≤ sigma) :
        (P sigma).real F = (1 - Real.exp (-(sigma * p))) / (1 - Real.exp (-sigma)) := by
      rw [hreal sigma hs, kimuraFixationFn_of_ne
        (div_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hs)) (by norm_num))]
      dsimp only [kimuraFixation]
      congr 1 <;> ring_nf
    have heP : Tendsto (fun sigma : ℝ => Real.exp (-(sigma * p))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp.1)
    have hlim : Tendsto
        ((fun sigma : ℝ => 1 - Real.exp (-(sigma * p))) /
          (fun sigma : ℝ => 1 - Real.exp (-sigma))) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
      (tendsto_const_nhds.sub heP).div
        (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero) (by norm_num)
    have hlim' : Tendsto (fun sigma : ℝ =>
        (1 - Real.exp (-(sigma * p))) / (1 - Real.exp (-sigma))) atTop (𝓝 1) := by
      simpa only [Pi.div_def, sub_zero, div_self (show (1 : ℝ) ≠ 0 by norm_num)] using hlim
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
    exact (hratio sigma hs).symm
  have hEpsilon (terminal : ℝ → ℝ) (marker favored : ℝ → ℝ → ℝ)
      (b y : ℝ → ℝ) (L : ℝ)
      (hMarker : ∀ T : ℝ, 0 ≤ T →
        Filter.Tendsto (fun sigma => marker sigma T) Filter.atTop (nhds (b T)))
      (hFavored : ∀ T : ℝ, 0 ≤ T →
        Filter.Tendsto (fun sigma => favored sigma T) Filter.atTop (nhds (y T)))
      (hb : Filter.Tendsto b Filter.atTop (nhds L))
      (hy : Filter.Tendsto y Filter.atTop (nhds (1 : ℝ)))
      (hTail : ∀ T : ℝ, 0 ≤ T → ∀ᶠ sigma in Filter.atTop,
        |terminal sigma - marker sigma T| ≤ 1 - favored sigma T) :
      Filter.Tendsto terminal Filter.atTop (nhds L)
      := by
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    have he : 0 < epsilon / 4 := by linarith
    obtain ⟨T, hT0, hbT, hyT⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        ((Metric.tendsto_nhds.mp hb (epsilon / 4) he).and
          (Metric.tendsto_nhds.mp hy (epsilon / 4) he))).exists
    filter_upwards [hTail T hT0,
      Metric.tendsto_nhds.mp (hMarker T hT0) (epsilon / 4) he,
      Metric.tendsto_nhds.mp (hFavored T hT0) (epsilon / 4) he] with sigma ht hm hf
    simp only [Real.dist_eq] at hbT hyT hm hf ⊢
    have htri : |terminal sigma - L| ≤ |terminal sigma - marker sigma T| +
        |marker sigma T - b T| + |b T - L| := by
      calc
        |terminal sigma - L| =
            |(terminal sigma - marker sigma T) + (marker sigma T - b T) + (b T - L)| := by
          congr 1
          ring
        _ ≤ |(terminal sigma - marker sigma T) + (marker sigma T - b T)| + |b T - L| :=
          abs_add_le _ _
        _ ≤ |terminal sigma - marker sigma T| + |marker sigma T - b T| + |b T - L| :=
          add_le_add (abs_add_le _ _) le_rfl
    linarith [(abs_lt.mp hyT).1, (abs_lt.mp hf).1]
  have hSquareLimit (f : ℝ → ℝ) (a K : ℝ)
      (hBound : ∀ᶠ sigma : ℝ in atTop, (f sigma - a) ^ 2 ≤ K / sigma) :
      Tendsto f atTop (𝓝 a) := by
    have hZero : Tendsto (fun sigma : ℝ => (f sigma - a) ^ 2) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) hBound
      change Tendsto (fun sigma : ℝ => K / sigma) atTop (𝓝 0)
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
          Tendsto (fun sigma : ℝ => K * sigma⁻¹) atTop (𝓝 (K * 0)))
    have hAbs : Tendsto (fun sigma : ℝ => |f sigma - a|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hZero
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using hAbs)
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let x : G → ℝ := fun g =>
    ![![p, 0], ![(1 - p) * (1 - q), (1 - p) * q]] g.1 g.2
  obtain ⟨phi, hFormula, hStart, hSimplex, hDeriv⟩ := hTrajectory p q c hp hq hc
  have hx : x ∈ gameteSimplex 2 2 := by
    simpa only [hStart] using hSimplex 0
  have hxp : MvPolynomial.eval x (margA (KB := 2) (0 : Fin 2)) = p := by
    simp [x, margA, Fin.sum_univ_two]
  have hTail (sigma : ℝ) (hs : 1 ≤ sigma) :=
    twoLocus_successful_terminal_marker_mean_tail_le sigma hs
      (mul_nonneg hc (zero_lt_one.trans_le hs).le)
      (x0 := ⟨x, hx⟩) (j := (1 : Fin 2)) (hP sigma hs) (by rw [hxp]; exact hp.1)
  have hFluid (sigma : ℝ) (hs : 1 ≤ sigma) (T : ℝ≥0) :=
    twoLocus_fastTime_quadratic_mean_le hs hc hx (hP sigma hs)
      phi hStart hSimplex hDeriv T
  let Y : (G → ℝ) → ℝ := fun z => ∑ j : Fin 2, z (0, j)
  let y : ℝ → ℝ := fun u => p * Real.exp u / (1 - p + p * Real.exp u)
  let Qf : ℝ → ℝ := fun u => c * q * ∫ v in (0 : ℝ)..u,
    (1 - y v) * Real.exp (-c * v)
  let b : ℝ → ℝ := fun u => Qf u + (1 - y u) * q * Real.exp (-c * u)
  have hRow (T : ℝ≥0) : Y (phi T) = y T := by
    rw [hFormula T]
    simp only [Y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change y T * (1 - Qf T) + y T * Qf T = y T
    ring
  have hCol (T : ℝ≥0) : B (phi T) = b T := by
    rw [hFormula T]
    simp only [B, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change y T * Qf T + (1 - y T) * (Qf T + q * Real.exp (-c * T)) = b T
    dsimp only [b]
    ring
  have hMeans (T : ℝ≥0) :
      Tendsto (fun sigma : ℝ => ∫ w, Y (w (((T : ℝ) / sigma).toNNReal)) ∂P sigma)
        atTop (𝓝 (y T)) ∧
      Tendsto (fun sigma : ℝ => ∫ w, B (w (((T : ℝ) / sigma).toNNReal)) ∂P sigma)
        atTop (𝓝 (b T)) := by
    have hBound (sigma : ℝ) (hs : 1 ≤ sigma) := by
      let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
      exact hQuadratic (P sigma) (fun w : E => w (((T : ℝ) / sigma).toNNReal))
        (ContinuousMap.measurable_eval _) ((hP sigma hs).2.2.1.mono fun w hw => hw _)
        (phi T) (hSimplex T)
    constructor
    · apply hSquareLimit _ _ (4 * (T : ℝ) * Real.exp (2 * (9 * c + 5) * T))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
      have h := (hBound sigma hs).2.2.2.1
      change (∫ w, Y (w (((T : ℝ) / sigma).toNNReal)) ∂P sigma - Y (phi T)) ^ 2 ≤ _ at h
      rw [hRow] at h
      have hf := hFluid sigma hs T
      calc
        _ ≤ 2 * ∫ w, ∑ g : G,
            (w (((T : ℝ) / sigma).toNNReal) g - phi T g) ^ 2 ∂P sigma := h
        _ ≤ 2 * (2 * T * Real.exp (2 * (9 * c + 5) * T) / sigma) :=
          mul_le_mul_of_nonneg_left hf (by norm_num)
        _ = _ := by ring
    · apply hSquareLimit _ _ (4 * (T : ℝ) * Real.exp (2 * (9 * c + 5) * T))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
      have h := (hBound sigma hs).2.2.2.2
      change (∫ w, B (w (((T : ℝ) / sigma).toNNReal)) ∂P sigma - B (phi T)) ^ 2 ≤ _ at h
      rw [hCol] at h
      have hf := hFluid sigma hs T
      calc
        _ ≤ 2 * ∫ w, ∑ g : G,
            (w (((T : ℝ) / sigma).toNNReal) g - phi T g) ^ 2 ∂P sigma := h
        _ ≤ 2 * (2 * T * Real.exp (2 * (9 * c + 5) * T) / sigma) :=
          mul_le_mul_of_nonneg_left hf (by norm_num)
        _ = _ := by ring
  let F : Set E := (twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹'
    wfFirstOneBeforeZero
  have hVm : Measurable (twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (MvPolynomial.continuous_eval (margA (KB := 2) (0 : Fin 2))).measurable.comp
      (ContinuousMap.measurable_eval ((1 / 2 : ℝ≥0) * u))
  have hFm : MeasurableSet F := hVm measurableSet_wfFirstOneBeforeZero
  obtain ⟨hPositive, hMass⟩ := hSuccess p q c hp hq hc P hP
  have hUnit {z : G → ℝ} (hz : z ∈ gameteSimplex 2 2) :
      Y z ∈ Icc (0 : ℝ) 1 ∧ B z ∈ Icc (0 : ℝ) 1 := by
    have hsum := hz.2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum
    simp only [Y, B, Fin.sum_univ_two]
    have h00 := hz.1 (0, 0)
    have h01 := hz.1 (0, 1)
    have h10 := hz.1 (1, 0)
    have h11 := hz.1 (1, 1)
    constructor <;> constructor <;> linarith
  have hCondLimit (g : ℝ → E → ℝ) (a : ℝ)
      (hgm : ∀ sigma, Measurable (g sigma))
      (hgr : ∀ sigma, 1 ≤ sigma → ∀ᵐ w ∂P sigma, g sigma w ∈ Icc (0 : ℝ) 1)
      (hlim : Tendsto (fun sigma => ∫ w, g sigma w ∂P sigma) atTop (𝓝 a)) :
      Tendsto (fun sigma => ∫ w, g sigma w ∂Q sigma) atTop (𝓝 a) := by
    have hAbs : Tendsto (fun sigma : ℝ =>
        |(∫ w, g sigma w ∂Q sigma) - ∫ w, g sigma w ∂P sigma|) atTop (𝓝 0) := by
      have hm : Tendsto (fun sigma : ℝ => 1 - (P sigma).real F) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from
            tendsto_const_nhds).sub hMass
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hm
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
      let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
      exact (hConditioning (P sigma) F hFm (ne_of_gt (hPositive sigma hs))
        (g sigma) (hgm sigma) (hgr sigma hs)).2.2
    have hd : Tendsto (fun sigma : ℝ =>
        (∫ w, g sigma w ∂Q sigma) - ∫ w, g sigma w ∂P sigma) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).mpr hAbs
    have hh := hd.add hlim
    simpa only [sub_add_cancel, zero_add] using hh
  have hCondMeans (T : ℝ≥0) :
      Tendsto (fun sigma : ℝ => ∫ w, Y (w (((T : ℝ) / sigma).toNNReal)) ∂Q sigma)
        atTop (𝓝 (y T)) ∧
      Tendsto (fun sigma : ℝ => ∫ w, B (w (((T : ℝ) / sigma).toNNReal)) ∂Q sigma)
        atTop (𝓝 (b T)) := by
    have hYm : Measurable Y := by dsimp only [Y]; fun_prop
    have hBm : Measurable B := by dsimp only [B]; fun_prop
    constructor
    · exact hCondLimit _ _ (fun _ => hYm.comp (ContinuousMap.measurable_eval _))
        (fun sigma hs => ((hP sigma hs).2.2.1.mono fun w hw => (hUnit (hw _)).1))
        (hMeans T).1
    · exact hCondLimit _ _ (fun _ => hBm.comp (ContinuousMap.measurable_eval _))
        (fun sigma hs => ((hP sigma hs).2.2.1.mono fun w hw => (hUnit (hw _)).2))
        (hMeans T).2
  have hColumnSquare (z v : G → ℝ) :
      (B z - B v) ^ 2 ≤ 2 * ∑ g : G, (z g - v g) ^ 2 := by
    change (B z - B v) ^ 2 ≤ 2 * ∑ g : Fin 2 × Fin 2, (z g - v g) ^ 2
    simp only [B, Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith only [sq_nonneg (z (0, 0) - v (0, 0)),
      sq_nonneg (z (1, 0) - v (1, 0)),
      sq_nonneg ((z (0, 1) - v (0, 1)) - (z (1, 1) - v (1, 1)))]
  have hSquareIntegrable (sigma : ℝ) (hs : 1 ≤ sigma) (T : ℝ≥0) :
      Integrable (fun w : E => (B (w (((T : ℝ) / sigma).toNNReal))) ^ 2) (P sigma) ∧
      Integrable (fun w : E =>
        (B (w (((T : ℝ) / sigma).toNNReal)) - B (phi T)) ^ 2) (P sigma) := by
    let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
    have hBm : Measurable B := by dsimp only [B]; fun_prop
    have hObs : Measurable (fun w : E => B (w (((T : ℝ) / sigma).toNNReal))) :=
      hBm.comp (ContinuousMap.measurable_eval _)
    have hRange := (hP sigma hs).2.2.1.mono fun w hw => (hUnit (hw
      (((T : ℝ) / sigma).toNNReal))).2
    have hb := (hUnit (hSimplex T)).2
    constructor
    · refine Integrable.of_bound (hObs.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hRange] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hw.1, hw.2, mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
    · refine Integrable.of_bound ((hObs.sub_const _).pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hRange] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply (sq_le_one_iff_abs_le_one _).mpr
      exact abs_le.mpr ⟨by linarith [hw.1, hb.2], by linarith [hw.2, hb.1]⟩
  have hSecondMeans (T : ℝ≥0) :
      Tendsto (fun sigma : ℝ =>
        ∫ w, (B (w (((T : ℝ) / sigma).toNNReal))) ^ 2 ∂P sigma)
        atTop (𝓝 ((b T) ^ 2)) := by
    let V : ℝ → ℝ := fun sigma => ∫ w,
      (B (w (((T : ℝ) / sigma).toNNReal)) - B (phi T)) ^ 2 ∂P sigma
    have hV : Tendsto V atTop (𝓝 0) := by
      have hUpper : ∀ᶠ sigma : ℝ in atTop,
          V sigma ≤ 4 * T * Real.exp (2 * (9 * c + 5) * T) / sigma := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
        let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
        have hi := hQuadratic (P sigma) (fun w : E => w (((T : ℝ) / sigma).toNNReal))
          (ContinuousMap.measurable_eval _) ((hP sigma hs).2.2.1.mono fun w hw => hw _)
          (phi T) (hSimplex T)
        calc
          V sigma ≤ ∫ w, 2 * ∑ g : G,
              (w (((T : ℝ) / sigma).toNNReal) g - phi T g) ^ 2 ∂P sigma :=
            integral_mono_ae (hSquareIntegrable sigma hs T).2 (hi.1.const_mul 2)
              (Eventually.of_forall fun w => hColumnSquare _ _)
          _ = 2 * ∫ w, ∑ g : G,
              (w (((T : ℝ) / sigma).toNNReal) g - phi T g) ^ 2 ∂P sigma :=
            integral_const_mul _ _
          _ ≤ 2 * (2 * T * Real.exp (2 * (9 * c + 5) * T) / sigma) :=
            mul_le_mul_of_nonneg_left (hFluid sigma hs T) (by norm_num)
          _ = _ := by ring
      refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        hUpper ?_
      change Tendsto (fun sigma : ℝ =>
        (4 * T * Real.exp (2 * (9 * c + 5) * T)) / sigma) atTop (𝓝 0)
      simpa only [div_eq_mul_inv, mul_zero] using
        (show Tendsto (fun sigma : ℝ =>
          (4 * T * Real.exp (2 * (9 * c + 5) * T)) * sigma⁻¹) atTop
          (𝓝 ((4 * T * Real.exp (2 * (9 * c + 5) * T)) * 0)) from
          tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    have hlim := (hV.add ((hMeans T).2.const_mul (2 * b T))).sub_const ((b T) ^ 2)
    have hlim' : Tendsto (fun sigma => V sigma +
        2 * b T * (∫ w, B (w (((T : ℝ) / sigma).toNNReal)) ∂P sigma) - (b T) ^ 2)
        atTop (𝓝 ((b T) ^ 2)) := by
      have hAlgebra : 0 + 2 * b T * b T - (b T) ^ 2 = (b T) ^ 2 := by ring
      rw [hAlgebra] at hlim
      exact hlim
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
    let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
    have hInt := hQuadratic (P sigma) (fun w : E => w (((T : ℝ) / sigma).toNNReal))
      (ContinuousMap.measurable_eval _) ((hP sigma hs).2.2.1.mono fun w hw => hw _)
      (phi T) (hSimplex T)
    have he : V sigma = (∫ w, (B (w (((T : ℝ) / sigma).toNNReal))) ^ 2 ∂P sigma) -
        2 * b T * (∫ w, B (w (((T : ℝ) / sigma).toNNReal)) ∂P sigma) + (b T) ^ 2 := by
      change (∫ w, (B (w (((T : ℝ) / sigma).toNNReal)) - B (phi T)) ^ 2 ∂P sigma) = _
      rw [hCol]
      have hpwise (w : E) :
          (B (w (((T : ℝ) / sigma).toNNReal)) - b T) ^ 2 =
          (B (w (((T : ℝ) / sigma).toNNReal))) ^ 2 -
            2 * b T * B (w (((T : ℝ) / sigma).toNNReal)) + (b T) ^ 2 := by ring
      simp_rw [hpwise]
      have hBI : Integrable (fun w : E => B (w (((T : ℝ) / sigma).toNNReal)))
          (P sigma) := hInt.2.2.1
      have hSubtract : Integrable (fun w : E =>
          (B (w (((T : ℝ) / sigma).toNNReal))) ^ 2 -
            2 * b T * B (w (((T : ℝ) / sigma).toNNReal))) (P sigma) :=
        (hSquareIntegrable sigma hs T).1.sub (hBI.const_mul (2 * b T))
      rw [integral_add hSubtract (integrable_const ((b T) ^ 2)),
        integral_sub (hSquareIntegrable sigma hs T).1 (hBI.const_mul (2 * b T)),
        integral_const_mul]
      simp
      rfl
    linarith only [he]
  have hCondSecondMeans (T : ℝ≥0) :
      Tendsto (fun sigma : ℝ =>
        ∫ w, (B (w (((T : ℝ) / sigma).toNNReal))) ^ 2 ∂Q sigma)
        atTop (𝓝 ((b T) ^ 2)) := by
    have hBm : Measurable B := by dsimp only [B]; fun_prop
    apply hCondLimit _ _ (fun _ => (hBm.comp (ContinuousMap.measurable_eval _)).pow_const 2)
      ?_ (hSecondMeans T)
    intro sigma hs
    filter_upwards [(hP sigma hs).2.2.1] with w hw
    have hu := (hUnit (hw (((T : ℝ) / sigma).toNNReal))).2
    refine ⟨sq_nonneg _, ?_⟩
    apply (sq_le_one_iff_abs_le_one _).mpr
    change |B (w (((T : ℝ) / sigma).toNNReal))| ≤ 1
    rw [abs_of_nonneg hu.1]
    exact hu.2
  let V : E → C(ℝ≥0, ℝ) := twoLocusFavoredHalfPath (0 : Fin 2)
  let Ps : ℝ → Measure C(ℝ≥0, ℝ) := fun a => (P (2 * a)).map V
  have hnu : ∑ j : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
  have hScalar (a : ℝ) (ha : 1 ≤ a) :
      IsWrightFisherSelectionMutationDiffusionLaw a 0 0 p (Ps a) := by
    have hh := twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
      (rho := c * (2 * a)) (sigma := 2 * a)
      (piA := fun _ : Fin 2 => (1 / 2 : ℝ))
      (piB := fun _ : Fin 2 => (1 / 2 : ℝ)) (i0 := (0 : Fin 2))
      hnu (hP (2 * a) (by linarith))
    simpa [Ps, V, twoLocusFavoredHalfLaw, margA, Fin.sum_univ_two] using hh
  have hScalarMean :=
    wrightFisher_firstBoundaryTime_mean_tendsto_zero_of_strong_selection p hp Ps hScalar
  have hHalfMean : Tendsto (fun sigma : ℝ =>
      ∫ v, (wfFirstBoundaryTime v).toReal ∂(P sigma).map V) atTop (𝓝 (0 : ℝ)) := by
    have hh := hScalarMean.2.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    convert hh using 1
    funext sigma
    change (∫ v, (wfFirstBoundaryTime v).toReal ∂(P sigma).map V) =
      ∫ v, (wfFirstBoundaryTime v).toReal ∂(P (2 * (sigma / 2))).map V
    rw [show (2 : ℝ) * (sigma / 2) = sigma by ring]
  have hRawMeanEq (sigma : ℝ) :
      (∫ w, (tau w).toReal ∂P sigma) =
        (∫ v, (wfFirstBoundaryTime v).toReal ∂(P sigma).map V) / 2 := by
    rw [integral_map hVm.aemeasurable
      measurable_wfFirstBoundaryTime.ennreal_toReal.aestronglyMeasurable]
    dsimp only [tau, V]
    simp_rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    exact integral_div 2 _
  have hRawMean : Tendsto (fun sigma : ℝ =>
      ∫ w, (tau w).toReal ∂P sigma) atTop (𝓝 (0 : ℝ)) := by
    have hh := hHalfMean.div_const 2
    simpa only [hRawMeanEq, zero_div] using hh
  have hKappa : Tendsto (fun sigma : ℝ => kimuraFixationFn (sigma / 2) p)
      atTop (𝓝 (1 : ℝ)) := by
    have heP : Tendsto (fun sigma : ℝ => Real.exp (-(sigma * p))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp.1)
    have hh := (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from
      tendsto_const_nhds).sub heP
    have hd := (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from
      tendsto_const_nhds).sub Real.tendsto_exp_neg_atTop_nhds_zero
    have hr := hh.div hd (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hr' : Tendsto (fun sigma : ℝ =>
        (1 - Real.exp (-(sigma * p))) / (1 - Real.exp (-sigma))) atTop (𝓝 1) := by
      simpa only [Pi.div_def, sub_zero, div_self (show (1 : ℝ) ≠ 0 by norm_num)] using hr
    apply hr'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
    rw [kimuraFixationFn_of_ne
      (div_ne_zero (ne_of_gt (zero_lt_one.trans_le hs)) (by norm_num))]
    dsimp only [kimuraFixation]
    congr 1 <;> ring_nf
  let R : ℝ → ℝ → ℝ := fun sigma T =>
    ((∫ w, (tau w).toReal ∂P sigma) + T / sigma) /
      (2 * kimuraFixationFn (sigma / 2) p)
  have hR (T : ℝ) : Tendsto (fun sigma => R sigma T) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun sigma : ℝ => T / sigma) atTop (𝓝 (0 : ℝ)) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (show Tendsto (fun sigma : ℝ => T * sigma⁻¹) atTop (𝓝 (T * 0)) from
          tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    have hh := (hRawMean.add ht).div (hKappa.const_mul 2) (by norm_num)
    simpa only [Pi.div_def, R, zero_add, zero_div] using hh
  have hSecondTail (sigma : ℝ) (hs : 1 ≤ sigma) :=
    twoLocus_successful_terminal_marker_second_moment_tail_le sigma hs
      (mul_nonneg hc (zero_lt_one.trans_le hs).le)
      (x0 := ⟨x, hx⟩) (j := (1 : Fin 2)) (hP sigma hs) (by rw [hxp]; exact hp.1)
  obtain ⟨hyLimit, hbLimit⟩ := hProfileLimit p q c hp hq hc
  have hTerminalSecond : Tendsto (fun sigma : ℝ =>
      ∫ w, (B (w (tau w).toNNReal)) ^ 2 ∂Q sigma) atTop (𝓝 (beta ^ 2)) := by
    apply hEpsilon _
      (fun sigma T => ∫ w, (B (w ((T / sigma).toNNReal))) ^ 2 ∂Q sigma)
      (fun sigma T =>
        2 * (∫ w, Y (w ((T / sigma).toNNReal)) ∂Q sigma) - 1 - R sigma T)
      (fun T => (b T) ^ 2) (fun T => 2 * y T - 1) (beta ^ 2)
    · intro T hT
      simpa only [Real.coe_toNNReal T hT] using hCondSecondMeans T.toNNReal
    · intro T hT
      have hf := ((hCondMeans T.toNNReal).1.const_mul 2).sub_const 1
      have hh := hf.sub (hR T)
      simpa only [Real.coe_toNNReal T hT, sub_zero] using hh
    · exact hbLimit.pow 2
    · have hh := (hyLimit.const_mul 2).sub_const 1
      convert hh using 1; norm_num
    · intro T hT
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
      have hh := ((hSecondTail sigma hs).2 ((T / sigma).toNNReal)).2.2
      have hn : 0 ≤ T / sigma := div_nonneg hT (zero_lt_one.trans_le hs).le
      have hpSum : (∑ j : Fin 2, x (0, j)) = p := by
        simpa only [margA, MvPolynomial.eval_sum, MvPolynomial.eval_X] using hxp
      have ht : |(∫ w, (B (w (tau w).toNNReal)) ^ 2 ∂Q sigma) -
          ∫ w, (B (w ((T / sigma).toNNReal))) ^ 2 ∂Q sigma| ≤
          2 * (1 - ∫ w, Y (w ((T / sigma).toNNReal)) ∂Q sigma) + R sigma T := by
        simpa only [Real.coe_toNNReal _ hn, Y, margA, MvPolynomial.eval_sum,
          MvPolynomial.eval_X, hpSum, R] using hh
      calc
        _ ≤ 2 * (1 - ∫ w, Y (w ((T / sigma).toNNReal)) ∂Q sigma) + R sigma T := ht
        _ = _ := by ring
  obtain ⟨hFirstInt, hFirstLimit⟩ :=
    twoLocus_successful_terminal_marker_mean_tendsto_profile p q c hp hq hc P hP
  change Tendsto (fun sigma : ℝ =>
    ∫ w, B (w (tau w).toNNReal) ∂Q sigma) atTop (𝓝 beta) at hFirstLimit
  have hInts (sigma : ℝ) (hs : 1 ≤ sigma) :
      Integrable (fun w => (B (w (tau w).toNNReal) - beta) ^ 2) (Q sigma) ∧
      Integrable (fun w =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))) (Q sigma) := by
    let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
    let : IsProbabilityMeasure (Q sigma) := cond_isProbabilityMeasure
      (ne_of_gt (hPositive sigma hs))
    have h1 := hFirstInt sigma hs
    have h2 := (hSecondTail sigma hs).1
    constructor
    · exact ((h2.sub (h1.const_mul (2 * beta))).add (integrable_const (beta ^ 2))).congr
        (Eventually.of_forall fun w => by
          simp only [Pi.add_apply, Pi.sub_apply]
          dsimp only [B, tau]
          ring)
    · exact ((h1.const_mul 2).sub (h2.const_mul 2)).congr
        (Eventually.of_forall fun w => by
          simp only [Pi.sub_apply]
          dsimp only [B, tau]
          ring)
  have hCenteredEq (sigma : ℝ) (hs : 1 ≤ sigma) :
      (∫ w, (B (w (tau w).toNNReal) - beta) ^ 2 ∂Q sigma) =
        (∫ w, (B (w (tau w).toNNReal)) ^ 2 ∂Q sigma) -
          2 * beta * (∫ w, B (w (tau w).toNNReal) ∂Q sigma) + beta ^ 2 := by
    let : IsProbabilityMeasure (P sigma) := (hP sigma hs).1
    let : IsProbabilityMeasure (Q sigma) := cond_isProbabilityMeasure
      (ne_of_gt (hPositive sigma hs))
    have h1 := hFirstInt sigma hs
    have h2 := (hSecondTail sigma hs).1
    have he (w : E) : (B (w (tau w).toNNReal) - beta) ^ 2 =
        (B (w (tau w).toNNReal)) ^ 2 -
          2 * beta * B (w (tau w).toNNReal) + beta ^ 2 := by ring
    simp_rw [he]
    have hSubtract : Integrable (fun w : E =>
        (B (w (tau w).toNNReal)) ^ 2 - 2 * beta * B (w (tau w).toNNReal)) (Q sigma) :=
      h2.sub (h1.const_mul (2 * beta))
    have hConst : (∫ _ : E, beta ^ 2 ∂Q sigma) = beta ^ 2 := by
      simpa only [probReal_univ, one_smul] using
        (integral_const (μ := Q sigma) (beta ^ 2))
    rw [integral_add hSubtract (integrable_const (beta ^ 2)),
      integral_sub h2 (h1.const_mul (2 * beta)), integral_const_mul, hConst]
  have hDiversityEq (sigma : ℝ) (hs : 1 ≤ sigma) :
      (∫ w, 2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal)) ∂Q sigma) =
        2 * (∫ w, B (w (tau w).toNNReal) ∂Q sigma) -
          2 * (∫ w, (B (w (tau w).toNNReal)) ^ 2 ∂Q sigma) := by
    have h1 := hFirstInt sigma hs
    have h2 := (hSecondTail sigma hs).1
    have he (w : E) : 2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal)) =
        2 * B (w (tau w).toNNReal) - 2 * (B (w (tau w).toNNReal)) ^ 2 := by ring
    simp_rw [he]
    rw [integral_sub (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
      integral_const_mul]
  refine ⟨hInts, ?_, ?_⟩
  · have hh := (hTerminalSecond.sub (hFirstLimit.const_mul (2 * beta))).add_const (beta ^ 2)
    have hh' : Tendsto (fun sigma : ℝ =>
        (∫ w, (B (w (tau w).toNNReal)) ^ 2 ∂Q sigma) -
          2 * beta * (∫ w, B (w (tau w).toNNReal) ∂Q sigma) + beta ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
      have hAlgebra : beta ^ 2 - 2 * beta * beta + beta ^ 2 = (0 : ℝ) := by ring
      rw [hAlgebra] at hh
      exact hh
    apply hh'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
    exact (hCenteredEq sigma hs).symm
  · have hh := (hFirstLimit.const_mul 2).sub (hTerminalSecond.const_mul 2)
    have hh' : Tendsto (fun sigma : ℝ =>
        2 * (∫ w, B (w (tau w).toNNReal) ∂Q sigma) -
          2 * (∫ w, (B (w (tau w).toNNReal)) ^ 2 ∂Q sigma))
        atTop (𝓝 (2 * beta * (1 - beta))) := by
      have hAlgebra : 2 * beta - 2 * beta ^ 2 = 2 * beta * (1 - beta) := by ring
      rw [hAlgebra] at hh
      exact hh
    apply hh'.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
    exact (hDiversityEq sigma hs).symm
end Rhone.Diffusion
