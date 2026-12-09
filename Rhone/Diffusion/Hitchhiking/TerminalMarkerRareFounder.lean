/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.ScaledActualProfile

/-! # Actual oriented terminal-marker L2 concentration in a rare-founder scaling. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_L2_rare_founder :
    let sigma : ℝ → ℝ := fun p => (p ^ 64)⁻¹
    ∃ P : ℝ → Fin 2 → ProbabilityTheory.Kernel (ℝ × ℝ)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P p i)) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P p i (c, q)) ∧
      (∀ᵐ w ∂P p i (c, q), w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P p i (c, q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma p)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) (sigma p) f)) * h (fun j => w (r j)) ∂P p i (c, q)) = 0))) ∧
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ a : Fin 2, z (a, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : ℝ → Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
        fun p i c q => ProbabilityTheory.cond (P p i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let X : Fin 2 → C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ := fun i w =>
        if i = 0 then B (w (tau w).toNNReal) else 1 - B (w (tau w).toNNReal)
      let target : Fin 2 → ℝ → ℝ → ℝ := fun i u q =>
        if i = 0 then q * (1 - Real.exp (-u)) else q + (1 - q) * Real.exp (-u)
      ∀ u : ℝ, 0 ≤ u → ∀ q : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 → ∀ i : Fin 2,
        (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) → q ∈ Set.Icc p (1 - p) →
          IsProbabilityMeasure (Q p i (u / Real.log (1 / p)) q) ∧
            Integrable (fun w => (X i w - target i u q) ^ 2)
              (Q p i (u / Real.log (1 / p)) q)) ∧
        Filter.Tendsto
          (fun p : ℝ => ∫ w, (X i w - target i u q) ^ 2
            ∂Q p i (u / Real.log (1 / p)) q)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
  intro sigma
  classical
  have hSigma (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 1 ≤ sigma p := by
    have hp1 : p ≤ 1 := by linarith [hp.2]
    have hpow : p^64 ≤ 1 := pow_le_one₀ hp.1.le hp1
    dsimp only [sigma]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (pow_pos hp.1 64)).mpr (by simpa using hpow)
  let P := twoLocus_successful_scaled_actual_profile_L1_and_uniform_area.choose
  have hSP := twoLocus_successful_scaled_actual_profile_L1_and_uniform_area.choose_spec
  refine ⟨P,hSP.1,?_⟩
  intro B tau Q X target u hu q hq i
  · let Log : ℝ → ℝ := fun p => Real.log (1/p)
    let C : ℝ → ℝ := fun p => u/Log p
    let T : ℝ → ℝ≥0 := fun p => (2*Log p).toNNReal
    let I : ℝ → ℝ → ℝ := fun p c => ∫ t in (0 : ℝ)..1,
      Real.rpow (p*(1-t)/(p+(1-p)*t)) c
    let kappa : ℝ → ℝ := fun p => kimuraFixationFn (sigma p/2) p
    let Rtail : ℝ → ℝ := fun p =>
      1-p*Real.exp (T p)/(1-p+p*Real.exp (T p))
    let M : ℝ → ℝ := fun p =>
      (T p : ℝ)*Real.exp (2*(9*C p+5)*(T p : ℝ))/sigma p
    let lifetime : ℝ → ℝ := fun p => max (∫ z in (0 : ℝ)..1,
      (2*kimuraFixationFn (sigma p/2) (min p z)*
        (1-kimuraFixationFn (sigma p/2) (max p z))) /
        (z*(1-z)*deriv (kimuraFixationFn (sigma p/2)) z)) 0 / 2
    let e1 : ℝ → ℝ := fun p =>
      2*Rtail p+4*Real.sqrt (M p)+2*(1-kappa p)
    let e2 : ℝ → ℝ := fun p =>
      4*Rtail p+8*Real.sqrt (M p)+5*(1-kappa p)+8*M p+2*(Rtail p)^2+
        (lifetime p+(T p : ℝ)/sigma p)/(2*kappa p)
    have hLog (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 0 < Log p :=
      Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have hT (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : (T p : ℝ) = 2*Log p :=
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (hLog p hp).le)
    let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
    have hP : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpPositive : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
    have hpSmall : ∀ᶠ p : ℝ in l, p < 1/2 := hP.eventually (gt_mem_nhds (by norm_num))
    have hpDomain : ∀ᶠ p : ℝ in l, p ∈ Ioo (0 : ℝ) (1/2) := hpPositive.and hpSmall
    have hLogPow (n : ℕ) (hn : 0 < n) :
        Tendsto (fun p : ℝ => Log p*p^n) l (nhds (0 : ℝ)) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero
        (r := (n : ℝ)) (by exact_mod_cast hn)).neg
      simpa only [Log,one_div,Real.log_inv,Real.rpow_natCast,neg_mul,neg_zero] using h
    have hExpPow (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (n : ℕ) :
        Real.exp ((n : ℝ)*Log p) = (1/p)^n := by
      rw [Real.exp_nat_mul,Real.exp_log (div_pos zero_lt_one hp.1)]
    have hMFormula (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
        M p = 2*Real.exp (36*u)*(Log p*p^44) := by
      have hArg : 2*(9*C p+5)*(2*Log p) = 36*u+20*Log p := by
        dsimp only [C]
        field_simp [(hLog p hp).ne']
        ring
      dsimp only [M]
      simp only [hT p hp]
      have h20 := hExpPow p hp 20
      norm_num only at h20
      rw [hArg,Real.exp_add,h20]
      dsimp only [sigma]
      field_simp [hp.1.ne']
    have hM : Tendsto M l (nhds (0 : ℝ)) := by
      have h := (hLogPow 44 (by norm_num)).const_mul (2*Real.exp (36*u))
      simp only [mul_zero] at h
      apply h.congr'
      filter_upwards [hpDomain] with p hp
      exact (hMFormula p hp).symm
    have hRFormula (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
        Rtail p = p*(1-p)/(1+p*(1-p)) := by
      have hp0 : 0 < p := hp.1
      have hp1 : 0 < 1-p := by linarith [hp.2]
      have hDen1 : 0 < 1-p+p*(1/p)^2 := by positivity
      have hDen2 : 0 < 1+p*(1-p) := by positivity
      dsimp only [Rtail]
      have h2 := hExpPow p hp 2
      norm_num only at h2
      simp only [hT p hp]
      rw [h2]
      field_simp [hp0.ne',hDen1.ne',hDen2.ne']
      ring
    have hProduct : Tendsto (fun p : ℝ => p*(1-p)) l (nhds (0 : ℝ)) := by
      simpa using hP.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hP)
    have hR : Tendsto Rtail l (nhds (0 : ℝ)) := by
      have hDen : Tendsto (fun p : ℝ => 1+p*(1-p)) l (nhds (1 : ℝ)) := by
        simpa using hProduct.const_add 1
      have h := hProduct.div hDen (by norm_num : (1 : ℝ) ≠ 0)
      simp only [zero_div] at h
      apply h.congr'
      filter_upwards [hpDomain] with p hp
      exact (hRFormula p hp).symm
    have hInvPow (n : ℕ) (hn : 0 < n) :
        Tendsto (fun p : ℝ => (p^n)⁻¹) l atTop := by
      simpa only [Function.comp_def,inv_pow] using
        (tendsto_pow_atTop (Nat.ne_of_gt hn) :
          Tendsto (fun x : ℝ => x^n) atTop atTop).comp
            (tendsto_inv_nhdsGT_zero : Tendsto (fun p : ℝ => p⁻¹) l atTop)
    have hExp63 : Tendsto (fun p : ℝ => Real.exp (-(p^63)⁻¹)) l (nhds (0 : ℝ)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hInvPow 63 (by norm_num))
    have hExp64 : Tendsto (fun p : ℝ => Real.exp (-(p^64)⁻¹)) l (nhds (0 : ℝ)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hInvPow 64 (by norm_num))
    have hKFormula (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
        kappa p = (1-Real.exp (-(p^63)⁻¹))/(1-Real.exp (-(p^64)⁻¹)) := by
      have hsp : 0 < sigma p := zero_lt_one.trans_le (hSigma p hp)
      have hNumer : 2*(sigma p/2)*p = (p^63)⁻¹ := by
        dsimp only [sigma]
        field_simp [hp.1.ne']
      have hDen : 2*(sigma p/2) = sigma p := by ring
      dsimp only [kappa]
      rw [kimuraFixationFn_of_ne (div_ne_zero hsp.ne' (by norm_num : (2 : ℝ) ≠ 0))]
      change (1-Real.exp (-(2*(sigma p/2)*p)))/(1-Real.exp (-(2*(sigma p/2)))) = _
      rw [hNumer,hDen]
    have hK : Tendsto kappa l (nhds (1 : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hExp63).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hExp64) (by norm_num)
      norm_num only [sub_zero,div_self one_ne_zero] at h
      apply h.congr'
      filter_upwards [hpDomain] with p hp
      exact (hKFormula p hp).symm
    have hLife : Tendsto lifetime l (nhds (0 : ℝ)) :=
      wrightFisher_green_halfClock_rare_founder_power_bound.2
    have hTime : Tendsto (fun p : ℝ => (T p : ℝ)/sigma p) l (nhds (0 : ℝ)) := by
      have h := (hLogPow 64 (by norm_num)).const_mul 2
      simp only [mul_zero] at h
      apply h.congr'
      filter_upwards [hpDomain] with p hp
      dsimp only [sigma]
      rw [hT p hp,div_inv_eq_mul]
      ring
    have hSqrt : Tendsto (fun p : ℝ => Real.sqrt (M p)) l (nhds (0 : ℝ)) := by
      simpa only [Function.comp_def,Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hM
    have hComplement : Tendsto (fun p : ℝ => 1-kappa p) l (nhds (0 : ℝ)) := by
      simpa only [sub_self] using hK.const_sub 1
    have he1 : Tendsto e1 l (nhds (0 : ℝ)) := by
      simpa only [e1,mul_zero,zero_add] using
        ((hR.const_mul 2).add (hSqrt.const_mul 4)).add (hComplement.const_mul 2)
    have hTerm : Tendsto (fun p : ℝ =>
        (lifetime p+(T p : ℝ)/sigma p)/(2*kappa p)) l (nhds (0 : ℝ)) := by
      have hDen : Tendsto (fun p : ℝ => 2*kappa p) l (nhds (2 : ℝ)) := by
        simpa only [mul_one] using hK.const_mul 2
      convert (hLife.add hTime).div hDen (by norm_num) using 1; simp
    have he2 : Tendsto e2 l (nhds (0 : ℝ)) := by
      have h := (((((hR.const_mul 4).add (hSqrt.const_mul 8)).add
        (hComplement.const_mul 5)).add (hM.const_mul 8)).add
          ((hR.pow 2).const_mul 2)).add hTerm
      simpa only [e2,mul_zero,zero_add,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
    let theta : ℝ := if i = 0 then q else 1-q
    let background : ℝ → ℝ := fun p => theta/(1-p)
    let beta : ℝ → ℝ := fun p => background p*(1-p)*(1-I p (C p))
    let a : ℝ := theta*(1-Real.exp (-u))
    let Z : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) → ℝ := fun w => B (w (tau w).toNNReal)
    have hOrientation (w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ)) :
        (X i w-target i u q)^2 = (Z w-a)^2 := by
      by_cases hi : i = 0
      · simp only [X,target,theta,a,Z,ite_eq_left hi]
      · simp only [X,target,theta,a,Z,ite_eq_right hi]
        ring
    let V : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) → C(ℝ≥0,ℝ) :=
      twoLocusFavoredHalfPath (0 : Fin 2)
    let F : Set C(ℝ≥0,Fin 2 × Fin 2 → ℝ) := V ⁻¹' wfFirstOneBeforeZero
    have hVm : Measurable V := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (MvPolynomial.continuous_eval (margA (KB := 2) (0 : Fin 2))).measurable.comp
        (ContinuousMap.measurable_eval ((1/2 : ℝ≥0)*t))
    have hFm : MeasurableSet F := hVm measurableSet_wfFirstOneBeforeZero
    have hTau : Measurable tau := (measurable_wfFirstBoundaryTime.comp hVm).div_const 2
    have hBm : Measurable B := by dsimp only [B]; fun_prop
    have hZm : Measurable Z := hBm.comp (continuous_eval.measurable.comp
      (measurable_id.prodMk hTau.ennreal_toNNReal))
    have hFacts (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hqp : q ∈ Icc p (1-p)) :
        IsProbabilityMeasure (Q p i (C p) q) ∧
        Integrable (fun w => (X i w-target i u q)^2) (Q p i (C p) q) ∧
        (∫ w, (X i w-target i u q)^2 ∂Q p i (C p) q) ≤
          2*e2 p+2*(beta p-a)^2 := by
      have hp' : p ∈ Ioc (0 : ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
      have hpm : 0 < 1-p := by linarith [hp.2]
      have hc : 0 ≤ C p := div_nonneg hu (hLog p hp).le
      have hr : background p ∈ Icc (0 : ℝ) 1 := by
        by_cases hi : i = 0
        · simp only [background,theta,ite_eq_left hi]
          exact ⟨div_nonneg (hp.1.le.trans hqp.1) hpm.le,
            (div_le_one hpm).mpr hqp.2⟩
        · simp only [background,theta,ite_eq_right hi]
          exact ⟨div_nonneg (sub_pos.mpr hq.2).le hpm.le,
            (div_le_one hpm).mpr (by linarith [hqp.1])⟩
      let mu := P p i (C p,q)
      have hPi := (hSP.1 p hp).2 (C p) hc q hqp i
      let : IsProbabilityMeasure mu := hPi.1
      have hnu : ∑ j : Fin 2, (1/2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
      have hscalar : IsWrightFisherSelectionMutationDiffusionLaw (sigma p/2) 0 0 p
          (mu.map V) := by
        have hh := twoLocus_favoredMarginal_half (thetaA := 0) (thetaB := 0)
          (rho := C p*sigma p) (sigma := sigma p) (piA := fun _ : Fin 2 => (1/2 : ℝ))
          (piB := fun _ : Fin 2 => (1/2 : ℝ)) (i0 := (0 : Fin 2)) hnu hPi
        simpa [twoLocusFavoredHalfLaw,margA,Fin.sum_univ_two,V] using hh
      have hmass : mu F = ENNReal.ofReal (kimuraFixationFn (sigma p/2) p) := by
        have hh := hscalar.first_one_before_zero_probability
        change mu.map V wfFirstOneBeforeZero = _ at hh
        rw [Measure.map_apply hVm measurableSet_wfFirstOneBeforeZero] at hh
        exact hh
      have hkpos : 0 < kimuraFixationFn (sigma p/2) p := by
        obtain ⟨_,m,_,hm,_,hgeo⟩ := kimuraFixationFn_geometry (sigma p/2)
        exact (mul_pos hm hp.1).trans_le (hgeo p ⟨hp.1.le,hp'.2⟩).2.2.1
      have hpositive : mu F ≠ 0 := by
        rw [hmass]
        exact (ENNReal.ofReal_pos.mpr hkpos).ne'
      have hQ : IsProbabilityMeasure (Q p i (C p) q) :=
        ProbabilityTheory.cond_isProbabilityMeasure hpositive
      let : IsProbabilityMeasure (Q p i (C p) q) := hQ
      have hPi' : IsProbabilityMeasure mu ∧
          (∀ᵐ w ∂mu, w 0 = fun g : Fin 2 × Fin 2 =>
            ![![p,0],![(1-p)*(1-background p),(1-p)*background p]] g.1 g.2) ∧
          (∀ᵐ w ∂mu, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
          (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
            ∀ s t : ℝ≥0, s ≤ t →
            ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
            ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
              (∫ w, (MvPolynomial.eval (w t) f-MvPolynomial.eval (w s) f-
                ∫ v in (s : ℝ)..t, MvPolynomial.eval (w v.toNNReal)
                  (twoLocusGenerator 0 0 (C p*sigma p)
                    (fun _ : Fin 2 => (1/2 : ℝ)) (fun _ : Fin 2 => (1/2 : ℝ))
                    (0 : Fin 2) (sigma p) f))*h (fun j => w (r j)) ∂mu) = 0) := by
        convert hPi using 1
        dsimp only [background,theta]
        split_ifs <;> rfl
      have hV := twoLocus_successful_terminal_marker_quadratic_error_le
        p (background p) (C p) (sigma p) hp' hr hc (hSigma p hp) mu hPi' (T p)
      have hvInt : Integrable (fun w => (Z w-beta p)^2) (Q p i (C p) q) := hV.1
      have hvBound : (∫ w, (Z w-beta p)^2 ∂Q p i (C p) q) ≤ e2 p := hV.2.2.1
      have hInequality (w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ)) :
          (X i w-target i u q)^2 ≤ 2*(Z w-beta p)^2+2*(beta p-a)^2 := by
        rw [hOrientation]
        nlinarith [sq_nonneg ((Z w-beta p)-(beta p-a))]
      have hDomInt : Integrable (fun w => 2*(Z w-beta p)^2+2*(beta p-a)^2)
          (Q p i (C p) q) := (hvInt.const_mul 2).add (integrable_const _)
      have hInt : Integrable (fun w => (X i w-target i u q)^2) (Q p i (C p) q) := by
        apply hDomInt.mono' ?_ (Eventually.of_forall ?_)
        · have he : (fun w => (X i w-target i u q)^2) = (fun w => (Z w-a)^2) := by
            funext w
            exact hOrientation w
          rw [he]
          exact ((hZm.sub_const a).pow_const 2).aestronglyMeasurable
        · intro w
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
          exact hInequality w
      refine ⟨hQ,hInt,?_⟩
      have h := integral_mono_ae hInt hDomInt (Eventually.of_forall hInequality)
      rw [integral_add (hvInt.const_mul 2) (integrable_const _),integral_const_mul] at h
      simp only [integral_const,probReal_univ,one_smul] at h
      linarith
    refine ⟨fun p hp hqp => ⟨(hFacts p hp hqp).1,(hFacts p hp hqp).2.1⟩,?_⟩
    have hKernel (p u t : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hu : 0 < u)
      (ht : t ∈ Ioo (0 : ℝ) 1) :
      Real.rpow (p * (1-t)/(p+(1-p)*t)) (u/Real.log (1/p)) ≤ Real.exp (-u*t) := by
      have hp1 : p < 1 := by linarith [hp.2]
      have hD : 0 < p+(1-p)*t := add_pos hp.1 (mul_pos (sub_pos.mpr hp1) ht.1)
      have hBase : 0 < p*(1-t)/(p+(1-p)*t) := div_pos (mul_pos hp.1 (sub_pos.mpr ht.2)) hD
      have hL : 0 < Real.log (1/p) := Real.log_pos ((one_lt_div hp.1).mpr hp1)
      have hConcave := strictConcaveOn_log_Ioi.concaveOn.2
        hp.1 (show (0 : ℝ) < 1 by norm_num)
        (sub_nonneg.mpr ht.2.le) ht.1.le (show 1-t+t=(1:ℝ) by ring)
      simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at hConcave
      have hConv : (1-t)*p+t*1 = p+(1-p)*t := by ring
      rw [hConv] at hConcave
      have hLogSmall : Real.log (1-t) ≤ 0 := Real.log_nonpos (by linarith [ht.2])
        (by linarith [ht.1])
      have hLogBase : Real.log (p*(1-t)/(p+(1-p)*t)) ≤ t * Real.log p := by
        rw [Real.log_div (mul_pos hp.1 (sub_pos.mpr ht.2)).ne' hD.ne',
          Real.log_mul hp.1.ne' (sub_pos.mpr ht.2).ne']
        nlinarith only [hConcave,hLogSmall]
      rw [Real.rpow_eq_pow,Real.rpow_def_of_pos hBase]
      apply Real.exp_le_exp.mpr
      have hScaled := mul_le_mul_of_nonneg_right hLogBase (div_pos hu hL).le
      have hLogP : Real.log (1/p) = -Real.log p := by
        rw [Real.log_div one_ne_zero hp.1.ne',Real.log_one,zero_sub]
      have hCancel : (t*Real.log p)*(u/Real.log (1/p)) = -u*t := by
        rw [← neg_eq_iff_eq_neg.mpr hLogP]
        field_simp
      exact hScaled.trans_eq hCancel
    have hKernelLimit (u t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun p : ℝ =>
        Real.rpow (p*(1-t)/(p+(1-p)*t)) (u/Real.log (1/p)))
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds (Real.exp (-u))) := by
      let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
      have hPLim : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hD : Tendsto (fun p : ℝ => p+(1-p)*t) l (nhds t) := by
        simpa using hPLim.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hPLim).mul_const t)
      have hDLog : Tendsto (fun p : ℝ => Real.log (p+(1-p)*t)) l (nhds (Real.log t)) :=
        hD.log ht.1.ne'
      have hL : Tendsto (fun p : ℝ => Real.log (1/p)) l atTop := by
        simpa only [one_div,Real.log_inv,Function.comp_def] using
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hScale : Tendsto (fun p : ℝ => u/Real.log (1/p)) l (nhds (0 : ℝ)) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hL)
      have hExponent : Tendsto (fun p : ℝ => -u+
          (Real.log (1-t)-Real.log (p+(1-p)*t))*(u/Real.log (1/p))) l (nhds (-u)) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.sub hDLog).mul hScale)
      have hExp := Real.continuous_exp.continuousAt.tendsto.comp hExponent
      have hpPositive : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
      have hpSmall : ∀ᶠ p : ℝ in l, p < 1/2 := hPLim.eventually (gt_mem_nhds (by norm_num))
      have hEq : (fun p : ℝ => Real.rpow (p*(1-t)/(p+(1-p)*t))
          (u/Real.log (1/p))) =ᶠ[l] (fun p : ℝ => Real.exp (-u+
          (Real.log (1-t)-Real.log (p+(1-p)*t))*(u/Real.log (1/p)))) := by
        filter_upwards [hpPositive,hpSmall] with p hp0 hpHalf
        have hp1 : p < 1 := by linarith
        have hDen : 0 < p+(1-p)*t := add_pos hp0 (mul_pos (sub_pos.mpr hp1) ht.1)
        have hBase : 0 < p*(1-t)/(p+(1-p)*t) := div_pos (mul_pos hp0 (sub_pos.mpr ht.2)) hDen
        have hLogPos : 0 < Real.log (1/p) := Real.log_pos ((one_lt_div hp0).mpr hp1)
        rw [Real.rpow_eq_pow,Real.rpow_def_of_pos hBase,
          Real.log_div (mul_pos hp0 (sub_pos.mpr ht.2)).ne' hDen.ne',
          Real.log_mul hp0.ne' (sub_pos.mpr ht.2).ne']
        have hLogIdentity : Real.log p = -Real.log (1/p) := by
          rw [Real.log_div one_ne_zero hp0.ne',Real.log_one,zero_sub,neg_neg]
        rw [hLogIdentity]
        congr 1
        field_simp
        ring_nf
      exact hExp.congr' hEq.symm
    have hProperties (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
        (u : ℝ) (hu : 0 < u) :
        0 ≤ I p (u/Real.log (1/p)) ∧ I p (u/Real.log (1/p)) ≤ 1 ∧
          I p (u/Real.log (1/p)) ≤ 1/u := by
      let F : ℝ → ℝ := fun t =>
        Real.rpow (p*(1-t)/(p+(1-p)*t)) (u/Real.log (1/p))
      have hp1 : p < 1 := by linarith [hp.2]
      have hFMeas : Measurable F := by
        dsimp only [F]
        simp_rw [Real.rpow_eq_pow]
        fun_prop
      have hNonneg : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ F t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        apply Real.rpow_nonneg
        exact div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr ht.2))
          (add_pos hp.1 (mul_pos (sub_pos.mpr hp1) ht.1)).le
      have hDom : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1),
          ‖F t‖ ≤ Real.exp (-u*t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne (1 : ℝ)] with t ht hne
        have hPos : 0 ≤ F t := Real.rpow_nonneg
          (div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr ht.2))
            (add_pos hp.1 (mul_pos (sub_pos.mpr hp1) ht.1)).le) _
        rw [Real.norm_eq_abs,abs_of_nonneg hPos]
        exact hKernel p u t hp hu ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩
      have hExp : IntervalIntegrable (fun t : ℝ => Real.exp (-u*t)) volume 0 1 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have hFInt : Integrable F (volume.restrict (Ioc (0 : ℝ) 1)) :=
        hExp.1.mono' hFMeas.aestronglyMeasurable hDom
      have hIeq : I p (u/Real.log (1/p)) = ∫ t in Ioc (0 : ℝ) 1, F t := by
        exact intervalIntegral.integral_of_le zero_le_one
      have hI0 : 0 ≤ I p (u/Real.log (1/p)) := by
        rw [hIeq]
        exact integral_nonneg_of_ae hNonneg
      have hI1 : I p (u/Real.log (1/p)) ≤ 1 := by
        rw [hIeq]
        have hFOne : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), F t ≤ 1 := by
          filter_upwards [hDom,ae_restrict_mem measurableSet_Ioc] with t ht htt
          have hExpLe : Real.exp (-u*t) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) htt.1.le)
          exact (le_abs_self (F t)).trans (by
            simpa only [Real.norm_eq_abs] using ht.trans hExpLe)
        have hm := integral_mono_ae hFInt (integrable_const (1 : ℝ)) hFOne
        simpa using hm
      have hExpBig := integrableOn_exp_mul_Ioi (a := -u) (neg_neg_of_pos hu) 0
      have hSubset : Ioc (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
      have hIntBound := setIntegral_mono_set hExpBig
        (Eventually.of_forall fun t => (Real.exp_pos (-u*t)).le)
        (Eventually.of_forall hSubset)
      have hExpValue : (∫ t : ℝ in Ioi (0 : ℝ), Real.exp (-u*t)) = 1/u := by
        simpa using integral_exp_mul_Ioi (a := -u) (neg_neg_of_pos hu) 0
      refine ⟨hI0,hI1,?_⟩
      rw [hIeq]
      calc
        (∫ t in Ioc (0 : ℝ) 1, F t) ≤
            ∫ t in Ioc (0 : ℝ) 1, Real.exp (-u*t) :=
          integral_mono_ae hFInt hExp.1
            (hDom.mono fun t ht => (le_abs_self (F t)).trans (by simpa using ht))
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-u*t) := hIntBound
        _ = 1/u := hExpValue
    have hInnerLimit (u : ℝ) (hu : 0 < u) :
        Tendsto (fun p : ℝ => I p (u/Real.log (1/p))) l (nhds (Real.exp (-u))) := by
      have hFMeas : ∀ᶠ p : ℝ in l, AEStronglyMeasurable
          (fun t : ℝ => Real.rpow (p*(1-t)/(p+(1-p)*t)) (u/Real.log (1/p)))
          (volume.restrict (Ioc (0 : ℝ) 1)) := by
        apply Eventually.of_forall
        intro p
        have h : Measurable (fun t : ℝ =>
            Real.rpow (p*(1-t)/(p+(1-p)*t)) (u/Real.log (1/p))) := by
          simp_rw [Real.rpow_eq_pow]
          fun_prop
        exact h.aestronglyMeasurable
      have hBound : ∀ᶠ p : ℝ in l, ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1),
          ‖Real.rpow (p*(1-t)/(p+(1-p)*t)) (u/Real.log (1/p))‖ ≤ 1 := by
        filter_upwards [hpDomain] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne (1 : ℝ)] with t ht hne
        have hp1 : p < 1 := by linarith [hp.2]
        have hBase : 0 ≤ p*(1-t)/(p+(1-p)*t) :=
          div_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr ht.2))
            (add_pos hp.1 (mul_pos (sub_pos.mpr hp1) ht.1)).le
        have hNonneg : 0 ≤ Real.rpow (p*(1-t)/(p+(1-p)*t))
            (u/Real.log (1/p)) := Real.rpow_nonneg hBase _
        rw [Real.norm_eq_abs,abs_of_nonneg hNonneg]
        exact (hKernel p u t hp hu ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩).trans
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) ht.1.le))
      have hPointwise : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1),
          Tendsto (fun p : ℝ => Real.rpow (p*(1-t)/(p+(1-p)*t))
            (u/Real.log (1/p))) l (nhds (Real.exp (-u))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne (1 : ℝ)] with t ht hne
        exact hKernelLimit u t ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩
      have h := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
        hFMeas hBound (integrable_const (1 : ℝ)) hPointwise
      simpa [I,intervalIntegral.integral_of_le zero_le_one] using h
    have hInner : Tendsto (fun p : ℝ => I p (C p)) l (nhds (Real.exp (-u))) := by
      rcases hu.eq_or_lt with rfl | hu'
      · simp only [neg_zero,Real.exp_zero]
        have heq : (fun p : ℝ => I p (C p)) = (fun _ : ℝ => (1 : ℝ)) := by
          funext p
          simp [I,C,Real.rpow_zero]
        rw [heq]
        exact tendsto_const_nhds
      · exact hInnerLimit u hu'
    have hBeta : Tendsto beta l (nhds a) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hInner).const_mul theta
      apply h.congr'
      filter_upwards [hpDomain] with p hp
      dsimp only [beta,background]
      field_simp [(by linarith [hp.2] : (1-p : ℝ) ≠ 0)]
    have hBound : Tendsto (fun p : ℝ => 2*e2 p+2*(beta p-a)^2) l (nhds (0 : ℝ)) := by
      simpa only [sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,zero_add] using
        (he2.const_mul 2).add (((hBeta.sub_const a).pow 2).const_mul 2)
    have hpFeasible : ∀ᶠ p : ℝ in l, q ∈ Icc p (1-p) := by
      have hLeft : ∀ᶠ p : ℝ in l, p < q := hP.eventually (gt_mem_nhds hq.1)
      have hRight : ∀ᶠ p : ℝ in l, p < 1-q :=
        hP.eventually (gt_mem_nhds (sub_pos.mpr hq.2))
      filter_upwards [hLeft,hRight] with p hpq hpq'
      exact ⟨hpq.le,by linarith⟩
    apply squeeze_zero' _ _ hBound
    · exact Eventually.of_forall fun p => integral_nonneg fun _ => sq_nonneg _
    · filter_upwards [hpDomain,hpFeasible] with p hp hqp
      exact (hFacts p hp hqp).2.2

end Rhone.Diffusion
