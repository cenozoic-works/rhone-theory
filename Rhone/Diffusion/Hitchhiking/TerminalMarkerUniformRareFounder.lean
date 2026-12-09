/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalMarkerRareFounder
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighScaledKernelError

/-! # Actual terminal marker concentration uniformly on each finite scaled interval. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_terminal_marker_L2_uniform_rare_founder :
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
      ∀ U : ℝ, 0 ≤ U →
        (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
          ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) U →
          ∀ q : ℝ, q ∈ Set.Icc p (1 - p) → ∀ i : Fin 2,
            IsProbabilityMeasure (Q p i (u / Real.log (1 / p)) q) ∧
              Integrable (fun w => (X i w - target i u q) ^ 2)
                (Q p i (u / Real.log (1 / p)) q)) ∧
        (∀ eps : ℝ, 0 < eps →
          ∀ᶠ p : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
            ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) U →
            ∀ q : ℝ, q ∈ Set.Icc p (1 - p) → ∀ i : Fin 2,
              (∫ w, (X i w - target i u q) ^ 2
                ∂Q p i (u / Real.log (1 / p)) q) < eps) := by
  intro sigma
  classical
  have hSigma (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 1 ≤ sigma p := by
    have hp1 : p ≤ 1 := by linarith [hp.2]
    have hpow : p^64 ≤ 1 := pow_le_one₀ hp.1.le hp1
    dsimp only [sigma]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (pow_pos hp.1 64)).mpr (by simpa using hpow)
  let P := twoLocus_successful_terminal_marker_L2_rare_founder.choose
  have hTL := twoLocus_successful_terminal_marker_L2_rare_founder.choose_spec
  refine ⟨P,hTL.1,?_⟩
  intro B tau Q X target U hU
  · let Log : ℝ → ℝ := fun p => Real.log (1/p)
    let C : ℝ → ℝ := fun p => U/Log p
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
        M p = 2*Real.exp (36*U)*(Log p*p^44) := by
      have hArg : 2*(9*C p+5)*(2*Log p) = 36*U+20*Log p := by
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
      have h := (hLogPow 44 (by norm_num)).const_mul (2*Real.exp (36*U))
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
    let Z : C(ℝ≥0,Fin 2 × Fin 2 → ℝ) → ℝ := fun w => B (w (tau w).toNNReal)
    let bound : ℝ → ℝ := fun p => 2*e2 p+2*(2*U/Log p)^2
    have hReg (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
        (u : ℝ) (hu : u ∈ Icc (0 : ℝ) U) (q : ℝ) (hqp : q ∈ Icc p (1-p)) (i : Fin 2) :
        IsProbabilityMeasure (Q p i (u/Log p) q) ∧
          Integrable (fun w => (X i w-target i u q)^2) (Q p i (u/Log p) q) := by
      have hq : q ∈ Ioo (0 : ℝ) 1 :=
        ⟨hp.1.trans_le hqp.1,by linarith [hp.1,hqp.2]⟩
      exact (hTL.2 u hu.1 q hq i).1 p hp hqp
    have hQuant (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
        (u : ℝ) (hu : u ∈ Icc (0 : ℝ) U) (q : ℝ) (hqp : q ∈ Icc p (1-p)) (i : Fin 2) :
        (∫ w, (X i w-target i u q)^2 ∂Q p i (u/Log p) q) ≤ bound p := by
      let c : ℝ := u/Log p
      let theta : ℝ := if i = 0 then q else 1-q
      let background : ℝ := theta/(1-p)
      let beta : ℝ := background*(1-p)*(1-I p c)
      let a : ℝ := theta*(1-Real.exp (-u))
      have hq : q ∈ Ioo (0 : ℝ) 1 :=
        ⟨hp.1.trans_le hqp.1,by linarith [hp.1,hqp.2]⟩
      have hpm : 0 < 1-p := by linarith [hp.2]
      have hc : 0 ≤ c := div_nonneg hu.1 (hLog p hp).le
      have hcC : c ≤ C p := div_le_div_of_nonneg_right hu.2 (hLog p hp).le
      have ht : theta ∈ Icc (0 : ℝ) 1 := by
        by_cases hi : i = 0
        · simpa only [theta,ite_eq_left hi] using ⟨hq.1.le,hq.2.le⟩
        · simp only [theta,ite_eq_right hi]
          exact ⟨sub_nonneg.mpr hq.2.le,by linarith [hq.1]⟩
      have hr : background ∈ Icc (0 : ℝ) 1 := by
        by_cases hi : i = 0
        · simp only [background,theta,ite_eq_left hi]
          exact ⟨div_nonneg hq.1.le hpm.le,(div_le_one hpm).mpr hqp.2⟩
        · simp only [background,theta,ite_eq_right hi]
          exact ⟨div_nonneg (sub_pos.mpr hq.2).le hpm.le,
            (div_le_one hpm).mpr (by linarith [hqp.1])⟩
      have hOrientation (w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ)) :
          (X i w-target i u q)^2 = (Z w-a)^2 := by
        by_cases hi : i = 0
        · simp only [X,target,theta,a,Z,ite_eq_left hi]
        · simp only [X,target,theta,a,Z,ite_eq_right hi]
          ring_nf
      have hBeta : beta = theta*(1-I p c) := by
        dsimp only [beta,background]
        field_simp [hpm.ne']
      have hBias : |beta-a| ≤ 2*U/Log p := by
        have heq : beta-a = -(theta*(I p c-Real.exp (-u))) := by
          rw [hBeta]
          dsimp only [a]
          ring_nf
        rw [heq,abs_neg,abs_mul,abs_of_nonneg ht.1]
        calc
          _ ≤ |I p c-Real.exp (-u)| := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
          _ ≤ 2*u/Log p := maynardSmithHaigh_scaled_kernel_log_error_le p u hp hu.1
          _ ≤ 2*U/Log p := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu.2 (by norm_num)) (hLog p hp).le
      have hBiasSq : (beta-a)^2 ≤ (2*U/Log p)^2 := by
        have h0 : 0 ≤ 2*U/Log p := div_nonneg (mul_nonneg (by norm_num) hU) (hLog p hp).le
        nlinarith [sq_abs (beta-a),abs_nonneg (beta-a)]
      let mu := P p i (c,q)
      have hPi := (hTL.1 p hp).2 c hc q hqp i
      have hPi' : IsProbabilityMeasure mu ∧
          (∀ᵐ w ∂mu, w 0 = fun g : Fin 2 × Fin 2 =>
            ![![p,0],![(1-p)*(1-background),(1-p)*background]] g.1 g.2) ∧
          (∀ᵐ w ∂mu, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
          (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
            ∀ s t : ℝ≥0, s ≤ t →
            ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
            ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
              (∫ w, (MvPolynomial.eval (w t) f-MvPolynomial.eval (w s) f-
                ∫ v in (s : ℝ)..t, MvPolynomial.eval (w v.toNNReal)
                  (twoLocusGenerator 0 0 (c*sigma p)
                    (fun _ : Fin 2 => (1/2 : ℝ)) (fun _ : Fin 2 => (1/2 : ℝ))
                    (0 : Fin 2) (sigma p) f))*h (fun j => w (r j)) ∂mu) = 0) := by
        convert hPi using 1
        dsimp only [background,theta]
        split_ifs <;> rfl
      have hp' : p ∈ Ioc (0 : ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
      have hV := twoLocus_successful_terminal_marker_quadratic_error_le
        p background c (sigma p) hp' hr hc (hSigma p hp) mu hPi' (T p)
      let m : ℝ := (T p : ℝ)*Real.exp (2*(9*c+5)*(T p : ℝ))/sigma p
      have hm : m ≤ M p := by
        apply div_le_div_of_nonneg_right _ (zero_lt_one.trans_le (hSigma p hp)).le
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (T p).property
        nlinarith [(T p).property]
      have hvInt : Integrable (fun w => (Z w-beta)^2) (Q p i c q) := hV.1
      have hvRaw : (∫ w, (Z w-beta)^2 ∂Q p i c q) ≤
          4*Rtail p+8*Real.sqrt m+5*(1-kappa p)+8*m+2*(Rtail p)^2+
            (lifetime p+(T p : ℝ)/sigma p)/(2*kappa p) := hV.2.2.1
      have hvBound : (∫ w, (Z w-beta)^2 ∂Q p i c q) ≤ e2 p := by
        apply hvRaw.trans
        dsimp only [e2]
        nlinarith [Real.sqrt_le_sqrt hm]
      have hRegular := hReg p hp u hu q hqp i
      let : IsProbabilityMeasure (Q p i c q) := hRegular.1
      have hDomInt : Integrable (fun w => 2*(Z w-beta)^2+2*(beta-a)^2) (Q p i c q) :=
        (hvInt.const_mul 2).add (integrable_const _)
      have hInequality (w : C(ℝ≥0,Fin 2 × Fin 2 → ℝ)) :
          (X i w-target i u q)^2 ≤ 2*(Z w-beta)^2+2*(beta-a)^2 := by
        rw [hOrientation]
        nlinarith [sq_nonneg ((Z w-beta)-(beta-a))]
      have h := integral_mono_ae hRegular.2 hDomInt (Eventually.of_forall hInequality)
      rw [integral_add (hvInt.const_mul 2) (integrable_const _),integral_const_mul] at h
      simp only [integral_const,probReal_univ,one_smul] at h
      dsimp only [bound]
      linarith
    have hLogTop : Tendsto Log l atTop := by
      simpa only [Log,one_div,Real.log_inv,Function.comp_def] using
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hRatio : Tendsto (fun p : ℝ => 2*U/Log p) l (nhds (0 : ℝ)) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hLogTop).const_mul (2*U)
    have hBound : Tendsto bound l (nhds (0 : ℝ)) := by
      simpa only [bound,mul_zero,zero_add,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        (he2.const_mul 2).add ((hRatio.pow 2).const_mul 2)
    refine ⟨hReg,?_⟩
    intro eps heps
    have hSmall := hBound.eventually (gt_mem_nhds heps)
    filter_upwards [hpDomain,hSmall] with p hp hsmall
    intro u hu q hqp i
    exact (hQuant p hp u hu q hqp i).trans_lt hsmall

end Rhone.Diffusion
