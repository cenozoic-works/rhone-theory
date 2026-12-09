/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.HitchhikingPowerRareFounder

/-! # Actual scaled diversity-loss profile in L1 and uniform finite-cutoff area. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_successful_scaled_actual_profile_L1_and_uniform_area :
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
      let D : ℝ → ℝ := fun p => (1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : ℝ → Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
        fun p i c q => ProbabilityTheory.cond (P p i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
      let average : ℝ → ℝ → ℝ → ℝ := fun p c q =>
        (1 - q) * (∫ w, Hterminal w ∂Q p 0 c q) +
          q * (∫ w, Hterminal w ∂Q p 1 c q)
      let loss : ℝ → ℝ → ℝ := fun p c =>
        D p - ∫ q in p..(1 - p), average p c q
      ∀ U : ℝ, 0 ≤ U →
        (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
          StronglyMeasurable (loss p) ∧
            IntervalIntegrable (loss p) volume 0 (U / Real.log (1 / p))) ∧
        Filter.Tendsto
          (fun p : ℝ => Real.log (1 / p) *
            (∫ c in (0 : ℝ)..(U / Real.log (1 / p)), loss p c))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds ((1 - Real.exp (-2 * U)) / 6)) ∧
        (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
          IntervalIntegrable
            (fun u : ℝ => loss p (u / Real.log (1 / p))) volume 0 U) ∧
        Filter.Tendsto
          (fun p : ℝ => ∫ u in (0 : ℝ)..U,
            |loss p (u / Real.log (1 / p)) - Real.exp (-2 * u) / 3|)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) ∧
        (∀ eps : ℝ, 0 < eps →
          ∀ᶠ p : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
            ∀ v : ℝ, v ∈ Set.Icc (0 : ℝ) U →
              |Real.log (1 / p) *
                (∫ c in (0 : ℝ)..(v / Real.log (1 / p)), loss p c) -
                  (1 - Real.exp (-2 * v)) / 6| < eps) := by
  intro sigma
  classical
  have hSigma (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 1 ≤ sigma p := by
    have hp1 : p ≤ 1 := by linarith [hp.2]
    have hpow : p^64 ≤ 1 := pow_le_one₀ hp.1.le hp1
    dsimp only [sigma]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (pow_pos hp.1 64)).mpr (by simpa using hpow)
  let P := twoLocus_successful_hitchhiking_area_power_rare_founder.choose
  have hCJ := twoLocus_successful_hitchhiking_area_power_rare_founder.choose_spec
  refine ⟨P, hCJ.1, ?_⟩
  intro D B tau Q Hterminal average loss U hU
  have hOriginal := hCJ.2 U hU
  refine ⟨hOriginal.1,hOriginal.2,?_⟩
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
    let E : ℝ → ℝ := fun p => (1-2*p)*(2*e1 p+2*e2 p)
    have hLog (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 0 < Log p :=
      Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have hT (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : (T p : ℝ) = 2*Log p :=
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (hLog p hp).le)
    have hScaled (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
        IntervalIntegrable (fun u : ℝ => loss p (u/Log p)) volume 0 U := by
      have hb : IntervalIntegrable (loss p) volume 0 (U/Log p) := (hOriginal.1 p hp).2
      have h := hb.comp_mul_left (c := (Log p)⁻¹)
      rw [zero_div,div_inv_eq_mul,div_mul_cancel₀ U (hLog p hp).ne'] at h
      simpa only [div_eq_mul_inv,mul_comm,Log] using h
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
    have hE : Tendsto E l (nhds (0 : ℝ)) := by
      have hFac : Tendsto (fun p : ℝ => 1-2*p) l (nhds (1 : ℝ)) := by
        simpa only [mul_zero,sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (hP.const_mul 2)
      simpa only [E,mul_zero,zero_add] using
        hFac.mul ((he1.const_mul 2).add (he2.const_mul 2))
    have hEnvelope (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
        (u : ℝ) (hu : u ∈ Icc (0 : ℝ) U) :
        |loss p (u/Log p)-D p*(I p (u/Log p))^2| ≤ E p := by
      let c := u/Log p
      have hc : 0 ≤ c := div_nonneg hu.1 (hLog p hp).le
      have hcC : c ≤ C p := div_le_div_of_nonneg_right hu.2 (hLog p hp).le
      let slice : Fin 2 → Kernel ℝ C(ℝ≥0, Fin 2 × Fin 2 → ℝ) := fun i =>
        (P p i).comap (fun q : ℝ => (c,q)) (measurable_const.prodMk measurable_id)
      have hb := twoLocus_successful_terminal_diversity_frequency_average_error_le
        p c (sigma p) hp hc (hSigma p hp) slice
        (by intro q hq; exact (hCJ.1 p hp).2 c hc q hq) (T p)
      let m : ℝ := (T p : ℝ)*Real.exp (2*(9*c+5)*(T p : ℝ))/sigma p
      have hm : m ≤ M p := by
        apply div_le_div_of_nonneg_right _ (zero_lt_one.trans_le (hSigma p hp)).le
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (T p).property
        nlinarith [(T p).property]
      have hs := Real.sqrt_le_sqrt hm
      have hb' := hb.2.2.1
      change |(∫ q in p..(1-p), average p c q)-(1-I p c)*(2-(1-I p c))*D p| ≤
        (1-2*p)*(2*(2*Rtail p+4*Real.sqrt m+2*(1-kappa p))+
          2*(4*Rtail p+8*Real.sqrt m+5*(1-kappa p)+8*m+2*(Rtail p)^2+
            (lifetime p+(T p : ℝ)/sigma p)/(2*kappa p))) at hb'
      have hEq : loss p c-D p*(I p c)^2 =
          -((∫ q in p..(1-p), average p c q)-(1-I p c)*(2-(1-I p c))*D p) := by
        dsimp only [loss]
        ring
      change |loss p c-D p*(I p c)^2| ≤ E p
      rw [hEq,abs_neg]
      apply hb'.trans
      dsimp only [E,e1,e2]
      nlinarith [hp.2]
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
    have hD : Tendsto D l (nhds ((1 : ℝ)/3)) := by
      convert (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hP.pow 2))).add
        (tendsto_const_nhds.mul (hP.pow 3)) using 1
      norm_num [D]
    have hDAbs (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : |D p| ≤ 2 := by
      have hp1 : p ≤ 1 := by linarith [hp.2]
      have hp2 := pow_le_one₀ hp.1.le hp1 (n := 2)
      have hp3 := pow_le_one₀ hp.1.le hp1 (n := 3)
      dsimp only [D]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg p,pow_nonneg hp.1.le 3],
        by nlinarith [sq_nonneg p,pow_nonneg hp.1.le 3]⟩
    have hTargetInt : IntervalIntegrable (fun u : ℝ => Real.exp (-2*u)/3) volume 0 U :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const 3)
        |>.intervalIntegrable _ _
    let error : ℝ → ℝ → ℝ := fun p u =>
      |loss p (u/Log p)-Real.exp (-2*u)/3|
    have hErrorInt (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
        IntervalIntegrable (error p) volume 0 U := ((hScaled p hp).sub hTargetInt).abs
    have hMeas : ∀ᶠ p : ℝ in l, AEStronglyMeasurable (error p)
        (volume.restrict (Ioc (0 : ℝ) U)) := by
      filter_upwards [hpDomain] with p hp
      exact (hErrorInt p hp).1.aestronglyMeasurable
    have hBound : ∀ᶠ p : ℝ in l, ∀ᵐ u : ℝ ∂volume.restrict (Ioc (0 : ℝ) U),
        ‖error p u‖ ≤ 4 := by
      have hSmall : ∀ᶠ p : ℝ in l, E p < 1 := hE.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [hpDomain,hSmall] with p hp hsmall
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      obtain ⟨hi0,hi1,_⟩ := hProperties p hp u hu.1
      have hi2 : (I p (u/Log p))^2 ≤ 1 := pow_le_one₀ hi0 hi1
      have hProfile : |D p*(I p (u/Log p))^2| ≤ 2 := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg (I p (u/Log p)))]
        nlinarith [hDAbs p hp,sq_nonneg (I p (u/Log p)),abs_nonneg (D p)]
      have ht : |Real.exp (-2*u)/3| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        have he : Real.exp (-2*u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
        linarith
      have hTri := abs_sub_le (loss p (u/Log p)) (D p*(I p (u/Log p))^2)
        (Real.exp (-2*u)/3)
      have hTri2 := abs_sub (D p*(I p (u/Log p))^2) (Real.exp (-2*u)/3)
      have hEnv := hEnvelope p hp u ⟨hu.1.le,hu.2⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
      linarith
    have hPointwise : ∀ᵐ u : ℝ ∂volume.restrict (Ioc (0 : ℝ) U),
        Tendsto (fun p : ℝ => error p u) l (nhds (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hDiff : Tendsto (fun p : ℝ => loss p (u/Log p)-D p*(I p (u/Log p))^2)
          l (nhds (0 : ℝ)) := by
        apply squeeze_zero_norm' _ hE
        filter_upwards [hpDomain] with p hp
        simpa only [Real.norm_eq_abs] using hEnvelope p hp u ⟨hu.1.le,hu.2⟩
      have hProfile : Tendsto (fun p : ℝ => D p*(I p (u/Log p))^2) l
          (nhds ((1/3 : ℝ)*(Real.exp (-u))^2)) :=
        hD.mul ((hInnerLimit u hu.1).pow 2)
      have hValue : (1/3 : ℝ)*(Real.exp (-u))^2 = Real.exp (-2*u)/3 := by
        rw [pow_two,← Real.exp_add]
        have he : -u+-u = -2*u := by ring
        rw [he]
        ring
      rw [hValue] at hProfile
      have hActual := hDiff.add hProfile
      simp only [zero_add,sub_add_cancel] at hActual
      simpa only [error,sub_self,abs_zero] using (hActual.sub_const (Real.exp (-2*u)/3)).abs
    have hL1 : Tendsto (fun p : ℝ => ∫ u in (0 : ℝ)..U, error p u) l
        (nhds (0 : ℝ)) := by
      have h := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (4 : ℝ))
        hMeas hBound (integrable_const (4 : ℝ)) hPointwise
      simpa only [intervalIntegral.integral_of_le hU,integral_zero] using h
    refine ⟨hScaled,hL1,?_⟩
    intro eps heps
    have hSmall := hL1.eventually (gt_mem_nhds heps)
    filter_upwards [hpDomain,hSmall] with p hp hsmall
    intro v hv
    have hExpValue : (∫ u in (0 : ℝ)..v, Real.exp (-2*u)/3) =
        (1-Real.exp (-2*v))/6 := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_mul_left Real.exp (by norm_num),integral_exp]
      simp only [mul_zero,Real.exp_zero,smul_eq_mul]
      ring
    have hRescale : Real.log (1/p)*(∫ c in (0 : ℝ)..(v/Real.log (1/p)), loss p c) =
        ∫ u in (0 : ℝ)..v, loss p (u/Log p) := by
      have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := v)
        (loss p) (hLog p hp).ne'
      simpa only [Log,zero_div,smul_eq_mul] using h.symm
    have hSub : uIcc (0 : ℝ) v ⊆ uIcc (0 : ℝ) U := by
      rw [uIcc_of_le hv.1,uIcc_of_le hU]
      exact fun x hx => ⟨hx.1,hx.2.trans hv.2⟩
    rw [hRescale,← hExpValue,← intervalIntegral.integral_sub
      ((hScaled p hp).mono_set hSub) (hTargetInt.mono_set hSub)]
    calc
      |∫ u in (0 : ℝ)..v, loss p (u/Log p)-Real.exp (-2*u)/3| ≤
          ∫ u in (0 : ℝ)..v, error p u :=
        intervalIntegral.abs_integral_le_integral_abs hv.1
      _ ≤ ∫ u in (0 : ℝ)..U, error p u :=
        intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
          (Eventually.of_forall fun _ => abs_nonneg _) (hErrorInt p hp)
      _ < eps := hsmall

end Rhone.Diffusion
