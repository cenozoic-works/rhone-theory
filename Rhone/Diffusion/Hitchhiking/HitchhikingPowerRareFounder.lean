/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalDiversityRecombinationArea
public import Rhone.Diffusion.WrightFisher.RareFounderLifetime
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighFiniteScaledArea

/-! # Actual hitchhiking loss under a simultaneous rare-founder power scaling. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory ProbabilityTheory Set Filter Topology MvPolynomial
open scoped NNReal BoundedContinuousFunction ENNReal

theorem twoLocus_successful_hitchhiking_area_power_rare_founder :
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
          (nhds ((1 - Real.exp (-2 * U)) / 6)) := by
  intro sigma
  classical
  have hSigma (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 1 ≤ sigma p := by
    have hp1 : p ≤ 1 := by linarith [hp.2]
    have hpow : p^64 ≤ 1 := pow_le_one₀ hp.1.le hp1
    dsimp only [sigma]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (pow_pos hp.1 64)).mpr (by simpa using hpow)
  let P : ℝ → Fin 2 → Kernel (ℝ × ℝ) C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
    fun p => if hp : p ∈ Ioo (0 : ℝ) (1/2) then
      (twoLocus_successful_terminal_diversity_recombination_area_exists
        p (sigma p) hp (hSigma p hp)).choose else 0
  have hPeq (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
      P p = (twoLocus_successful_terminal_diversity_recombination_area_exists
        p (sigma p) hp (hSigma p hp)).choose := by
    simp only [P,dite_eq_left hp]
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    have h := (twoLocus_successful_terminal_diversity_recombination_area_exists
      p (sigma p) hp (hSigma p hp)).choose_spec
    rw [← hPeq p hp] at h
    exact ⟨h.1,h.2.1⟩
  · intro D B tau Q Hterminal average loss U hU
    let Log : ℝ → ℝ := fun p => Real.log (1/p)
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
    let E : ℝ → ℝ := fun p => U*(1-2*p)*(2*e1 p+2*e2 p)
    let actual : ℝ → ℝ := fun p => Log p*(∫ c in (0 : ℝ)..C p, loss p c)
    let profile : ℝ → ℝ := fun p =>
      Log p*(D p*(∫ c in (0 : ℝ)..C p, (I p c)^2))
    have hLog (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : 0 < Log p :=
      Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have hT (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) : (T p : ℝ) = 2*Log p :=
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (hLog p hp).le)
    have hError (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
        StronglyMeasurable (loss p) ∧ IntervalIntegrable (loss p) volume 0 (C p) ∧
          |actual p-profile p| ≤ E p := by
      have h := (twoLocus_successful_terminal_diversity_recombination_area_exists
        p (sigma p) hp (hSigma p hp)).choose_spec
      rw [← hPeq p hp] at h
      have hc : 0 ≤ C p := div_nonneg hU (hLog p hp).le
      have hF := h.2.2 (T p) (C p) hc
      refine ⟨hF.1,hF.2.1,?_⟩
      have hb : |(∫ c in (0 : ℝ)..C p, loss p c) -
          D p*(∫ c in (0 : ℝ)..C p, (I p c)^2)| ≤
          C p*(1-2*p)*(2*e1 p+2*e2 p) := hF.2.2
      have hCancel : Log p*C p = U := by dsimp only [C]; field_simp [(hLog p hp).ne']
      calc
        |actual p-profile p| = Log p*|(∫ c in (0 : ℝ)..C p, loss p c) -
            D p*(∫ c in (0 : ℝ)..C p, (I p c)^2)| := by
          dsimp only [actual,profile]
          rw [← mul_sub,abs_mul,abs_of_pos (hLog p hp)]
        _ ≤ Log p*(C p*(1-2*p)*(2*e1 p+2*e2 p)) :=
          mul_le_mul_of_nonneg_left hb (hLog p hp).le
        _ = E p := by dsimp only [E]; linear_combination (1-2*p)*(2*e1 p+2*e2 p)*hCancel
    refine ⟨fun p hp => ⟨(hError p hp).1,(hError p hp).2.1⟩,?_⟩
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
      have hFac : Tendsto (fun p : ℝ => U*(1-2*p)) l (nhds U) := by
        simpa only [mul_zero,sub_zero,mul_one] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub (hP.const_mul 2)).const_mul U)
      simpa only [E,mul_zero,zero_add] using
        hFac.mul ((he1.const_mul 2).add (he2.const_mul 2))
    have hDifference : Tendsto (fun p : ℝ => actual p-profile p) l (nhds (0 : ℝ)) := by
      apply squeeze_zero_norm' _ hE
      filter_upwards [hpDomain] with p hp
      simpa only [Real.norm_eq_abs] using (hError p hp).2.2
    have hProfile : Tendsto profile l (nhds ((1-Real.exp (-2*U))/6)) := by
      simpa only [profile,Log,D,I,C,mul_assoc] using
        maynardSmithHaigh_finite_scaled_area_rare_founder U hU
    simpa only [sub_add_cancel,zero_add,actual,Log,C] using hDifference.add hProfile

end Rhone.Diffusion
