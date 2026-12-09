/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityProfile
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Recombination diversity-loss area and its rare-founder limit. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter
open scoped Topology
/-- Source: maynard_smith_haigh1974, “sec. 3, pp. 28–29, eq. (28)–(29)”. -/
theorem maynardSmithHaigh_diversity_loss_area_rare_founder :
    let I : ℝ → ℝ → ℝ := fun p c => ∫ t in (0 : ℝ)..1,
      Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
    (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      MeasureTheory.IntegrableOn (fun c : ℝ => (I p c) ^ 2) (Set.Ioi (0 : ℝ))) ∧
    Filter.Tendsto
      (fun p : ℝ => Real.log (1 / p) *
        (∫ c : ℝ in Set.Ioi (0 : ℝ), (I p c) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ((1 : ℝ) / 2)) := by
  intro I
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
      ring
    exact hExp.congr' hEq.symm
  have hMeas (p : ℝ) : StronglyMeasurable (fun c : ℝ => I p c) := by
    have hJoint : Measurable (fun z : ℝ × ℝ =>
        Real.rpow (p*(1-z.2)/(p+(1-p)*z.2)) z.1) := by
      simp_rw [Real.rpow_eq_pow]
      fun_prop
    simpa only [I,intervalIntegral.integral_of_le zero_le_one] using
      hJoint.stronglyMeasurable.integral_prod_right'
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
  have hBoundInt : IntegrableOn (fun u : ℝ => 4/(1+u)^2) (Ioi (0 : ℝ)) := by
    change Integrable (fun u : ℝ => 4/(1+u)^2) (volume.restrict (Ioi (0 : ℝ)))
    have h := (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ))
      (c := (0 : ℝ)) (m := (1 : ℝ)) (by norm_num) (by norm_num)).const_mul (4 : ℝ)
    simpa [Real.rpow_neg,Real.rpow_two,div_eq_mul_inv,add_comm] using h
  have hDom (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (u : ℝ) (hu : 0 < u) :
      ‖(I p (u/Real.log (1/p)))^2‖ ≤ 4/(1+u)^2 := by
    obtain ⟨hz0,hz1,hzu⟩ := hProperties p hp u hu
    have hDen : 0 < 1+u := by linarith
    have hZ : I p (u/Real.log (1/p)) ≤ 2/(1+u) := by
      by_cases hSmall : u ≤ 1
      · exact hz1.trans ((le_div_iff₀ hDen).mpr (by linarith))
      · exact hzu.trans ((div_le_div_iff₀ hu hDen).mpr (by linarith))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    calc
      (I p (u/Real.log (1/p)))^2 ≤ (2/(1+u))^2 := by gcongr
      _ = 4/(1+u)^2 := by rw [div_pow]; norm_num
  have hScaledInt (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
      IntegrableOn (fun u : ℝ => (I p (u/Real.log (1/p)))^2) (Ioi (0 : ℝ)) := by
    apply hBoundInt.mono'
    · exact (((hMeas p).comp_measurable (measurable_id.div_const _)).pow 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hDom p hp u hu
  have hOriginalInt (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
      IntegrableOn (fun c : ℝ => (I p c)^2) (Ioi (0 : ℝ)) := by
    have hL : 0 < Real.log (1/p) := Real.log_pos
      ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun c : ℝ => (I p c)^2) 0 (inv_pos.mpr hL)).mp
      (by simpa [div_eq_mul_inv,mul_comm] using hScaledInt p hp)
    simpa using h
  let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
  have hPLim : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpPositive : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
  have hpSmall : ∀ᶠ p : ℝ in l, p < 1/2 := hPLim.eventually (gt_mem_nhds (by norm_num))
  have hpDomain : ∀ᶠ p : ℝ in l, p ∈ Ioo (0 : ℝ) (1 / 2) :=
    hpPositive.and hpSmall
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
  have hOuterMeas : ∀ᶠ p : ℝ in l, AEStronglyMeasurable
      (fun u : ℝ => (I p (u/Real.log (1/p)))^2)
      (volume.restrict (Ioi (0 : ℝ))) := Eventually.of_forall fun p =>
    (((hMeas p).comp_measurable (measurable_id.div_const _)).pow 2).aestronglyMeasurable
  have hOuterBound : ∀ᶠ p : ℝ in l, ∀ᵐ u : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ‖(I p (u/Real.log (1/p)))^2‖ ≤ 4/(1+u)^2 := by
    filter_upwards [hpDomain] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hDom p hp u hu
  have hOuterPointwise : ∀ᵐ u : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun p : ℝ => (I p (u/Real.log (1/p)))^2) l
        (nhds ((Real.exp (-u))^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hInnerLimit u hu).pow 2
  have hOuter := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => 4/(1+u)^2) hOuterMeas hOuterBound hBoundInt hOuterPointwise
  have hExpIntegral : (∫ u : ℝ in Ioi (0 : ℝ), (Real.exp (-u))^2) = (1 : ℝ)/2 := by
    have hEq : (fun u : ℝ => (Real.exp (-u))^2) =
        (fun u : ℝ => Real.exp ((-2)*u)) := by
      funext u
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [hEq,integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0]
    norm_num
  have hRescale : (fun p : ℝ => Real.log (1/p) *
      (∫ c : ℝ in Ioi (0 : ℝ), (I p c)^2)) =ᶠ[l]
      (fun p : ℝ => ∫ u : ℝ in Ioi (0 : ℝ), (I p (u/Real.log (1/p)))^2) := by
    filter_upwards [hpDomain] with p hp
    have hL : 0 < Real.log (1/p) := Real.log_pos
      ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have h := integral_comp_mul_left_Ioi' (fun c : ℝ => (I p (c/Real.log (1/p)))^2)
      0 hL
    simpa only [mul_zero,smul_eq_mul,mul_div_cancel_left₀ _ hL.ne'] using h
  refine ⟨hOriginalInt,?_⟩
  have hLimit : Tendsto
      (fun p : ℝ => ∫ u : ℝ in Ioi (0 : ℝ), (I p (u/Real.log (1/p)))^2)
      l (nhds ((1 : ℝ)/2)) := by
    simpa only [hExpIntegral] using hOuter
  exact hLimit.congr' hRescale.symm
end Rhone.Diffusion
