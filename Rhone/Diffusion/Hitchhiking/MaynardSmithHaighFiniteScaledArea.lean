/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityLossArea
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Finite scaled-distance profile area in the rare-founder limit. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter
open scoped Topology

theorem maynardSmithHaigh_finite_scaled_area_rare_founder
    (U : ℝ) (hU : 0 ≤ U) :
    let I : ℝ → ℝ → ℝ := fun p c => ∫ t in (0 : ℝ)..1,
      Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
    Filter.Tendsto
      (fun p : ℝ => Real.log (1 / p) *
        ((1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3) *
          (∫ c in (0 : ℝ)..(U / Real.log (1 / p)), (I p c) ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds ((1 - Real.exp (-2 * U)) / 6)) := by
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
  let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
  have hPLim : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpPositive : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
  have hpSmall : ∀ᶠ p : ℝ in l, p < 1/2 := hPLim.eventually (gt_mem_nhds (by norm_num))
  have hpDomain : ∀ᶠ p : ℝ in l, p ∈ Ioo (0 : ℝ) (1/2) := hpPositive.and hpSmall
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
      (volume.restrict (Ioc (0 : ℝ) U)) := by
    filter_upwards [hpDomain] with p hp
    have hL : 0 < Real.log (1/p) := Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have hC : 0 ≤ U/Real.log (1/p) := div_nonneg hU hL.le
    have hInt : IntervalIntegrable (fun c : ℝ => (I p c)^2) volume 0 (U/Real.log (1/p)) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hC).mpr
      exact (maynardSmithHaigh_diversity_loss_area_rare_founder.1 p hp).mono_set
        (fun c hc => hc.1)
    have hScaled : IntervalIntegrable (fun u : ℝ => (I p (u/Real.log (1/p)))^2)
        volume 0 U := by
      have h := hInt.comp_mul_left (c := (Real.log (1/p))⁻¹)
      rw [zero_div,div_inv_eq_mul,div_mul_cancel₀ U hL.ne'] at h
      simpa only [div_eq_mul_inv,mul_comm] using h
    exact hScaled.aestronglyMeasurable
  have hOuterBound : ∀ᶠ p : ℝ in l, ∀ᵐ u : ℝ ∂volume.restrict (Ioc (0 : ℝ) U),
      ‖(I p (u/Real.log (1/p)))^2‖ ≤ 1 := by
    filter_upwards [hpDomain] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨h0,h1,_⟩ := hProperties p hp u hu.1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h0 h1
  have hOuterPointwise : ∀ᵐ u : ℝ ∂volume.restrict (Ioc (0 : ℝ) U),
      Tendsto (fun p : ℝ => (I p (u/Real.log (1/p)))^2) l
        (nhds ((Real.exp (-u))^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hInnerLimit u hu.1).pow 2
  have hOuter := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    hOuterMeas hOuterBound (integrable_const (1 : ℝ)) hOuterPointwise
  have hExpValue : (∫ u in (0 : ℝ)..U, (Real.exp (-u))^2) =
      (1-Real.exp (-2*U))/2 := by
    have hEq : (fun u : ℝ => (Real.exp (-u))^2) =
        (fun u : ℝ => Real.exp ((-2)*u)) := by
      funext u
      rw [pow_two,← Real.exp_add]
      congr 1
      ring_nf
    rw [hEq,intervalIntegral.integral_comp_mul_left Real.exp (by norm_num),
      integral_exp]
    simp only [mul_zero,Real.exp_zero,smul_eq_mul]
    ring_nf
  have hExpSet : (∫ u in Ioc (0 : ℝ) U, (Real.exp (-u))^2) =
      (1-Real.exp (-2*U))/2 := by
    rw [← intervalIntegral.integral_of_le hU,hExpValue]
  rw [hExpSet] at hOuter
  let D : ℝ → ℝ := fun p => (1 : ℝ)/3-2*p^2+(4/3 : ℝ)*p^3
  have hD : Tendsto D l (nhds ((1 : ℝ)/3)) := by
    convert (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hPLim.pow 2))).add
      (tendsto_const_nhds.mul (hPLim.pow 3)) using 1
    norm_num [D]
  have hRescale : (fun p : ℝ => Real.log (1/p)*D p*
      (∫ c in (0 : ℝ)..(U/Real.log (1/p)), (I p c)^2)) =ᶠ[l]
      (fun p : ℝ => D p*(∫ u in Ioc (0 : ℝ) U, (I p (u/Real.log (1/p)))^2)) := by
    filter_upwards [hpDomain] with p hp
    have hL : 0 < Real.log (1/p) := Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := U)
      (fun c : ℝ => (I p c)^2) hL.ne'
    rw [zero_div,smul_eq_mul] at h
    rw [← intervalIntegral.integral_of_le hU,h]
    ring_nf
  have h := (hD.mul hOuter).congr' hRescale.symm
  convert h using 1
  ring_nf

end Rhone.Diffusion
