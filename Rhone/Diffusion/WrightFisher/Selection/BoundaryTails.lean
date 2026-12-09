/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MeasureIntervals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact endpoint tail constants for the selected Wright measure

Source: durrett2008, 7.17, eq. (7.28), pp. 270–271. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter
open scoped Topology

theorem wrightMeasureSel_lower_tail_asymptotic
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Z : ℝ := ∫ x in (0 : ℝ)..1,
      Real.exp (2 * sigma * x) * Real.rpow x (a - 1) * Real.rpow (1 - x) (b - 1)
    Filter.Tendsto
      (fun eps : ℝ =>
        (wrightMeasureSel sigma a b).real (Set.Icc (0 : ℝ) eps) / Real.rpow eps a)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 / (a * Z))) := by
  intro Z
  have hZeq : Z = ∫ x in (0 : ℝ)..1, wrightDensitySel sigma a b x := by
    simp only [Z, wrightDensitySel, wrightDensity, Real.rpow_eq_pow, mul_assoc]
  have hZ : 0 < Z := by rw [hZeq]; exact integral_wrightDensitySel_pos sigma ha hb
  let g : ℝ → ℝ := fun x => Real.exp (2*sigma*x)*(1-x)^(b-1)
  let F : ℝ → ℝ → ℝ := fun eps u => g (eps*u)*u^(a-1)
  have hgc : ContinuousOn g (Icc (0 : ℝ) (1/2)) := by
    apply ContinuousOn.mul (by fun_prop)
    exact (show ContinuousOn (fun x : ℝ => 1-x) (Icc 0 (1/2)) by fun_prop).rpow_const
      (fun x hx => Or.inl (by linarith [hx.2]))
  have hg0 : ContinuousAt g 0 := by
    apply ContinuousAt.mul (by fun_prop)
    exact (show ContinuousAt (fun x : ℝ => 1-x) 0 by fun_prop).rpow_const
      (Or.inl (by norm_num))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hsmall : ∀ᶠ eps : ℝ in nhdsWithin 0 (Ioi 0), 0 < eps ∧ eps < 1/2 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ eps : ℝ in nhdsWithin 0 (Ioi 0), eps < 1/2 from
        (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono
          nhdsWithin_le_nhds)] with eps he hp
    exact ⟨he, hp⟩
  have hint : IntervalIntegrable (fun u : ℝ => |B| *u^(a-1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).const_mul |B|
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := (0:ℝ)) (b := 1) (μ := volume) (F := F)
    (f := fun u : ℝ => u^(a-1)) (fun u => |B| *u^(a-1))
    (Filter.Eventually.of_forall fun eps => by
      exact (show Measurable (F eps) by unfold F g; fun_prop).aestronglyMeasurable)
    (hsmall.mono fun eps he => Filter.Eventually.of_forall fun u hu => by
      have hu' : 0 < u ∧ u ≤ 1 := by simpa only [uIoc_of_le zero_le_one, mem_Ioc] using hu
      have hm : eps*u ∈ Icc (0:ℝ) (1/2) := by
        constructor
        · exact mul_nonneg he.1.le hu'.1.le
        · nlinarith [he.1, he.2, hu'.1, hu'.2]
      have hpow : 0 ≤ u^(a-1) := Real.rpow_nonneg hu'.1.le _
      calc
        ‖F eps u‖ = ‖g (eps*u)‖ * u^(a-1) := by
          dsimp only [F]
          simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hpow]
        _ ≤ |B| * u^(a-1) := mul_le_mul_of_nonneg_right
          ((hB _ hm).trans (le_abs_self B)) hpow)
    hint
    (Filter.Eventually.of_forall fun u _ => by
      have ht : Tendsto (fun eps : ℝ => eps*u) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        simpa using ((continuous_id.mul_const u).tendsto 0).mono_left nhdsWithin_le_nhds
      have hh := (hg0.tendsto.comp ht).mul_const (u^(a-1))
      simpa [g] using hh)
  have hpower : (∫ u : ℝ in (0:ℝ)..1, u^(a-1)) = 1/a := by
    rw [integral_rpow (Or.inl (by linarith : -1 < a-1))]
    simp [show a-1+1=a by ring, Real.zero_rpow ha.ne']
  rw [hpower] at hlim
  have heq : ∀ᶠ eps : ℝ in nhdsWithin 0 (Ioi 0),
      (wrightMeasureSel sigma a b).real (Icc (0:ℝ) eps) / Real.rpow eps a =
        (∫ u in (0:ℝ)..1, F eps u) / Z := by
    filter_upwards [hsmall] with eps he
    rw [wrightMeasureSel_real_Icc_eq_density sigma ha hb 0 eps (le_refl 0)
      (by linarith) he.1.le]
    change ((∫ x in (0:ℝ)..eps, wrightDensitySel sigma a b x) / Z) /
      Real.rpow eps a = _
    have hscale : (∫ x in (0:ℝ)..eps, wrightDensitySel sigma a b x) =
        eps^a * ∫ u in (0:ℝ)..1, F eps u := by
      have hsub := intervalIntegral.mul_integral_comp_mul_left
        (a := (0:ℝ)) (b := 1) (f := fun x => wrightDensitySel sigma a b x) eps
      simp only [mul_zero, mul_one] at hsub
      rw [← hsub]
      have hf : (∫ u in (0:ℝ)..1, wrightDensitySel sigma a b (eps*u)) =
          eps^(a-1)*(∫ u in (0:ℝ)..1, F eps u) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u hu
        have hu0 : 0 ≤ u := (show u ∈ Icc (0:ℝ) 1 from by
          simpa only [uIcc_of_le zero_le_one] using hu).1
        unfold wrightDensitySel wrightDensity F g
        dsimp only
        rw [Real.mul_rpow he.1.le hu0]
        ring
      rw [hf, ← mul_assoc]
      congr 1
      calc
        eps * eps^(a-1) = eps^(1:ℝ) * eps^(a-1) := by rw [Real.rpow_one]
        _ = eps^(1+(a-1)) := (Real.rpow_add he.1 _ _).symm
        _ = eps^a := by congr 1; ring
    rw [hscale, Real.rpow_eq_pow]
    have hep : eps^a ≠ 0 := (Real.rpow_pos_of_pos he.1 a).ne'
    field_simp
  have hc := hlim.div_const Z
  have ht : (1/a)/Z = 1/(a*Z) := by field_simp
  rw [ht] at hc
  apply hc.congr'
  filter_upwards [heq] with eps he using he.symm

theorem wrightMeasureSel_upper_tail_asymptotic
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Z : ℝ := ∫ x in (0 : ℝ)..1,
      Real.exp (2 * sigma * x) * Real.rpow x (a - 1) * Real.rpow (1 - x) (b - 1)
    Filter.Tendsto
      (fun eps : ℝ =>
        (wrightMeasureSel sigma a b).real (Set.Icc (1 - eps) (1 : ℝ)) / Real.rpow eps b)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (Real.exp (2 * sigma) / (b * Z))) := by
  intro Z
  let Zr : ℝ := ∫ x in (0:ℝ)..1,
    Real.exp (2*(-sigma)*x)*Real.rpow x (b-1)*Real.rpow (1-x) (a-1)
  have hd : ∀ x : ℝ, wrightDensitySel sigma a b (1-x) =
      Real.exp (2*sigma)*wrightDensitySel (-sigma) b a x := by
    intro x
    have he : 2*sigma*(1-x) = 2*sigma + 2*(-sigma)*x := by ring
    simp only [wrightDensitySel, wrightDensity, he, Real.exp_add]
    have hx : 1-(1-x)=x := by ring
    rw [hx]
    ring
  have hZeq : Z = Real.exp (2*sigma)*Zr := by
    have hr := intervalIntegral.integral_comp_sub_left
      (a := (0:ℝ)) (b := 1) (fun x => wrightDensitySel sigma a b x) 1
    simp only [sub_self, sub_zero] at hr
    change Z = _
    have hz : Z = ∫ x in (0:ℝ)..1, wrightDensitySel sigma a b x := by
      simp only [Z, wrightDensitySel, wrightDensity, Real.rpow_eq_pow, mul_assoc]
    rw [hz, ← hr]
    simp_rw [hd]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp only [Zr, wrightDensitySel, wrightDensity, Real.rpow_eq_pow, mul_assoc]
  have hZr : 0 < Zr := by
    have hz : Zr = ∫ x in (0:ℝ)..1, wrightDensitySel (-sigma) b a x := by
      simp only [Zr, wrightDensitySel, wrightDensity, Real.rpow_eq_pow, mul_assoc]
    rw [hz]
    exact integral_wrightDensitySel_pos (-sigma) hb ha
  have heq : ∀ᶠ eps : ℝ in nhdsWithin 0 (Ioi 0),
      (wrightMeasureSel sigma a b).real (Icc (1-eps) (1:ℝ)) / Real.rpow eps b =
      (wrightMeasureSel (-sigma) b a).real (Icc (0:ℝ) eps) / Real.rpow eps b := by
    have he : ∀ᶠ eps : ℝ in nhdsWithin 0 (Ioi 0), eps ≤ 1 :=
      (eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, he] with eps hp hep
    have hp0 : 0 < eps := hp
    have hmass : (wrightMeasureSel sigma a b).real (Icc (1-eps) (1:ℝ)) =
        (wrightMeasureSel (-sigma) b a).real (Icc (0:ℝ) eps) := by
      rw [wrightMeasureSel_real_Icc_eq_density sigma ha hb (1-eps) 1
        (by linarith) (le_refl _) (by linarith),
        wrightMeasureSel_real_Icc_eq_density (-sigma) hb ha 0 eps
          (le_refl _) hep hp.le]
      change (∫ x in (1-eps)..1, wrightDensitySel sigma a b x) / Z =
        (∫ x in (0:ℝ)..eps, wrightDensitySel (-sigma) b a x) / Zr
      have hi := intervalIntegral.integral_comp_sub_left
        (a := (0:ℝ)) (b := eps) (fun x => wrightDensitySel sigma a b x) 1
      simp only [sub_zero] at hi
      rw [← hi]
      simp_rw [hd]
      rw [intervalIntegral.integral_const_mul, hZeq]
      have he0 := (Real.exp_pos (2*sigma)).ne'
      field_simp
    rw [hmass]
  have ht := wrightMeasureSel_lower_tail_asymptotic (-sigma) hb ha
  change Tendsto _ _ (𝓝 (1/(b*Zr))) at ht
  have hc : 1/(b*Zr) = Real.exp (2*sigma)/(b*Z) := by
    rw [hZeq]
    have he0 := (Real.exp_pos (2*sigma)).ne'
    field_simp
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [heq] with eps he using he.symm

end Rhone.Diffusion
