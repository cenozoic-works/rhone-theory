/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MeanAbsorptionTime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Fixed-positive-start absorption means vanish under strong selection -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

theorem wrightFisher_firstBoundaryTime_mean_tendsto_zero_of_strong_selection
    (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (P : ℝ → Measure C(ℝ≥0, ℝ))
    (hP : ∀ sigma : ℝ, 1 ≤ sigma →
      IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x (P sigma)) :
    (∀ sigma : ℝ, 1 ≤ sigma →
      Integrable (fun w => (wfFirstBoundaryTime w).toReal) (P sigma)) ∧
      Filter.Tendsto
        (fun sigma : ℝ => ∫ w, (wfFirstBoundaryTime w).toReal ∂P sigma)
        Filter.atTop (nhds (0 : ℝ)) := by
  classical
  let K : ℝ → ℝ → ℝ := fun s y =>
    (2 * kimuraFixationFn s (min x y) * (1 - kimuraFixationFn s (max x y))) /
      (y * (1 - y) * deriv (kimuraFixationFn s) y)
  have hfinite (s : ℝ) (hs : 1 ≤ s) :
      (∫⁻ w, wfFirstBoundaryTime w ∂P s) ≠ ⊤ := by
    rw [(hP s hs).lintegral_firstBoundaryTime_eq_green]
    exact ENNReal.ofReal_ne_top
  have hint (s : ℝ) (hs : 1 ≤ s) :
      Integrable (fun w => (wfFirstBoundaryTime w).toReal) (P s) :=
    integrable_toReal_of_lintegral_ne_top measurable_wfFirstBoundaryTime.aemeasurable
      (hfinite s hs)
  have hmean (s : ℝ) (hs : 1 ≤ s) :
      (∫ w, (wfFirstBoundaryTime w).toReal ∂P s) = max (∫ y in (0 : ℝ)..1, K s y) 0 := by
    rw [integral_toReal measurable_wfFirstBoundaryTime.aemeasurable
      (ae_lt_top measurable_wfFirstBoundaryTime (hfinite s hs)),
      (hP s hs).lintegral_firstBoundaryTime_eq_green, ENNReal.toReal_ofReal']
  refine ⟨hint, ?_⟩
  have hKm (s : ℝ) : Measurable (K s) := by
    let h : ℝ → ℝ := kimuraFixationFn s
    have hc : ContDiff ℝ 2 h := (kimuraFixationFn_geometry s).1
    have hdc : Continuous (deriv h) := by
      have hd : ContDiff ℝ 1 (deriv h) :=
        (contDiff_succ_iff_deriv (n := 1)).mp
          (show ContDiff ℝ (1 + 1) h from hc) |>.2.2
      exact hd.continuous
    dsimp only [K]
    exact ((measurable_const.mul (hc.continuous.measurable.comp
      (measurable_const.min measurable_id))).mul
        (measurable_const.sub (hc.continuous.measurable.comp
          (measurable_const.max measurable_id)))).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable)
  have hinterval (s : ℝ) : (∫ y in (0 : ℝ)..1, K s y) =
      ∫ y in Ioo (0 : ℝ) 1, K s y := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hlim : Tendsto (fun s : ℝ => ∫ y in (0 : ℝ)..1, K s y) atTop (𝓝 0) := by
    by_cases hx1 : x = 1
    · have he (s : ℝ) : (∫ y in (0 : ℝ)..1, K s y) = 0 := by
        rw [hinterval]
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        dsimp only [K]
        rw [hx1, max_eq_left hy.2.le, kimuraFixationFn_one]
        simp
      simp only [he]
      exact tendsto_const_nhds
    have hx1' : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    let D : ℝ → ℝ := fun s => 1 - Real.exp (-(2 * s))
    let d0 : ℝ := 1 - Real.exp (-2)
    have hd0 : 0 < d0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hD (s : ℝ) (hs : 1 ≤ s) : d0 ≤ D s := by
      have he : Real.exp (-(2 * s)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      exact sub_le_sub_left he 1
    have hDp (s : ℝ) (hs : 1 ≤ s) : 0 < D s := hd0.trans_le (hD s hs)
    have hcut (v : ℝ) (hv : 0 ≤ v) :
        0 ≤ 1 - Real.exp (-v) ∧ 1 - Real.exp (-v) ≤ 1 ∧ 1 - Real.exp (-v) ≤ v := by
      refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)), ?_, ?_⟩
      · linarith [Real.exp_pos (-v)]
      · linarith [Real.add_one_le_exp (-v)]
    have hκ (s : ℝ) (hs : 1 ≤ s) (y : ℝ) :
        kimuraFixationFn s y = (1 - Real.exp (-(2 * s * y))) / D s := by
      rw [kimuraFixationFn_of_ne (ne_of_gt (lt_of_lt_of_le zero_lt_one hs))]
      rfl
    have hderiv (s : ℝ) (hs : 1 ≤ s) (y : ℝ) :
        deriv (kimuraFixationFn s) y = 2 * s * Real.exp (-(2 * s * y)) / D s := by
      rw [kimuraFixationFn_of_ne (ne_of_gt (lt_of_lt_of_le zero_lt_one hs))]
      have h1 : HasDerivAt (fun t : ℝ => -(2 * s * t)) (-(2 * s)) y := by
        simpa using ((hasDerivAt_id y).const_mul (2 * s)).fun_neg
      have h2 := (h1.exp).const_sub 1
      have h3 := h2.div_const (1 - Real.exp (-(2 * s)))
      have he : (-(Real.exp (-(2 * s * y)) * -(2 * s))) /
          (1 - Real.exp (-(2 * s))) =
          2 * s * Real.exp (-(2 * s * y)) / (1 - Real.exp (-(2 * s))) := by ring
      rw [he] at h3
      exact h3.deriv
    have hKexp (s : ℝ) (hs : 1 ≤ s) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
        K s y =
          2 * (1 - Real.exp (-(2 * s * min x y))) *
            (Real.exp (-(2 * s * max x y)) - Real.exp (-(2 * s))) /
          (D s * (2 * s) * y * (1 - y) * Real.exp (-(2 * s * y))) := by
      dsimp only [K]
      rw [hκ s hs, hκ s hs, hderiv s hs]
      have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs
      have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
      field_simp [(hDp s hs).ne', hsp.ne', hy.1.ne', hy1.ne', Real.exp_ne_zero]
      dsimp only [D]
      ring
    have hpiece (s : ℝ) (hs : 1 ≤ s) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
        K s y = if y ≤ x then
          2 * (1 - Real.exp (-(2 * s * y))) * Real.exp (-(2 * s * (x - y))) *
            (1 - Real.exp (-(2 * s * (1 - x)))) / (D s * (2 * s) * y * (1 - y))
        else 2 * (1 - Real.exp (-(2 * s * x))) *
          (1 - Real.exp (-(2 * s * (1 - y)))) / (D s * (2 * s) * y * (1 - y)) := by
      rw [hKexp s hs y hy]
      have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs
      have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
      by_cases hyx : y ≤ x
      · rw [ite_eq_left hyx, min_eq_right hyx, max_eq_left hyx]
        have he1 : Real.exp (-(2 * s * x)) =
            Real.exp (-(2 * s * y)) * Real.exp (-(2 * s * (x - y))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have he2 : Real.exp (-(2 * s)) =
            Real.exp (-(2 * s * x)) * Real.exp (-(2 * s * (1 - x))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he2, he1]
        field_simp [(hDp s hs).ne', hsp.ne', hy.1.ne', hy1.ne', Real.exp_ne_zero]
      · have hxy : x ≤ y := (lt_of_not_ge hyx).le
        rw [ite_eq_right hyx, min_eq_left hxy, max_eq_right hxy]
        have he : Real.exp (-(2 * s)) =
            Real.exp (-(2 * s * y)) * Real.exp (-(2 * s * (1 - y))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he]
        field_simp [(hDp s hs).ne', hsp.ne', hy.1.ne', hy1.ne', Real.exp_ne_zero]
    let B : ℝ := max (2 / (d0 * (1 - x))) (2 / (d0 * x))
    have hbounds (s : ℝ) (hs : 1 ≤ s) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
        0 ≤ K s y ∧ K s y ≤ B ∧ K s y ≤ (1 / (d0 * y * (1 - y))) / s := by
      have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs
      have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
      have hy0 : 0 < y := hy.1
      have hx0 : 0 < x := hx.1
      have hdsp : 0 < D s := hDp s hs
      have hden : 0 < D s * (2 * s) * y * (1 - y) := by positivity
      have hsmall (N : ℝ) (hN : N ≤ 2) :
          N / (D s * (2 * s) * y * (1 - y)) ≤ (1 / (d0 * y * (1 - y))) / s := by
        calc
          _ ≤ 2 / (D s * (2 * s) * y * (1 - y)) := div_le_div_of_nonneg_right hN hden.le
          _ ≤ 2 / (d0 * (2 * s) * y * (1 - y)) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD s hs)
                (by positivity)) hy.1.le) hy1.le
          _ = _ := by field_simp [hd0.ne', hsp.ne', hy.1.ne', hy1.ne']
      rw [hpiece s hs y hy]
      by_cases hyx : y ≤ x
      · rw [ite_eq_left hyx]
        obtain ⟨hA0, hA1, hAy⟩ := hcut (2 * s * y) (by positivity)
        obtain ⟨hC0, hC1, _⟩ := hcut (2 * s * (1 - x)) (by positivity)
        have hdiff : 0 ≤ x - y := sub_nonneg.mpr hyx
        have hE0 := (Real.exp_pos (-(2 * s * (x - y)))).le
        have hE1 : Real.exp (-(2 * s * (x - y))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hn0 : 0 ≤ 2 * (1 - Real.exp (-(2 * s * y))) *
            Real.exp (-(2 * s * (x - y))) * (1 - Real.exp (-(2 * s * (1 - x)))) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA0) hE0) hC0
        have hn2 : 2 * (1 - Real.exp (-(2 * s * y))) *
            Real.exp (-(2 * s * (x - y))) * (1 - Real.exp (-(2 * s * (1 - x)))) ≤ 2 := by
          calc
            _ ≤ (2 : ℝ) * 1 * 1 * 1 := by gcongr
            _ = 2 := by ring
        have hny : 2 * (1 - Real.exp (-(2 * s * y))) *
            Real.exp (-(2 * s * (x - y))) * (1 - Real.exp (-(2 * s * (1 - x)))) ≤
              2 * (2 * s * y) := by
          calc
            _ ≤ 2 * (2 * s * y) * 1 * 1 := by gcongr
            _ = _ := by ring
        refine ⟨div_nonneg hn0 hden.le, ?_, hsmall _ hn2⟩
        calc
          _ ≤ 2 / (D s * (1 - y)) := by
            apply (div_le_iff₀ hden).mpr
            calc
              _ ≤ 2 * (2 * s * y) := hny
              _ = _ := by field_simp [(hDp s hs).ne', hy1.ne']
          _ ≤ 2 / (d0 * (1 - x)) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul (hD s hs) (sub_le_sub_left hyx 1) hx1'.le (hDp s hs).le
          _ ≤ B := le_max_left _ _
      · rw [ite_eq_right hyx]
        have hxy : x ≤ y := (lt_of_not_ge hyx).le
        obtain ⟨hA0, hA1, _⟩ := hcut (2 * s * x) (by positivity)
        obtain ⟨hC0, hC1, hCy⟩ := hcut (2 * s * (1 - y)) (by positivity)
        have hn0 : 0 ≤ 2 * (1 - Real.exp (-(2 * s * x))) *
            (1 - Real.exp (-(2 * s * (1 - y)))) :=
          mul_nonneg (mul_nonneg (by norm_num) hA0) hC0
        have hn2 : 2 * (1 - Real.exp (-(2 * s * x))) *
            (1 - Real.exp (-(2 * s * (1 - y)))) ≤ 2 := by
          calc
            _ ≤ (2 : ℝ) * 1 * 1 := by gcongr
            _ = 2 := by ring
        have hny : 2 * (1 - Real.exp (-(2 * s * x))) *
            (1 - Real.exp (-(2 * s * (1 - y)))) ≤ 2 * (2 * s * (1 - y)) := by
          calc
            _ ≤ 2 * 1 * (2 * s * (1 - y)) := by gcongr
            _ = _ := by ring
        refine ⟨div_nonneg hn0 hden.le, ?_, hsmall _ hn2⟩
        calc
          _ ≤ 2 / (D s * y) := by
            apply (div_le_iff₀ hden).mpr
            calc
              _ ≤ 2 * (2 * s * (1 - y)) := hny
              _ = _ := by field_simp [(hDp s hs).ne', hy.1.ne']
          _ ≤ 2 / (d0 * x) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul (hD s hs) hxy hx.1.le (hDp s hs).le
          _ ≤ B := le_max_right _ _
    have hpoint (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
        Tendsto (fun s : ℝ => K s y) atTop (𝓝 0) := by
      have hh : Tendsto (fun s : ℝ => (1 / (d0 * y * (1 - y))) / s) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
          tendsto_inv_atTop_zero.const_mul (1 / (d0 * y * (1 - y)))
      exact squeeze_zero'
        ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => (hbounds s hs y hy).1)
        ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => (hbounds s hs y hy).2.2) hh
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (fun _ => B)
      (Eventually.of_forall fun s => (hKm s).aestronglyMeasurable.restrict)
      ((eventually_ge_atTop (1 : ℝ)).mono fun s hs => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hbounds s hs y hy).1]
        exact (hbounds s hs y hy).2.1)
      (integrable_const B) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact hpoint y hy)
    simpa only [← hinterval, integral_zero] using hdct
  have hl : Tendsto (fun s : ℝ => max (∫ y in (0 : ℝ)..1, K s y) 0) atTop (𝓝 0) := by
    simpa only [max_self] using hlim.max (tendsto_const_nhds (x := (0 : ℝ)))
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (hmean s hs).symm

end Rhone.Diffusion
