/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.StrongSelectionAbsorptionMean

/-! # Green lifetime control along a concrete rare-founder selection scaling. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

theorem wrightFisher_green_halfClock_rare_founder_power_bound :
    let s : ℝ → ℝ := fun p => (p ^ 64)⁻¹ / 2
    let L : ℝ → ℝ := fun p =>
      max (∫ z in (0 : ℝ)..1,
        (2 * kimuraFixationFn (s p) (min p z) *
          (1 - kimuraFixationFn (s p) (max p z))) /
          (z * (1 - z) * deriv (kimuraFixationFn (s p)) z)) 0 / 2
    (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      0 ≤ L p ∧ L p ≤ (2 * p + p ^ 60) / (1 - Real.exp (-2))) ∧
      Filter.Tendsto L (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
  intro sig L
  have hBound (x : ℝ) (hp : x ∈ Ioo (0 : ℝ) (1/2)) :
      0 ≤ L x ∧ L x ≤ (2*x+x^60)/(1-Real.exp (-2)) := by
    have hx0 : 0 < x := hp.1
    have hx : x ∈ Ioc (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hx1' : 0 < 1-x := by linarith [hp.2]
    let K : ℝ → ℝ → ℝ := fun s y =>
      (2*kimuraFixationFn s (min x y)*(1-kimuraFixationFn s (max x y))) /
        (y*(1-y)*deriv (kimuraFixationFn s) y)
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
    let a : ℝ := x^2
    let b : ℝ := 1-a
    let S : ℝ := sig x
    let V : ℝ := 1/(d0*S*x^4)
    have ha : 0 < a := sq_pos_of_pos hp.1
    have hal : a < 1/2 := by dsimp [a]; nlinarith [hp.1, hp.2]
    have hab : a ≤ b := by dsimp [b]; linarith
    have hb0 : 0 ≤ b := ha.le.trans hab
    have hb1 : b < 1 := by dsimp [b]; linarith
    have hpow : x^64 ≤ x := by
      have hh : x^63 ≤ 1 := pow_le_one₀ hp.1.le hx.2
      simpa only [pow_succ, one_mul] using mul_le_mul_of_nonneg_right hh hp.1.le
    have hS : 1 ≤ S := by
      dsimp only [S, sig]
      rw [inv_eq_one_div, div_div]
      apply (le_div_iff₀ (by positivity : 0 < x^64*2)).mpr
      nlinarith [hpow, hp.2]
    have hSp : 0 < S := zero_lt_one.trans_le hS
    have hB : B = 2/(d0*x) := by
      apply max_eq_right
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [hp.2, hd0]
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hV0 : 0 ≤ V := by dsimp [V]; positivity
    have hInt : IntervalIntegrable (K S) volume 0 1 := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      apply (integrable_const B).mono' (hKm S).aestronglyMeasurable.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hbounds S hS y hy).1]
      exact (hbounds S hS y hy).2.1
    have hSub (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
        IntervalIntegrable (K S) volume u v := by
      apply hInt.mono_set
      rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
      exact fun y hy => ⟨hu.trans hy.1, hy.2.trans hv⟩
    have h0a := hSub 0 a le_rfl ha.le (by linarith)
    have habi := hSub a b ha.le hab hb1.le
    have hb1i := hSub b 1 hb0 hb1.le le_rfl
    have h0b := hSub 0 b le_rfl hb0 hb1.le
    have hLeft : (∫ y in (0 : ℝ)..a, K S y) ≤ a*B := by
      have h := intervalIntegral.integral_mono_on_of_le_Ioo ha.le h0a
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 a)
        (fun y hy => (hbounds S hS y ⟨hy.1, lt_of_lt_of_le hy.2 (by linarith)⟩).2.1)
      simpa using h
    have hRight : (∫ y in b..(1 : ℝ), K S y) ≤ a*B := by
      have h := intervalIntegral.integral_mono_on_of_le_Ioo hb1.le hb1i
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume b 1)
        (fun y hy => (hbounds S hS y ⟨lt_of_le_of_lt hb0 hy.1, hy.2⟩).2.1)
      simpa [b] using h
    have hInner (y : ℝ) (hy : y ∈ Ioo a b) : K S y ≤ V := by
      have hy0 : 0 < y := ha.trans hy.1
      have hy1 : y < 1 := hy.2.trans hb1
      have hProd : x^4 ≤ y*(1-y) := by
        have hya : x^2 ≤ y := hy.1.le
        have hyb : x^2 ≤ 1-y := by dsimp [b,a] at hy; linarith [hy.2]
        have h := mul_le_mul hya hyb (sq_nonneg x) hy0.le
        nlinarith [h]
      apply (hbounds S hS y ⟨hy0, hy1⟩).2.2.trans
      rw [div_div]
      apply one_div_le_one_div_of_le (by dsimp [V] at *; positivity)
      have h := mul_le_mul_of_nonneg_left hProd (mul_nonneg hd0.le hSp.le)
      nlinarith
    have hMiddle : (∫ y in a..b, K S y) ≤ V := by
      have h := intervalIntegral.integral_mono_on_of_le_Ioo hab habi
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => V) volume a b)
        hInner
      have hw : b-a ≤ 1 := by dsimp [b]; linarith
      calc
        (∫ y in a..b, K S y) ≤ (b-a)*V := by simpa using h
        _ ≤ V := by nlinarith
    have hSplit : (∫ y in (0 : ℝ)..1, K S y) =
        (∫ y in (0 : ℝ)..a, K S y) + (∫ y in a..b, K S y) +
          (∫ y in b..(1 : ℝ), K S y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals h0b hb1i,
        ← intervalIntegral.integral_add_adjacent_intervals h0a habi]
    have hIntegral : (∫ y in (0 : ℝ)..1, K S y) ≤ 2*a*B+V := by
      rw [hSplit]
      linarith
    have hAlgebra : (2*a*B+V)/2 = (2*x+x^60)/d0 := by
      rw [hB]
      dsimp [a,V,S,sig]
      field_simp [hx0.ne', hd0.ne']
    refine ⟨div_nonneg (le_max_right _ _) (by norm_num), ?_⟩
    change max (∫ y in (0 : ℝ)..1, K S y) 0 / 2 ≤ (2*x+x^60)/d0
    rw [← hAlgebra]
    exact div_le_div_of_nonneg_right
      (max_le hIntegral (by positivity)) (by norm_num)
  refine ⟨hBound, ?_⟩
  let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
  have hP : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hUpper : Tendsto (fun p : ℝ => (2*p+p^60)/(1-Real.exp (-2))) l (nhds 0) := by
    simpa using ((hP.const_mul 2).add (hP.pow 60)).div_const (1-Real.exp (-2))
  have hDom : ∀ᶠ p : ℝ in l, p ∈ Ioo (0 : ℝ) (1/2) := by
    have hp0 : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
    have hpSmall : ∀ᶠ p : ℝ in l, p < 1/2 := hP.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hp0, hpSmall] with p hp0 hp1
    exact ⟨hp0,hp1⟩
  exact squeeze_zero' (hDom.mono fun p hp => (hBound p hp).1)
    (hDom.mono fun p hp => (hBound p hp).2) hUpper

end Rhone.Diffusion
