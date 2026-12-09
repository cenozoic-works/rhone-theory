/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.StrongSelectionSampleEntrance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# All-sample logarithmic occupation entrance asymptotic -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem intervalIntegral_one_sub_exp_neg_mul_div_bounds
    (a : ℝ) (ha : 1 ≤ a) :
    IntervalIntegrable (fun t : ℝ => (1 - Real.exp (-a * t)) / t) volume 0 1 ∧
      Real.log a - Real.exp (-1) ≤
        (∫ t in (0 : ℝ)..1, (1 - Real.exp (-a * t)) / t) ∧
      (∫ t in (0 : ℝ)..1, (1 - Real.exp (-a * t)) / t) ≤ Real.log a + 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let f : ℝ → ℝ := fun t => (1 - Real.exp (-a * t)) / t
  have hfm : Measurable f :=
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).div measurable_id
  have hfb (t : ℝ) (ht : 0 < t) : f t ∈ Icc (0 : ℝ) a := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (by nlinarith))) ht.le
    · apply (div_le_iff₀ ht).2
      have he := Real.add_one_le_exp (-a * t)
      nlinarith
  have hfn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
    by_cases hz : t = 0
    · simp [f, hz]
    · exact (hfb t (lt_of_le_of_ne ht (Ne.symm hz))).1
  have hi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    apply Integrable.mono' (integrable_const a) hfm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb t ht.1).1]
    exact (hfb t ht.1).2
  let d : ℝ := 1 / a
  have hd0 : 0 < d := one_div_pos.mpr ha0
  have hd1 : d ≤ 1 := by dsimp only [d]; exact (div_le_one ha0).mpr ha
  have had : a * d = 1 := by dsimp only [d]; field_simp
  have his : IntervalIntegrable f volume 0 d := hi.mono_set (by
    rw [uIcc_of_le hd0.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hd1)
  have hil : IntervalIntegrable f volume d 1 := hi.mono_set (by
    rw [uIcc_of_le hd1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hd0.le le_rfl)
  have hsmall0 : 0 ≤ ∫ t in (0 : ℝ)..d, f t :=
    intervalIntegral.integral_nonneg hd0.le (fun t ht => hfn t ht.1)
  have hsmall1 : (∫ t in (0 : ℝ)..d, f t) ≤ 1 := by
    have ht := intervalIntegral.integral_mono_on_of_le_Ioo hd0.le his
      (intervalIntegrable_const (c := a)) (fun t ht => (hfb t ht.1).2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm d a, had]
      using ht
  have hnz : ∀ t ∈ Icc d 1, t ≠ 0 := fun t ht => (hd0.trans_le ht.1).ne'
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) volume d 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hd1 (continuousOn_const.div continuousOn_id hnz)
  have htail : IntervalIntegrable (fun t : ℝ => Real.exp (-a * t) / t) volume d 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hd1
      ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * t))).continuousOn.div
        continuousOn_id hnz)
  have hscal : IntervalIntegrable (fun t : ℝ => a * Real.exp (-a * t)) volume d 1 :=
    (by fun_prop : Continuous _).intervalIntegrable d 1
  have htail0 : 0 ≤ ∫ t in d..(1 : ℝ), Real.exp (-a * t) / t :=
    intervalIntegral.integral_nonneg hd1 (fun t ht =>
      div_nonneg (Real.exp_pos _).le (hd0.le.trans ht.1))
  have htail1 : (∫ t in d..(1 : ℝ), Real.exp (-a * t) / t) ≤ Real.exp (-1) := by
    have hle := intervalIntegral.integral_mono_on hd1 htail hscal (fun t ht => by
      have ht0 : 0 < t := hd0.trans_le ht.1
      have hat : 1 ≤ a * t := by
        have h := mul_le_mul_of_nonneg_left ht.1 ha0.le
        rwa [had] at h
      apply (div_le_iff₀ ht0).2
      convert mul_le_mul_of_nonneg_left hat (Real.exp_pos (-a * t)).le using 1 <;> ring)
    have hderiv (t : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-a * x))
        (a * Real.exp (-a * t)) t := by
      have hl : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      convert hl.exp.neg using 1
      ring_nf
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) hscal
    have hnegd : -a * d = -1 := by nlinarith [had]
    have hint' : (∫ t in d..(1 : ℝ), a * Real.exp (-a * t)) =
        Real.exp (-1) - Real.exp (-a) := by
      simpa only [mul_one, hnegd, neg_sub_neg] using hint
    rw [hint'] at hle
    linarith [Real.exp_pos (-a)]
  have hlarge : (∫ t in d..(1 : ℝ), f t) =
      Real.log a - (∫ t in d..(1 : ℝ), Real.exp (-a * t) / t) := by
    calc
      _ = ∫ t in d..(1 : ℝ), (1 / t - Real.exp (-a * t) / t) :=
        intervalIntegral.integral_congr (fun t _ => by dsimp only [f]; ring)
      _ = (∫ t in d..(1 : ℝ), 1 / t) -
          (∫ t in d..(1 : ℝ), Real.exp (-a * t) / t) :=
        intervalIntegral.integral_sub hinv htail
      _ = _ := by
        rw [integral_one_div_of_pos hd0 zero_lt_one]
        simp only [d, one_div_one_div]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals his hil
  exact ⟨hi, by linarith, by linarith⟩

theorem kimura_allSampleEntrance_scaled_log_error_bound
    (n : ℕ) (hn : 1 ≤ n) (sigma : ℝ) (hsigma : 1 ≤ sigma) :
    IntervalIntegrable
      (fun y : ℝ => kimuraOccupationEntranceDensity sigma y * y ^ n) volume 0 1 ∧
      |(1 - Real.exp (-2 * sigma)) *
          (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
        Real.log (2 * sigma)| ≤ (n : ℝ) := by
  classical
  let a : ℝ := 2 * sigma
  let f : ℝ → ℝ := fun t => (1 - Real.exp (-a * t)) / t
  let R : ℝ → ℝ := fun t => f t * (1 - (1 - t) ^ (n - 1))
  have ha : 1 ≤ a := by dsimp only [a]; linarith
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  obtain ⟨hfi, hJlo, hJhi⟩ := intervalIntegral_one_sub_exp_neg_mul_div_bounds a ha
  have hRi : IntervalIntegrable R volume 0 1 :=
    hfi.mul_continuousOn (by fun_prop : Continuous _).continuousOn
  have hKi : IntervalIntegrable (fun t => f t * (1 - t) ^ (n - 1)) volume 0 1 :=
    hfi.mul_continuousOn (by fun_prop : Continuous _).continuousOn
  have hbern (m : ℕ) : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ 1 - (1 - t) ^ m ∧ 1 - (1 - t) ^ m ≤ (m : ℝ) * t := by
    induction m with
    | zero => intro t ht; simp
    | succ m ih =>
      intro t ht
      have hi := ih t ht
      simp only [pow_succ, Nat.cast_succ]
      constructor
      · nlinarith [mul_nonneg ht.1 (pow_nonneg (sub_nonneg.mpr ht.2) m)]
      · nlinarith [mul_nonneg ht.1 hi.1]
  have hfn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
    exact div_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith))) ht
  have hR0 : 0 ≤ ∫ t in (0 : ℝ)..1, R t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t ht =>
      mul_nonneg (hfn t ht.1) (hbern (n - 1) t ht).1)
  have hR1 : (∫ t in (0 : ℝ)..1, R t) ≤ ((n - 1 : ℕ) : ℝ) := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hRi
      (intervalIntegrable_const (c := ((n - 1 : ℕ) : ℝ))) (fun t ht => by
        have hb := hbern (n - 1) t ⟨ht.1.le, ht.2.le⟩
        dsimp only [R, f]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ ht.1).2
        calc
          _ ≤ 1 * (1 - (1 - t) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-a * t)]) hb.1
          _ ≤ _ := by simpa only [one_mul] using hb.2)
    simpa only [intervalIntegral.integral_const, sub_zero, one_mul, smul_eq_mul] using hmono
  have hK : (∫ t in (0 : ℝ)..1, f t * (1 - t) ^ (n - 1)) =
      (∫ t in (0 : ℝ)..1, f t) - (∫ t in (0 : ℝ)..1, R t) := by
    rw [← intervalIntegral.integral_sub hfi hRi]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [R]
    ring
  obtain ⟨_, _, hpoly⟩ := wrightFisher_selected_polynomial_occupation_entrance_exists sigma
  have hp0 : (X ^ n : Polynomial ℝ).eval 0 = 0 := by simp [show n ≠ 0 by omega]
  have hI : IntervalIntegrable
      (fun y : ℝ => kimuraOccupationEntranceDensity sigma y * y ^ n) volume 0 1 := by
    simpa only [kimuraOccupationEntranceDensity, Polynomial.eval_pow, Polynomial.eval_X]
      using (hpoly (X ^ n) hp0).1
  have hs0 : 0 < sigma := lt_of_lt_of_le zero_lt_one hsigma
  have hD : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hform (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      kimuraOccupationEntranceDensity sigma y =
        (1 - Real.exp (-a * (1 - y))) / ((1 - Real.exp (-a)) * y * (1 - y)) := by
    have hf := kimura_occupation_entrance_density_eq sigma y hy
    change kimuraOccupationEntranceDensity sigma y = _ at hf
    rw [ite_eq_right hs0.ne'] at hf
    simpa only [a, neg_mul] using hf
  have hpoint (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (1 - Real.exp (-a)) * (kimuraOccupationEntranceDensity sigma y * y ^ n) =
        f (1 - y) * y ^ (n - 1) := by
    have hp : y ^ n = y ^ (n - 1) * y := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [hform y hy, hp]
    dsimp only [f]
    field_simp [hD.ne', hy.1.ne', (sub_pos.mpr hy.2).ne']
  have hIrel : (1 - Real.exp (-a)) *
      (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) =
        ∫ t in (0 : ℝ)..1, f t * (1 - t) ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ y in (0 : ℝ)..1, f (1 - y) * y ^ (n - 1) :=
        intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun y hy => hpoint y hy)
      _ = _ := by
        have ht := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ => f t * (1 - t) ^ (n - 1)) (a := 0) (b := 1) 1
        simpa only [sub_self, sub_zero, sub_sub_cancel] using ht
  have hm : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  have he : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  refine ⟨hI, ?_⟩
  have hbound : |(1 - Real.exp (-a)) *
      (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
        Real.log a| ≤ (n : ℝ) := by
    rw [hIrel, hK]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [a, neg_mul] using hbound

theorem kimura_allSampleEntrance_div_log_tendsto_one
    (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun sigma : ℝ =>
        (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) /
          Real.log sigma)
      Filter.atTop (nhds (1 : ℝ)) := by
  let I : ℝ → ℝ := fun sigma =>
    ∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n
  let d : ℝ → ℝ := fun sigma => 1 - Real.exp (-2 * sigma)
  let E : ℝ → ℝ := fun sigma => d sigma * I sigma - Real.log (2 * sigma)
  have hb : ∀ᶠ sigma : ℝ in atTop, |E sigma| ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
    exact (kimura_allSampleEntrance_scaled_log_error_bound n hn sigma hs).2
  have hlo : ∀ᶠ sigma : ℝ in atTop, -(n : ℝ) ≤ E sigma :=
    hb.mono (fun _ h => (abs_le.mp h).1)
  have hhi : ∀ᶠ sigma : ℝ in atTop, E sigma ≤ (n : ℝ) :=
    hb.mono (fun _ h => (abs_le.mp h).2)
  have hE : Tendsto (fun sigma : ℝ => E sigma / Real.log sigma) atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero hlo hhi Real.tendsto_log_atTop
  have hc : Tendsto (fun sigma : ℝ => Real.log 2 / Real.log sigma) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlog : Tendsto (fun sigma : ℝ => Real.log (2 * sigma) / Real.log sigma)
      atTop (nhds 1) := by
    have ht : Tendsto (fun sigma : ℝ => Real.log 2 / Real.log sigma + 1)
        atTop (nhds 1) := by simpa only [zero_add] using hc.add_const 1
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with sigma hs
    have hs0 : 0 < sigma := lt_trans zero_lt_one hs
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hs0.ne', add_div,
      div_self (Real.log_pos hs).ne']
  have hscaled : Tendsto (fun sigma : ℝ => d sigma * I sigma / Real.log sigma)
      atTop (nhds 1) := by
    have ht : Tendsto (fun sigma : ℝ =>
        E sigma / Real.log sigma + Real.log (2 * sigma) / Real.log sigma)
        atTop (nhds 1) := by simpa only [zero_add] using hE.add hlog
    apply ht.congr'
    exact Eventually.of_forall fun sigma => by dsimp only [E]; ring
  have hlin : Tendsto (fun sigma : ℝ => -2 * sigma) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have hd : Tendsto d atTop (nhds 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp hlin)
    simpa only [d, Function.comp_def, sub_zero] using ht
  have hratio : Tendsto (fun sigma : ℝ => (d sigma * I sigma / Real.log sigma) / d sigma)
      atTop (nhds 1) := by
    simpa only [div_one, Pi.div_apply] using! hscaled.div hd (by norm_num : (1 : ℝ) ≠ 0)
  apply hratio.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
  have hs0 : 0 < sigma := lt_of_lt_of_le zero_lt_one hs
  have hd0 : d sigma ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -2 * sigma < 0))).ne'
  rw [div_div, mul_comm (Real.log sigma) (d sigma), mul_div_mul_left _ _ hd0]

theorem kimura_allSampleEntrance_tendsto_atTop
    (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun sigma : ℝ =>
        ∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n)
      Filter.atTop Filter.atTop := by
  have hL := kimura_allSampleEntrance_div_log_tendsto_one n hn
  have ht := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hL Real.tendsto_log_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with sigma hs
  exact div_mul_cancel₀ _ (Real.log_pos hs).ne'

end Rhone.Diffusion
