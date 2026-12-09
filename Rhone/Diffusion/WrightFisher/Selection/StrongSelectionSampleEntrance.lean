/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.SampleOccupationEntrance
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Strong-selection binomial occupation entrance limits

Source: durrett2008, “eq. (7.61), p. 299”. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Source: durrett2008, “eq. (7.60), pp. 298–299; durrett2008, eq. (7.61), p. 299”. -/
noncomputable def kimuraOccupationEntranceDensity (sigma y : ℝ) : ℝ :=
  let h : ℝ → ℝ := kimuraFixationFn sigma
  deriv h 0 * (1 - h y) / (y * (1 - y) * deriv h y)

/-- Source: durrett2008, “eq. (7.61), p. 299”. -/
theorem kimuraOccupationEntranceDensity_selection_bounds
    (sigma y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    (0 ≤ sigma →
      1 / y ≤ kimuraOccupationEntranceDensity sigma y ∧
        kimuraOccupationEntranceDensity sigma y ≤ 1 / (y * (1 - y))) ∧
    (sigma ≤ 0 →
      0 ≤ kimuraOccupationEntranceDensity sigma y ∧
        kimuraOccupationEntranceDensity sigma y ≤ 1 / y) := by
  have hy0 := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hq : 0 < y * (1 - y) := mul_pos hy0 hy1
  have hf := kimura_occupation_entrance_density_eq sigma y hy
  change kimuraOccupationEntranceDensity sigma y = _ at hf
  by_cases hs : sigma = 0
  · subst sigma
    rw [ite_eq_left rfl] at hf
    rw [hf]
    refine ⟨fun _ => ⟨le_rfl, ?_⟩, fun _ => ⟨(one_div_pos.mpr hy0).le, le_rfl⟩⟩
    exact one_div_le_one_div_of_le hq (by nlinarith)
  · rw [ite_eq_right hs] at hf
    have hc : Real.exp (-2 * sigma * (1 - y)) ≤
        y + (1 - y) * Real.exp (-2 * sigma) := by
      have ht := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
        (Set.mem_univ (-2 * sigma)) hy0.le hy1.le (show y + (1 - y) = 1 by ring)
      simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
        mul_comm (1 - y) (-2 * sigma)] using ht
    constructor
    · intro hs0
      have hspos : 0 < sigma := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hD : 0 < 1 - Real.exp (-2 * sigma) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hden : 0 < (1 - Real.exp (-2 * sigma)) * y * (1 - y) := by positivity
      have hlo : (1 - y) * (1 - Real.exp (-2 * sigma)) ≤
          1 - Real.exp (-2 * sigma * (1 - y)) := by nlinarith [hc]
      have hhi : 1 - Real.exp (-2 * sigma * (1 - y)) ≤
          1 - Real.exp (-2 * sigma) := by
        have he : Real.exp (-2 * sigma) ≤ Real.exp (-2 * sigma * (1 - y)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      rw [hf]
      constructor
      · apply (div_le_div_iff₀ hy0 hden).2
        convert mul_le_mul_of_nonneg_right hlo hy0.le using 1; ring
      · apply (div_le_div_iff₀ hden hq).2
        convert mul_le_mul_of_nonneg_right hhi hq.le using 1; ring
    · intro hs0
      have hsneg : sigma < 0 := lt_of_le_of_ne hs0 hs
      have hE : 0 < Real.exp (-2 * sigma) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      have hden : 0 < (Real.exp (-2 * sigma) - 1) * y * (1 - y) := by positivity
      have hf' : kimuraOccupationEntranceDensity sigma y =
          (Real.exp (-2 * sigma * (1 - y)) - 1) /
            ((Real.exp (-2 * sigma) - 1) * y * (1 - y)) := by
        rw [hf, show 1 - Real.exp (-2 * sigma * (1 - y)) =
          -(Real.exp (-2 * sigma * (1 - y)) - 1) by ring,
          show (1 - Real.exp (-2 * sigma)) * y * (1 - y) =
            -((Real.exp (-2 * sigma) - 1) * y * (1 - y)) by ring,
          neg_div_neg_eq]
      have hnum : 0 ≤ Real.exp (-2 * sigma * (1 - y)) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by nlinarith))
      have hhi : Real.exp (-2 * sigma * (1 - y)) - 1 ≤
          (1 - y) * (Real.exp (-2 * sigma) - 1) := by nlinarith [hc]
      rw [hf']
      constructor
      · exact div_nonneg hnum hden.le
      · apply (div_le_div_iff₀ hden hy0).2
        convert mul_le_mul_of_nonneg_right hhi hy0.le using 1; ring

/-- Source: durrett2008, “eq. (7.61), p. 299”. -/
theorem kimuraOccupationEntranceDensity_tendsto_atTop
    (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun sigma : ℝ => kimuraOccupationEntranceDensity sigma y)
      Filter.atTop (nhds (1 / (y * (1 - y)))) := by
  have hlin : Tendsto (fun sigma : ℝ => -2 * sigma) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have h0 := Real.tendsto_exp_atBot.comp hlin
  have h1 := Real.tendsto_exp_atBot.comp
    (Tendsto.atBot_mul_const (sub_pos.mpr hy.2) hlin)
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hlim := (hone.sub h1).div (((hone.sub h0).mul_const y).mul_const (1 - y))
    (by simpa only [sub_zero, one_mul] using (mul_pos hy.1 (sub_pos.mpr hy.2)).ne')
  have hlim' : Tendsto (fun sigma : ℝ =>
      (1 - Real.exp (-2 * sigma * (1 - y))) /
        ((1 - Real.exp (-2 * sigma)) * y * (1 - y)))
      atTop (nhds (1 / (y * (1 - y)))) := by
    simpa only [Function.comp_def, Pi.div_apply, sub_zero, one_mul] using! hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with sigma hs
  have hf := kimura_occupation_entrance_density_eq sigma y hy
  change kimuraOccupationEntranceDensity sigma y = _ at hf
  rw [ite_eq_right (ne_of_gt hs)] at hf
  exact hf.symm

/-- Source: durrett2008, “eq. (7.61), p. 299”. -/
theorem kimuraOccupationEntranceDensity_tendsto_atBot
    (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun sigma : ℝ => kimuraOccupationEntranceDensity sigma y)
      Filter.atBot (nhds (0 : ℝ)) := by
  have hformula (sigma : ℝ) (hs : sigma < 0) :
      kimuraOccupationEntranceDensity sigma y =
        (Real.exp (2 * sigma * y) * (1 - Real.exp (2 * sigma * (1 - y)))) /
          ((1 - Real.exp (2 * sigma)) * y * (1 - y)) := by
    have hf := kimura_occupation_entrance_density_eq sigma y hy
    change kimuraOccupationEntranceDensity sigma y = _ at hf
    rw [ite_eq_right (ne_of_lt hs)] at hf
    have hE0 : Real.exp (2 * sigma) * Real.exp (-2 * sigma) = 1 := by
      rw [← Real.exp_add, show 2 * sigma + -2 * sigma = 0 by ring, Real.exp_zero]
    have hEy : Real.exp (2 * sigma) * Real.exp (-2 * sigma * (1 - y)) =
        Real.exp (2 * sigma * y) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    have hEA : Real.exp (2 * sigma * y) * Real.exp (2 * sigma * (1 - y)) =
        Real.exp (2 * sigma) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    have htop : Real.exp (2 * sigma) * (1 - Real.exp (-2 * sigma * (1 - y))) =
        -(Real.exp (2 * sigma * y) * (1 - Real.exp (2 * sigma * (1 - y)))) := by
      rw [mul_sub, mul_one, hEy, ← hEA]
      ring_nf
    have hbot : Real.exp (2 * sigma) * (1 - Real.exp (-2 * sigma)) =
        -(1 - Real.exp (2 * sigma)) := by
      rw [mul_sub, mul_one, hE0]
      ring_nf
    have hratio :
        (1 - Real.exp (-2 * sigma * (1 - y))) / (1 - Real.exp (-2 * sigma)) =
          (Real.exp (2 * sigma * y) * (1 - Real.exp (2 * sigma * (1 - y)))) /
            (1 - Real.exp (2 * sigma)) := by
      calc
        _ = (Real.exp (2 * sigma) * (1 - Real.exp (-2 * sigma * (1 - y)))) /
            (Real.exp (2 * sigma) * (1 - Real.exp (-2 * sigma))) :=
          (mul_div_mul_left _ _ (Real.exp_pos (2 * sigma)).ne').symm
        _ = _ := by rw [htop, hbot, neg_div_neg_eq]
    rw [hf]
    simpa only [div_div, mul_assoc] using
      congrArg (fun z : ℝ => z / (y * (1 - y))) hratio
  have hlin : Tendsto (fun sigma : ℝ => 2 * sigma) atBot atBot :=
    Tendsto.const_mul_atBot (by norm_num) tendsto_id
  have h0 := Real.tendsto_exp_atBot.comp hlin
  have hy0 := Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hy.1 hlin)
  have hy1 := Real.tendsto_exp_atBot.comp
    (Tendsto.atBot_mul_const (sub_pos.mpr hy.2) hlin)
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (nhds 1) := tendsto_const_nhds
  have hlim := (hy0.mul (hone.sub hy1)).div
    (((hone.sub h0).mul_const y).mul_const (1 - y))
    (by simpa only [sub_zero, one_mul] using (mul_pos hy.1 (sub_pos.mpr hy.2)).ne')
  have hlim' : Tendsto (fun sigma : ℝ =>
      (Real.exp (2 * sigma * y) * (1 - Real.exp (2 * sigma * (1 - y)))) /
        ((1 - Real.exp (2 * sigma)) * y * (1 - y))) atBot (nhds 0) := by
    simpa only [Function.comp_def, Pi.div_apply, sub_zero, one_mul, zero_mul, zero_div] using! hlim
  apply hlim'.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with sigma hs
  exact (hformula sigma hs).symm

/-- Source: durrett2008, “eq. (7.61), p. 299; durrett2008, sec. 7.11, pp. 301–302”. -/
theorem integral_kimuraOccupationEntranceDensity_binomial_tendsto_atTop
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    Filter.Tendsto
      (fun sigma : ℝ => ∫ y in (0 : ℝ)..1,
        kimuraOccupationEntranceDensity sigma y *
          ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)))
      Filter.atTop (nhds ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
  let q : ℝ → ℝ := fun y => (n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)
  let H : ℝ → ℝ := fun y =>
    (n.choose k : ℝ) * y ^ (k - 1) * (1 - y) ^ (n - k - 1)
  have hqc : Continuous q := by fun_prop
  have hHc : Continuous H := by fun_prop
  have hDm (sigma : ℝ) : Measurable (kimuraOccupationEntranceDensity sigma) := by
    have hc := (kimuraFixationFn_geometry sigma).1
    have hdc : Continuous (deriv (kimuraFixationFn sigma)) :=
      (hc.deriv' (n := 1)).continuous
    exact ((measurable_const.mul (measurable_const.sub hc.continuous.measurable)).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable))
  have hqnonneg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ q y := by
    dsimp only [q]
    positivity [hy.1, sub_pos.mpr hy.2]
  have hcancel (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (1 / (y * (1 - y))) * q y = H y := by
    have hp : y ^ k = y ^ (k - 1) * y := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hm : (1 - y) ^ (n - k) = (1 - y) ^ (n - k - 1) * (1 - y) := by
      rw [← pow_succ, show n - k - 1 + 1 = n - k by omega]
    dsimp only [q, H]
    rw [hp, hm]
    field_simp [hy.1.ne', (sub_pos.mpr hy.2).ne']
  have hbound (sigma y : ℝ) (hs : 0 ≤ sigma) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ‖kimuraOccupationEntranceDensity sigma y * q y‖ ≤ H y := by
    have hd := (kimuraOccupationEntranceDensity_selection_bounds sigma y hy).1 hs
    have hn : 0 ≤ kimuraOccupationEntranceDensity sigma y :=
      (one_div_pos.mpr hy.1).le.trans hd.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (hqnonneg y hy))]
    calc
      _ ≤ (1 / (y * (1 - y))) * q y :=
        mul_le_mul_of_nonneg_right hd.2 (hqnonneg y hy)
      _ = H y := hcancel y hy
  have hlim : Tendsto (fun sigma : ℝ =>
      ∫ y in Ioo (0 : ℝ) 1, kimuraOccupationEntranceDensity sigma y * q y)
      atTop (nhds (∫ y in Ioo (0 : ℝ) 1, H y)) := by
    apply tendsto_integral_filter_of_dominated_convergence H
    · exact Eventually.of_forall fun sigma =>
        ((hDm sigma).mul hqc.measurable).aestronglyMeasurable.restrict
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with sigma hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hbound sigma y hs hy
    · exact hHc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [← hcancel y hy]
      exact (kimuraOccupationEntranceDensity_tendsto_atTop y hy).mul_const (q y)
  have hInt : (∫ y in (0 : ℝ)..1, H y) =
      (n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    dsimp only [H]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    have ht := integral_neutral_binomial_monomial (n - 1) k hk (by omega)
    rw [show n - 1 - k = n - k - 1 by omega] at ht
    rw [ht]
    have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
    have hkf : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
    have hmf : ((n - k : ℕ) : ℝ) * ((n - k - 1).factorial : ℝ) =
        ((n - k).factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : n - k ≠ 0)
    have hnf : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : n ≠ 0)
    rw [← hkf, ← hmf, ← hnf] at hfac
    field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : n - k ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))]
    nlinarith [hfac]
  have hlim' : Tendsto (fun sigma : ℝ =>
      ∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * q y)
      atTop (nhds (∫ y in (0 : ℝ)..1, H y)) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      using hlim
  rw [hInt] at hlim'
  exact hlim'

/-- Source: durrett2008, “eq. (7.61), p. 299; durrett2008, sec. 7.11, pp. 301–302”. -/
theorem integral_kimuraOccupationEntranceDensity_binomial_tendsto_atBot
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto
      (fun sigma : ℝ => ∫ y in (0 : ℝ)..1,
        kimuraOccupationEntranceDensity sigma y *
          ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)))
      Filter.atBot (nhds (0 : ℝ)) := by
  let q : ℝ → ℝ := fun y => (n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)
  let H : ℝ → ℝ := fun y =>
    (n.choose k : ℝ) * y ^ (k - 1) * (1 - y) ^ (n - k)
  have hqc : Continuous q := by fun_prop
  have hHc : Continuous H := by fun_prop
  have hDm (sigma : ℝ) : Measurable (kimuraOccupationEntranceDensity sigma) := by
    have hc := (kimuraFixationFn_geometry sigma).1
    have hdc : Continuous (deriv (kimuraFixationFn sigma)) :=
      (hc.deriv' (n := 1)).continuous
    exact ((measurable_const.mul (measurable_const.sub hc.continuous.measurable)).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable))
  have hqnonneg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ q y := by
    have hcoef : (0 : ℝ) < (n.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos hkn
    dsimp only [q]
    positivity [hy.1, sub_pos.mpr hy.2, hcoef]
  have hcancel (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : (1 / y) * q y = H y := by
    have hp : y ^ k = y ^ (k - 1) * y := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    dsimp only [q, H]
    rw [hp]
    field_simp [hy.1.ne']
  have hbound (sigma y : ℝ) (hs : sigma ≤ 0) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ‖kimuraOccupationEntranceDensity sigma y * q y‖ ≤ H y := by
    have hd := (kimuraOccupationEntranceDensity_selection_bounds sigma y hy).2 hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd.1 (hqnonneg y hy))]
    calc
      _ ≤ (1 / y) * q y := mul_le_mul_of_nonneg_right hd.2 (hqnonneg y hy)
      _ = H y := hcancel y hy
  have hlim : Tendsto (fun sigma : ℝ =>
      ∫ y in Ioo (0 : ℝ) 1, kimuraOccupationEntranceDensity sigma y * q y)
      atBot (nhds (∫ _y in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence H
    · exact Eventually.of_forall fun sigma =>
        ((hDm sigma).mul hqc.measurable).aestronglyMeasurable.restrict
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with sigma hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hbound sigma y hs hy
    · exact hHc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simpa only [zero_mul] using
        (kimuraOccupationEntranceDensity_tendsto_atBot y hy).mul_const (q y)
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_zero] using hlim

end Rhone.Diffusion
