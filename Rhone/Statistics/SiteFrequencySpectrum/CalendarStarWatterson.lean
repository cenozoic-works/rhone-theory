/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.StarWatterson
public import Rhone.Statistics.SiteFrequencySpectrum.VariableSizeWatterson
public import Rhone.Coalescent.ContinuousTimeGenealogy.Marks
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # Calendar-time Watterson bias for a four-tip Λ star -/

@[expose] public section
namespace Rhone.Statistics.CalendarStarWatterson

open MeasureTheory ProbabilityTheory Set Finset Rhone.Coalescent Rhone.Combinatorics
open Rhone.Probability
open scoped ENNReal NNReal

noncomputable def size : ℝ → ℝ :=
  piecewiseSize 1 (VariableSizeWatterson.changeTimes (Real.log 2))
    (VariableSizeWatterson.epochSizes (1 / 2) 1)

private theorem schedule :
    IsEpochSchedule 1 (VariableSizeWatterson.changeTimes (Real.log 2))
      (VariableSizeWatterson.epochSizes (1 / 2) 1) :=
  VariableSizeWatterson.two_epoch_schedule (Real.log_pos (by norm_num))
    (by norm_num) (by norm_num)

theorem sizeFunction : IsSizeFunction size := isSizeFunction_piecewiseSize schedule

theorem calendar_partition (p : Finpartition (univ : Finset (Fin 4)))
    (operational t : ℝ) (ht : 0 ≤ t) :
    starFinitePartition p operational (cumIntensity size t) =
      starFinitePartition p (cumIntensityInv size operational) t := by
  have h := not_congr (sizeFunction.lt_cumIntensityInv_iff ht operational)
  simp only [not_lt] at h
  simp only [starFinitePartition, h]

noncomputable def siteCountLaw (θ : ℝ≥0) : Measure ℕ :=
  (expMeasure 1).bind fun t => poissonMeasure ((2 * θ) * (cumIntensityInv size t).toNNReal)

private theorem measurableKernel (θ : ℝ≥0) :
    Measurable (fun t : ℝ => poissonMeasure ((2 * θ) * (cumIntensityInv size t).toNNReal)) :=
  measurable_poissonMeasure.comp
    (measurable_const.mul (measurable_real_toNNReal.comp sizeFunction.measurable_cumIntensityInv))

instance (θ : ℝ≥0) : IsProbabilityMeasure (siteCountLaw θ) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  apply isProbabilityMeasure_bind (measurableKernel θ).aemeasurable
  exact Filter.Eventually.of_forall fun _ => inferInstance

theorem count_intensity_eq_calendar_length (θ : ℝ≥0) (s : ℝ) :
    (((2 * θ) * (cumIntensityInv size s).toNNReal : ℝ≥0) : ℝ≥0∞) =
      (θ / 2 : ℝ≥0) *
        ∫⁻ t, if 0 < t then (StarWatterson.activeBranches 4 (cumIntensityInv size s) t : ℝ≥0∞)
              else 0 := by
  have h := StarWatterson.count_intensity_eq_branch_integral (n := 4) (by decide) θ
    (cumIntensityInv size s)
  have h4 : ((4 : ℕ) : ℝ≥0) = 4 := by norm_num
  rw [h4, show θ * (4 : ℝ≥0) / 2 = 2 * θ by ring] at h
  exact h

private theorem clock_integral_real :
    (∫ t in Ioi 0, Real.exp (-(1 * cumIntensity size t))) = (5 / 8 : ℝ) := by
  have h : (∫ t in Ioi 0, Real.exp (-(1 * cumIntensity size t))) =
      (1 / 2) * (1 - Real.exp (-(Real.log 2 / (1 / 2)))) +
        Real.exp (-(Real.log 2 / (1 / 2))) := by
    simpa [size, epochIntensity, VariableSizeWatterson.changeTimes, VariableSizeWatterson.epochSizes]
      using (integral_exp_neg_cumIntensity_piecewiseSize schedule (r := 1) one_pos).2
  have hh : Real.exp (-(Real.log 2 / (1 / 2))) = (1 / 4 : ℝ) := by
    rw [show -(Real.log 2 / (1 / 2)) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h, hh]
  norm_num

theorem mean_calendar_clock :
    (∫⁻ s, ENNReal.ofReal (cumIntensityInv size s) ∂expMeasure 1) =
      ENNReal.ofReal (5 / 8) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall (cumIntensityInv_nonneg size))
    sizeFunction.measurable_cumIntensityInv.aemeasurable]
  have hsurv : (∫⁻ t in Ioi 0, expMeasure 1 {s | t < cumIntensityInv size s}) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-(1 * cumIntensity size t))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have heq : {s | t < cumIntensityInv size s} = Ioi (cumIntensity size t) := by
      ext s
      exact sizeFunction.lt_cumIntensityInv_iff (le_of_lt ht) s
    change expMeasure 1 {s | t < cumIntensityInv size s} = _
    rw [heq, ContinuousTimeGenealogy.expMeasure_Ioi one_pos
      (sizeFunction.cumIntensity_nonneg (le_of_lt ht))]
  have hi : IntegrableOn (fun t => Real.exp (-(1 * cumIntensity size t))) (Ioi 0) :=
    (integral_exp_neg_cumIntensity_piecewiseSize schedule one_pos).1
  rw [hsurv, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le), clock_integral_real]

private theorem lintegral_poisson_count (r : ℝ≥0) :
    (∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂poissonMeasure r) = (r : ℝ≥0∞) := by
  have hi : Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_eq_abs, abs_of_nonneg] using (poisson_hasSum_count r).summable
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k), poisson_integral_count]
  simp

theorem mean_site_count (θ : ℝ≥0) :
    (∫ k : ℕ, (k : ℝ) ∂siteCountLaw θ) = 5 * (θ : ℝ) / 4 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k)
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable]
  rw [siteCountLaw, Measure.lintegral_bind (measurableKernel θ).aemeasurable
    (measurable_of_countable _).aemeasurable]
  simp_rw [lintegral_poisson_count, ENNReal.coe_mul, ENNReal.coe_nnreal_eq,
    Real.coe_toNNReal _ (cumIntensityInv_nonneg size _)]
  rw [lintegral_const_mul _ sizeFunction.measurable_cumIntensityInv.ennreal_ofReal,
    mean_calendar_clock]
  simp
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 8)]
  ring

theorem calendar_watterson_mean (θ : ℝ≥0) :
    (∫ k : ℕ, (wattersonEstimator 4 k : ℝ) ∂siteCountLaw θ) = (15 / 22 : ℝ) * θ := by
  simp only [wattersonEstimator, Rat.cast_div, Rat.cast_natCast, integral_div, mean_site_count]
  have ha : tajimaA1 4 = 11 / 6 := by norm_num [tajimaA1, harmonic_succ, harmonic_zero]
  rw [ha]
  push_cast
  ring

theorem calendar_watterson_not_unbiased (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ k : ℕ, (wattersonEstimator 4 k : ℝ) ∂siteCountLaw θ) ≠ (θ : ℝ) := by
  rw [calendar_watterson_mean]
  have hp : 0 < (θ : ℝ) := hθ
  linarith

end Rhone.Statistics.CalendarStarWatterson
