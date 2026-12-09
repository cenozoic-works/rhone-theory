/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FirstJumpRenewal
public import Rhone.MarkovChain.JumpProcesses.JumpClockMarginals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exact first-jump transition equations for the common exponential clocks -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Set

theorem expMeasure_real_exponentialHold_survival {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (expMeasure 1).real {e | (t : WithTop ℝ) < exponentialHold r e} =
      Real.exp (-(r * t)) := by
  by_cases h : r = 0
  · subst r
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    simp [exponentialHold]
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr'
  have hm : Measurable (fun e : ℝ => e / r) := measurable_id.div_const r
  have he : {e | (t : WithTop ℝ) < exponentialHold r e} = (fun e : ℝ => e / r) ⁻¹' Ioi t := by
    ext e
    simp [exponentialHold, h]
  rw [he, Measure.real, ← Measure.map_apply hm measurableSet_Ioi, expMeasure_one_map_div hr']
  change (expMeasure r).real (Ioi t) = _
  rw [show Ioi t = (Iic t)ᶜ from compl_Iic.symm, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq hr', ite_eq_left ht]
  ring

private theorem integral_expMeasure_Iic {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (f : ℝ → ℝ) :
    (∫ u in Iic t, f u ∂expMeasure r) =
      ∫ u in (0 : ℝ)..t, (r * Real.exp (-(r * u))) * f u := by
  have hPdf : AEMeasurable (exponentialPDF r) volume := by
    rw [show exponentialPDF r = fun x => ENNReal.ofReal (exponentialPDFReal r x) from rfl]
    exact (measurable_exponentialPDFReal r).ennreal_ofReal.aemeasurable
  have hVol : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  rw [← integral_indicator measurableSet_Iic, hVol,
    integral_withDensity_eq_integral_toReal_smul₀ hPdf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
  by_cases hpos : 0 < u
  · by_cases hle : u ≤ t
    · simp [exponentialPDF_of_nonneg hpos.le,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _)),
        indicator_of_mem (show u ∈ Iic t from hle),
        indicator_of_mem (show u ∈ Ioc 0 t from ⟨hpos, hle⟩)]
    · have hI : u ∉ Ioc 0 t := fun h => hle h.2
      simp [indicator_of_notMem (show u ∉ Iic t from hle), indicator_of_notMem hI]
  · have hn : u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu
    have hI : u ∉ Ioc 0 t := fun h => hpos h.1
    simp [exponentialPDF_of_neg hn, indicator_of_notMem hI]

theorem integral_exponentialHold_before {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ e in {e | exponentialHold r e ≤ (t : WithTop ℝ)}, f (e / r) ∂expMeasure 1) =
      ∫ u in (0 : ℝ)..t, (r * Real.exp (-(r * u))) * f u := by
  by_cases h : r = 0
  · subst r
    simp [exponentialHold]
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
  have hm : Measurable (fun e : ℝ => e / r) := measurable_id.div_const r
  have he : {e | exponentialHold r e ≤ (t : WithTop ℝ)} = (fun e : ℝ => e / r) ⁻¹' Iic t := by
    ext e
    simp [exponentialHold, h]
  rw [he, ← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    ← Measure.restrict_map hm measurableSet_Iic, expMeasure_one_map_div hr']
  exact integral_expMeasure_Iic hr' ht f

namespace RateChain

variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

theorem semigroup_eq_firstJump_clock {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    R.semigroup t x y =
      (expMeasure 1).real {e | (t : WithTop ℝ) < exponentialHold (R.rate x) e} *
        (if x = y then 1 else 0) +
      ∫ e in {e | exponentialHold (R.rate x) e ≤ (t : WithTop ℝ)},
        ∑ z, R.jumpChain.P x z * R.semigroup (t - e / R.rate x) z y ∂expMeasure 1 := by
  have hP (z : S) : Continuous (fun u => R.semigroup u z y) :=
    continuous_iff_continuousAt.mpr fun u => (R.hasDerivAt_semigroup u z y).continuousAt
  let F (u : ℝ) := ∑ z, R.jumpChain.P x z * R.semigroup (t - u) z y
  have hF : Continuous F := continuous_finsetSum _ fun z _ =>
    continuous_const.mul ((hP z).comp (continuous_const.sub continuous_id))
  rw [expMeasure_real_exponentialHold_survival (R.rate_nonneg x) ht]
  have hi := integral_exponentialHold_before (R.rate_nonneg x) ht F hF.measurable
  change _ = _ + (∫ e in {e | exponentialHold (R.rate x) e ≤ (t : WithTop ℝ)},
    F (e / R.rate x) ∂expMeasure 1)
  rw [hi]
  exact R.semigroup_eq_firstJump_elapsed t x y

theorem firstJumpApprox_zero_eq_clock {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    R.firstJumpApprox 0 t x y =
      (expMeasure 1).real {e | (t : WithTop ℝ) < exponentialHold (R.rate x) e} *
        (if x = y then 1 else 0) := by
  rw [expMeasure_real_exponentialHold_survival (R.rate_nonneg x) ht]
  rfl

theorem firstJumpApprox_succ_eq_clock (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    R.firstJumpApprox (k + 1) t x y =
      R.firstJumpApprox 0 t x y +
        ∫ e in {e | exponentialHold (R.rate x) e ≤ (t : WithTop ℝ)},
          ∑ z, R.jumpChain.P x z * R.firstJumpApprox k (t - e / R.rate x) z y ∂expMeasure 1 := by
  let F (u : ℝ) := ∑ z, R.jumpChain.P x z * R.firstJumpApprox k (t - u) z y
  have hF : Continuous F := continuous_finsetSum _ fun z _ =>
    continuous_const.mul ((R.continuous_firstJumpApprox k z y).comp
      (continuous_const.sub continuous_id))
  have hi := integral_exponentialHold_before (R.rate_nonneg x) ht F hF.measurable
  change _ = _ + (∫ e in {e | exponentialHold (R.rate x) e ≤ (t : WithTop ℝ)},
    F (e / R.rate x) ∂expMeasure 1)
  rw [hi]
  exact R.firstJumpApprox_succ_eq_elapsed k t x y

end RateChain

end Rhone.MarkovChain
