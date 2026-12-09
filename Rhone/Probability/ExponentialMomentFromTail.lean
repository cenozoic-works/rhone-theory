/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exponential moments from an exponential probability tail -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Filter
open scoped ENNReal

theorem integrable_exp_mul_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ f x) {s a D : ℝ} (hs : 0 < s) (ha : s < a) (hD : 0 ≤ D)
    (htail : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ D * Real.exp (-(a * t))) :
    Integrable (fun x => Real.exp (s * f x)) μ ∧
      (∫ x, Real.exp (s * f x) ∂μ) ≤ 1 + D * s / (a - s) := by
  let g (t : ℝ) := s * Real.exp (s * t)
  let G (x : Ω) := Real.exp (s * f x) - 1
  have hg : Continuous g := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  have hg₀ (t : ℝ) : 0 ≤ g t := mul_nonneg hs.le (Real.exp_pos _).le
  have hG : Measurable G := by
    dsimp [G]
    fun_prop
  have hG₀ : 0 ≤ᵐ[μ] G := h₀.mono fun x hx => by
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs.le hx))
  have hprim (x : Ω) : (∫ t in 0..f x, g t) = G x := by
    have h (t : ℝ) : HasDerivAt (fun u => Real.exp (s * u)) (g t) t := by
      simpa only [g, mul_comm, mul_one, Function.comp_def] using
        (Real.hasDerivAt_exp (s * t)).comp t
        ((hasDerivAt_id t).const_mul s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (hg.intervalIntegrable 0 (f x)),
      mul_zero, Real.exp_zero]
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul μ h₀ hf.aemeasurable
    (fun t _ => hg.intervalIntegrable _ _) (Eventually.of_forall hg₀)
  simp_rw [hprim] at hl
  let F (t : ℝ) := (D * s) * Real.exp ((s - a) * t)
  have hi : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr ha) (0 : ℝ)).const_mul _
  have hI : (∫ t in Set.Ioi (0 : ℝ), F t) = D * s / (a - s) := by
    rw [show F = fun t => (D * s) * Real.exp ((s - a) * t) from rfl, integral_const_mul,
      integral_exp_mul_Ioi (sub_neg.mpr ha), mul_zero, Real.exp_zero]
    field_simp [sub_ne_zero.mpr ha.ne, sub_ne_zero.mpr ha.ne']
    ring
  have hF₀ : ∀ t : ℝ, 0 ≤ F t := fun t => mul_nonneg (mul_nonneg hD hs.le) (Real.exp_pos _).le
  have hb : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal (D * s / (a - s)) := by
    rw [hl, ← hI, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hF₀)]
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine Eventually.of_forall fun t ht => ?_
    have hp : μ {x | t < f x} ≤ ENNReal.ofReal (D * Real.exp (-(a * t))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail t ht)
    refine (mul_le_mul_of_nonneg_right hp zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hD (Real.exp_pos _).le)]
    apply congrArg ENNReal.ofReal
    dsimp [F, g]
    rw [show (s - a) * t = -(a * t) + s * t by ring, Real.exp_add]
    ring
  have hIntG : Integrable G μ :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable hG₀).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  have hGle : (∫ x, G x ∂μ) ≤ D * s / (a - s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIntG hG₀] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hD hs.le)
      (sub_nonneg.mpr ha.le))).mp hb
  have he (x : Ω) : G x + 1 = Real.exp (s * f x) := sub_add_cancel _ _
  refine ⟨(hIntG.add (integrable_const _)).congr (Eventually.of_forall he), ?_⟩
  simp_rw [← he]
  rw [integral_add hIntG (integrable_const _)]
  simpa [add_comm] using add_le_add_right hGle 1

end Rhone.Probability
