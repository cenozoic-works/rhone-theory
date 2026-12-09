/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Rhone.Diffusion.WrightFisher.Selection.StrictEnergy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Rhone.Diffusion.WrightFisher.Selection.StrongSelectionStationary
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
/-!
# Actual stationary selection response -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter Polynomial
open scoped Topology
theorem hasDerivAt_integral_wrightMeasureSel
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) (sigma : ℝ) :
    HasDerivAt (fun tau : ℝ => ∫ x, f x ∂wrightMeasureSel tau a b)
      (2 * ((∫ x, x * f x ∂wrightMeasureSel sigma a b) -
        (∫ x, x ∂wrightMeasureSel sigma a b) *
          ∫ x, f x ∂wrightMeasureSel sigma a b)) sigma := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hbmem : ∀ᵐ x : ℝ ∂beta, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (betaMeasure_Icc_compl a b)
  have hi (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← Measure.restrict_eq_self_of_ae_mem hbmem]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hd (g : ℝ → ℝ) (hg : Continuous g) :
      HasDerivAt (fun tau : ℝ => ∫ x, Real.exp (2 * tau * x) * g x ∂beta)
        (2 * ∫ x, Real.exp (2 * sigma * x) * (x * g x) ∂beta) sigma := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    let M := |B| + 1
    let L := 2 * Real.exp (2 * (|sigma| + 1)) * M
    have hM : 0 < M := by dsimp [M]; positivity
    have hbound : ∀ᵐ x : ℝ ∂beta, ∀ tau ∈ Metric.ball sigma 1,
        ‖(2 * x) * Real.exp (2 * tau * x) * g x‖ ≤ L := by
      filter_upwards [hbmem] with x hx tau htau
      have ht : tau ≤ |sigma| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at htau
        have hh := (abs_lt.mp htau).2
        linarith [le_abs_self sigma]
      have harg : 2 * tau * x ≤ 2 * (|sigma| + 1) := by
        have hh := mul_le_mul_of_nonneg_right ht hx.1
        have hh' := mul_le_mul_of_nonneg_left hx.2
          (show 0 ≤ |sigma| + 1 by positivity)
        nlinarith
      have hxabs : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
      have hgb : |g x| ≤ M := by
        have hh : |g x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
        dsimp [M]
        linarith [le_abs_self B]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have htwo : 2 * |x| ≤ 2 := by linarith
      have he : Real.exp (2 * tau * x) ≤ Real.exp (2 * (|sigma| + 1)) :=
        Real.exp_le_exp.mpr harg
      have hh := mul_le_mul htwo he (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul hh hgb (abs_nonneg _) (by positivity)
    have hderiv : ∀ᵐ x : ℝ ∂beta, ∀ tau ∈ Metric.ball sigma 1,
        HasDerivAt (fun t : ℝ => Real.exp (2 * t * x) * g x)
          ((2 * x) * Real.exp (2 * tau * x) * g x) tau := by
      exact ae_of_all _ fun x tau _ => by
        simpa only [id_eq, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using
          ((((hasDerivAt_id tau).const_mul 2).mul_const x).exp.mul_const (g x))
    have hFc (tau : ℝ) : Continuous (fun x : ℝ => Real.exp (2 * tau * x) * g x) :=
      by fun_prop
    have hFpc : Continuous
        (fun x : ℝ => (2 * x) * Real.exp (2 * sigma * x) * g x) := by fun_prop
    obtain ⟨_, hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := beta) (F := fun tau x : ℝ => Real.exp (2 * tau * x) * g x)
      (F' := fun tau x : ℝ => (2 * x) * Real.exp (2 * tau * x) * g x)
      (bound := fun _ : ℝ => L)
      (Metric.ball_mem_nhds sigma (show (0 : ℝ) < 1 by norm_num))
      (Eventually.of_forall fun tau => (hFc tau).aestronglyMeasurable)
      (hi _ (hFc sigma)) hFpc.aestronglyMeasurable
      hbound (integrable_const L) hderiv
    have heq : (∫ x, (2 * x) * Real.exp (2 * sigma * x) * g x ∂beta) =
        2 * ∫ x, Real.exp (2 * sigma * x) * (x * g x) ∂beta := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    rwa [heq] at hh
  let D (tau : ℝ) := ∫ x, Real.exp (2 * tau * x) ∂beta
  have hD : 0 < D sigma := integral_exp_pos (hi _ (by fun_prop))
  have heq (tau : ℝ) (g : ℝ → ℝ) :
      (∫ x, g x ∂wrightMeasureSel tau a b) =
        (∫ x, Real.exp (2 * tau * x) * g x ∂beta) / D tau := by
    rw [wrightMeasureSel, integral_tilted]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div]
  have hnum := hd f hf
  have hden : HasDerivAt D
      (2 * ∫ x, Real.exp (2 * sigma * x) * x ∂beta) sigma := by
    simpa only [mul_one] using hd (fun _ => (1 : ℝ)) continuous_const
  have hquot := hnum.div hden hD.ne'
  have hfun : (fun tau : ℝ => ∫ x, f x ∂wrightMeasureSel tau a b) =
      (fun tau : ℝ => (∫ x, Real.exp (2 * tau * x) * f x ∂beta) / D tau) := by
    funext tau
    exact heq tau f
  rw [hfun]
  convert hquot using 1
  rw [heq sigma (fun x => x * f x), heq sigma (fun x => x), heq sigma f]
  field_simp

theorem deriv_mean_wrightMeasureSel_pos
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (sigma : ℝ) :
    0 < deriv (fun tau : ℝ => ∫ x, x ∂wrightMeasureSel tau a b) sigma := by
  have := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let pi := wrightMeasureSel sigma a b
  let m : ℝ := ∫ x, x ∂pi
  let F : ℝ → ℝ := fun x => (x - m) ^ 2
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hFn (x : ℝ) : 0 ≤ F x := sq_nonneg _
  have hmem : ∀ᵐ x : ℝ ∂pi, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma a b)
  have hi (g : ℝ → ℝ) (hg : Continuous g) : Integrable g pi := by
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hpos : 0 < ∫ x, F x ∂pi := by
    refine lt_of_le_of_ne (integral_nonneg hFn) ?_
    intro hz
    have hE : (∫ x, F x ∂wrightMeasureSel sigma a b) = 0 := hz.symm
    have hratio := integral_wrightMeasureSel_eq_wrightDensitySel sigma ha hb F hFc
    rw [hE] at hratio
    have hden := (integral_wrightDensitySel_pos sigma ha hb).ne'
    have hW : (∫ x in (0 : ℝ)..1, F x * wrightDensitySel sigma a b x) = 0 := by
      have hh := (eq_div_iff hden).mp hratio
      simpa only [zero_mul] using hh.symm
    have hWi : IntervalIntegrable
        (fun x => F x * wrightDensitySel sigma a b x) volume 0 1 :=
      (intervalIntegrable_wrightDensitySel sigma ha hb).continuousOn_mul hFc.continuousOn
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hW
    have hWn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x => F x * wrightDensitySel sigma a b x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (hFn x) (wrightDensitySel_pos sigma a b hx.1 hx.2).le
    have hWa := (integral_eq_zero_iff_of_nonneg_ae hWn
      (hWi.1.mono_set Ioo_subset_Ioc_self)).mp hW
    have hFa : F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [hWa, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
      exact (mul_eq_zero.mp hx).resolve_right
        (wrightDensitySel_pos sigma a b hxmem.1 hxmem.2).ne'
    have hzero : EqOn F (fun _ => 0) (Ioo (0 : ℝ) 1) :=
      Measure.eqOn_Ioo_of_ae_eq volume hFa hFc.continuousOn continuousOn_const
    have hz1 := hzero (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    have hz3 := hzero (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    have he1 : (1 / 4 : ℝ) - m = 0 := sq_eq_zero_iff.mp hz1
    have he3 : (3 / 4 : ℝ) - m = 0 := sq_eq_zero_iff.mp hz3
    linarith
  have hvar : (∫ x, F x ∂pi) = (∫ x, x * x ∂pi) - m * m := by
    have heq : (∫ x, F x ∂pi) = ∫ x, x * x - 2 * m * x + m * m ∂pi := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by dsimp [F]; ring
    rw [heq, integral_add
      (f := fun x : ℝ => x * x - 2 * m * x) (g := fun _ : ℝ => m * m)
      ((hi _ (by fun_prop)).sub ((hi _ continuous_id).const_mul _)) (integrable_const _),
      integral_sub (f := fun x : ℝ => x * x) (g := fun x : ℝ => 2 * m * x)
        (hi _ (by fun_prop)) ((hi _ continuous_id).const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change (∫ x, x * x ∂pi) - 2 * m * m + m * m = _
    ring
  rw [(hasDerivAt_integral_wrightMeasureSel ha hb (fun x : ℝ => x)
    continuous_id sigma).deriv]
  change 0 < 2 * ((∫ x, x * x ∂pi) - m * m)
  rw [← hvar]
  positivity

theorem mean_wrightMeasureSel_bijOn
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.BijOn (fun sigma : ℝ => ∫ x, x ∂wrightMeasureSel sigma a b)
      Set.univ (Set.Ioo (0 : ℝ) 1) := by
  let m (sigma : ℝ) := ∫ x, x ∂wrightMeasureSel sigma a b
  have hmono : StrictMono m :=
    strictMono_of_deriv_pos fun sigma => deriv_mean_wrightMeasureSel_pos ha hb sigma
  have hc : Continuous m := by
    apply continuous_iff_continuousAt.2
    intro sigma
    exact (hasDerivAt_integral_wrightMeasureSel ha hb (fun x : ℝ => x)
      continuous_id sigma).continuousAt
  have hbounds (sigma : ℝ) : 0 ≤ m sigma ∧ m sigma ≤ 1 := by
    have := isProbabilityMeasure_wrightMeasureSel sigma ha hb
    let pi := wrightMeasureSel sigma a b
    have hmem : ∀ᵐ x : ℝ ∂pi, x ∈ Icc (0 : ℝ) 1 :=
      mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma a b)
    have hi : Integrable (fun x : ℝ => x) pi := by
      rw [← Measure.restrict_eq_self_of_ae_mem hmem]
      exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    constructor
    · exact integral_nonneg_of_ae (hmem.mono fun _ hx => hx.1)
    · have hh := integral_mono_ae hi (integrable_const (1 : ℝ))
        (hmem.mono fun _ hx => hx.2)
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  apply Set.BijOn.mk
  · intro sigma _
    exact ⟨(hbounds (sigma - 1)).1.trans_lt (hmono (by linarith)),
      (hmono (show sigma < sigma + 1 by linarith)).trans_le (hbounds (sigma + 1)).2⟩
  · exact hmono.injective.injOn
  · exact isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp) hc.continuousOn
      (integral_wrightMeasureSel_tendsto_atBot ha hb (fun x : ℝ => x) continuous_id)
      (integral_wrightMeasureSel_tendsto_atTop ha hb (fun x : ℝ => x) continuous_id)

end Rhone.Diffusion
