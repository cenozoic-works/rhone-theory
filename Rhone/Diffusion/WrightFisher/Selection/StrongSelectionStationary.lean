/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Rhone.Diffusion.WrightFisher.Selection.StationaryCharacterization
public import Mathlib.MeasureTheory.Measure.Tilted
/-!
# Strong-selection limits -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter Polynomial
open scoped Topology
theorem integral_wrightMeasureSel_tendsto_atTop
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Filter.Tendsto
      (fun sigma : ℝ => ∫ x, f x ∂wrightMeasureSel sigma a b)
      Filter.atTop (nhds (f 1)) := by
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hbmem : ∀ᵐ x : ℝ ∂beta, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (betaMeasure_Icc_compl a b)
  have hib (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    rw [← Measure.restrict_eq_self_of_ae_mem hbmem]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hexp (sigma : ℝ) : Integrable (fun x : ℝ => Real.exp (2 * sigma * x)) beta :=
    hib _ (by fun_prop)
  have htail (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
      Tendsto (fun sigma : ℝ => (wrightMeasureSel sigma a b).real (Iic c)) atTop (𝓝 0) := by
    let d := (c + 1) / 2
    let e := (d + 1) / 2
    have hcd : c < d := by dsimp [d]; linarith
    have hd0 : 0 < d := lt_trans hc0 hcd
    have hde : d < e := by dsimp [e, d]; linarith
    have he1 : e < 1 := by dsimp [e, d]; linarith
    have hmpos : 0 < beta (Ioo d e) := by
      change 0 < volume.withDensity (ProbabilityTheory.betaPDF a b) (Ioo d e)
      rw [withDensity_apply _ measurableSet_Ioo,
        setLIntegral_pos_iff (show Measurable (ProbabilityTheory.betaPDF a b) from
          (ProbabilityTheory.measurable_betaPDFReal a b).ennreal_ofReal)]
      have heq : Function.support (ProbabilityTheory.betaPDF a b) ∩ Ioo d e = Ioo d e := by
        ext x
        simp only [mem_inter_iff, Function.mem_support, mem_Ioo]
        constructor
        · exact fun h => h.2
        · intro hx
          refine ⟨?_, hx⟩
          exact (ENNReal.ofReal_pos.mpr
            (ProbabilityTheory.betaPDFReal_pos (lt_trans hd0 hx.1)
              (lt_trans hx.2 he1) ha hb)).ne'
      rw [heq, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hde)
    let m := beta.real (Ioo d e)
    have hm : 0 < m := ENNReal.toReal_pos hmpos.ne' (measure_ne_top beta _)
    have hbound (sigma : ℝ) (hs : 0 ≤ sigma) :
        (wrightMeasureSel sigma a b).real (Iic c) ≤
          Real.exp (-2 * sigma * (d - c)) / m := by
      let D := ∫ x : ℝ, Real.exp (2 * sigma * x) ∂beta
      have hD : 0 < D := integral_exp_pos (hexp sigma)
      have hden : Real.exp (2 * sigma * d) * m ≤ D := by
        have hh := integral_mono_ae (μ := beta.restrict (Ioo d e))
          (integrable_const (Real.exp (2 * sigma * d)))
          (hexp sigma).integrableOn (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1.le (by positivity)))
        simp only [integral_const, smul_eq_mul] at hh
        have hh' : Real.exp (2 * sigma * d) * m ≤
            ∫ x in Ioo d e, Real.exp (2 * sigma * x) ∂beta := by
          simpa only [m, Measure.real, Measure.restrict_apply_univ, mul_comm] using hh
        exact hh'.trans
          (setIntegral_le_integral (hexp sigma) (ae_of_all _ fun _ => (Real.exp_pos _).le))
      have hnum : (∫ x in Iic c, Real.exp (2 * sigma * x) ∂beta) ≤
          Real.exp (2 * sigma * c) := by
        have hh := integral_mono_ae (hexp sigma).integrableOn
          (integrable_const (Real.exp (2 * sigma * c))) (by
            filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity)))
        simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_right
          (show beta.real (Iic c) ≤ 1 from measureReal_le_one)
          (Real.exp_pos _).le).trans_eq (one_mul _))
      have hmass : (wrightMeasureSel sigma a b).real (Iic c) =
          (∫ x in Iic c, Real.exp (2 * sigma * x) ∂beta) / D := by
        rw [Measure.real, wrightMeasureSel,
          tilted_apply_eq_ofReal_integral' _ measurableSet_Iic]
        rw [integral_div, ENNReal.toReal_ofReal
          (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) hD.le)]
      rw [hmass]
      calc
        _ ≤ Real.exp (2 * sigma * c) / D := div_le_div_of_nonneg_right hnum hD.le
        _ ≤ Real.exp (2 * sigma * c) / (Real.exp (2 * sigma * d) * m) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden
        _ = Real.exp (-2 * sigma * (d - c)) / m := by
          rw [← div_div, ← Real.exp_sub]
          congr 2
          ring
    have hlim : Tendsto (fun sigma : ℝ => Real.exp (-2 * sigma * (d - c)) / m)
        atTop (𝓝 0) := by
      have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (show 0 < 2 * (d - c) by linarith))
      have hh := hl.div_const m
      convert hh using 1
      · funext sigma
        congr 2
        simp only [id_eq]
        ring
      · simp only [zero_div]
    exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono fun sigma hs => hbound sigma hs) hlim
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨delta, hdpos, hdelta⟩ :=
    Metric.continuousAt_iff.1 (hf.continuousAt (x := (1 : ℝ))) (eps / 2)
    (by positivity)
  let eta := min (delta / 2) (1 / 2 : ℝ)
  have heta : 0 < eta := lt_min (by positivity) (by norm_num)
  have heta1 : eta < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let c := 1 - eta
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.sub (continuous_const (y := f 1))).abs.continuousOn (s := Icc (0 : ℝ) 1))
  let M := |B| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall := (htail c hc0 hc1).const_mul M
  have hev : ∀ᶠ sigma : ℝ in atTop,
      M * (wrightMeasureSel sigma a b).real (Iic c) < eps / 2 := by
    apply (tendsto_order.1 (by simpa only [mul_zero] using hsmall)).2
    positivity
  obtain ⟨S, hS⟩ := eventually_atTop.1 hev
  refine ⟨S, ?_⟩
  intro sigma hsig
  have := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  let pi := wrightMeasureSel sigma a b
  have hpmem : ∀ᵐ x : ℝ ∂pi, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma a b)
  have hip (g : ℝ → ℝ) (hg : Continuous g) : Integrable g pi := by
    rw [← Measure.restrict_eq_self_of_ae_mem hpmem]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hpt : Integrable ((Iic c).indicator (fun _ : ℝ => (1 : ℝ))) pi :=
    (integrable_const _).indicator measurableSet_Iic
  have hpbound : ∀ᵐ x : ℝ ∂pi, |f x - f 1| ≤
      eps / 2 + M * (Iic c).indicator (fun _ : ℝ => (1 : ℝ)) x := by
    filter_upwards [hpmem] with x hx
    by_cases hxc : x ≤ c
    · rw [indicator_of_mem (show x ∈ Iic c from hxc), mul_one]
      have hh := (hB x hx).trans (le_abs_self B)
      simp only [Real.norm_eq_abs, abs_abs, Pi.sub_apply] at hh
      dsimp [M]
      linarith
    · rw [indicator_of_notMem (show x ∉ Iic c from hxc), mul_zero, add_zero]
      apply le_of_lt
      apply hdelta
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      have hlt : 1 - x < eta := by dsimp [c] at hxc; linarith
      have hη : eta ≤ delta / 2 := min_le_left _ _
      linarith
  have hbnd := integral_mono_ae (hip _ ((hf.sub (continuous_const (y := f 1))).abs))
    ((integrable_const (eps / 2)).add (hpt.const_mul M)) hpbound
  change (∫ x, |f x - f 1| ∂pi) ≤
    ∫ x, eps / 2 + M * (Iic c).indicator (fun _ : ℝ => (1 : ℝ)) x ∂pi at hbnd
  rw [integral_add (integrable_const _) (hpt.const_mul M), integral_const_mul,
    integral_indicator measurableSet_Iic, integral_const, integral_const] at hbnd
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_one] at hbnd
  have hcst : (∫ _ : ℝ, f 1 ∂pi) = f 1 := by simp
  change |(∫ x, f x ∂pi) - f 1| < eps
  rw [← hcst, ← integral_sub (hip f hf) (integrable_const _)]
  simp only [Measure.real, Measure.restrict_apply_univ] at hbnd
  have hbnd' : (∫ x, |f x - f 1| ∂pi) < eps := by
    have hh := hS sigma hsig
    change M * pi.real (Iic c) < eps / 2 at hh
    dsimp only [Measure.real] at hh
    linarith
  exact (abs_integral_le_integral_abs).trans_lt hbnd'

theorem integral_wrightMeasureSel_tendsto_atBot
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Filter.Tendsto
      (fun sigma : ℝ => ∫ x, f x ∂wrightMeasureSel sigma a b)
      Filter.atBot (nhds (f 0)) := by
  let E : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => 1 - x
      invFun := fun x => 1 - x
      left_inv := fun x => by ring
      right_inv := fun x => by ring
      measurable_toFun := (continuous_const.sub continuous_id).measurable
      measurable_invFun := (continuous_const.sub continuous_id).measurable }
  have href (sigma : ℝ) :
      (wrightMeasureSel sigma a b).map E = wrightMeasureSel (-sigma) b a := by
    have := isProbabilityMeasure_wrightMeasureSel sigma ha hb
    have hsupp : (wrightMeasureSel sigma a b).map E (Icc (0 : ℝ) 1)ᶜ = 0 := by
      apply mem_ae_iff.1
      change ∀ᵐ x ∂(wrightMeasureSel sigma a b).map E, x ∈ Icc (0 : ℝ) 1
      rw [E.measurableEmbedding.ae_map_iff]
      filter_upwards [mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma a b)] with x hx
      change 0 ≤ 1 - x ∧ 1 - x ≤ 1
      constructor <;> linarith [hx.1, hx.2]
    apply eq_wrightMeasureSel_of_wfSelectionMutation_annihilator (-sigma) hb ha hsupp
    intro p
    rw [integral_map_equiv E]
    change (∫ x, wfSelectionMutationGenerator (-sigma) b a
      (fun z => p.eval z) (1 - x) ∂wrightMeasureSel sigma a b) = 0
    have hp (x : ℝ) : wfSelectionMutationGenerator sigma a b
        (fun z => (p.comp (1 - X)).eval z) x =
          wfSelectionMutationGenerator (-sigma) b a (fun z => p.eval z) (1 - x) := by
      simpa only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X] using wfSelectionMutationGenerator_reflect sigma a b p x
    simp_rw [← hp]
    exact integral_wfSelectionMutationGenerator_wrightMeasureSel sigma ha hb (p.comp (1 - X))
  have heq (sigma : ℝ) : (∫ x, f x ∂wrightMeasureSel sigma a b) =
      ∫ y, f (1 - y) ∂wrightMeasureSel (-sigma) b a := by
    rw [← href sigma, integral_map_equiv E]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change f x = f (1 - (1 - x))
      congr 1
      ring
  have hl := (integral_wrightMeasureSel_tendsto_atTop hb ha
    (fun y => f (1 - y)) (hf.comp (continuous_const.sub continuous_id))).comp
      tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, sub_self, ← heq] using hl

theorem wrightMeasureSel_scaled_diversity_limits
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
        (fun sigma : ℝ => 2 * sigma *
          ∫ x, x * (1 - x) ∂wrightMeasureSel sigma a b)
        Filter.atTop (nhds b) ∧
      Filter.Tendsto
        (fun sigma : ℝ => 2 * sigma *
          ∫ x, x * (1 - x) ∂wrightMeasureSel sigma a b)
        Filter.atBot (nhds (-a)) := by
  have hid (sigma : ℝ) :
      2 * sigma * (∫ x, x * (1 - x) ∂wrightMeasureSel sigma a b) =
        (a + b) * (∫ x, x ∂wrightMeasureSel sigma a b) - a := by
    have := isProbabilityMeasure_wrightMeasureSel sigma ha hb
    let pi := wrightMeasureSel sigma a b
    have hmem : ∀ᵐ x : ℝ ∂pi, x ∈ Icc (0 : ℝ) 1 :=
      mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma a b)
    have hi (g : ℝ → ℝ) (hg : Continuous g) : Integrable g pi := by
      rw [← Measure.restrict_eq_self_of_ae_mem hmem]
      exact hg.continuousOn.integrableOn_compact isCompact_Icc
    have hgen (x : ℝ) : wfSelectionMutationGenerator sigma a b
        (fun z => (X : ℝ[X]).eval z) x =
          sigma * (x * (1 - x)) + a / 2 - ((a + b) / 2) * x := by
      have hh := wfSelectionMutationGenerator_monomial sigma a b 1 x
      norm_num [wfMomentRate] at hh
      simp only [eval_X]
      rw [hh]
      ring
    have hz := integral_wfSelectionMutationGenerator_wrightMeasureSel sigma ha hb (X : ℝ[X])
    simp_rw [hgen] at hz
    change (∫ x, sigma * (x * (1 - x)) + a / 2 - ((a + b) / 2) * x ∂pi) = 0 at hz
    have hiH : Integrable (fun x : ℝ => x * (1 - x)) pi := hi _ (by fun_prop)
    have hiX : Integrable (fun x : ℝ => x) pi := hi _ continuous_id
    rw [integral_sub
        (f := fun x : ℝ => sigma * (x * (1 - x)) + a / 2)
        (g := fun x : ℝ => ((a + b) / 2) * x)
        ((hiH.const_mul sigma).add (integrable_const _)) (hiX.const_mul _),
      integral_add (f := fun x : ℝ => sigma * (x * (1 - x)))
        (g := fun _ : ℝ => a / 2) (hiH.const_mul sigma) (integrable_const _),
      integral_const_mul, integral_const, integral_const_mul] at hz
    simp only [probReal_univ, smul_eq_mul, one_mul] at hz
    change 2 * sigma * (∫ x, x * (1 - x) ∂pi) =
      (a + b) * (∫ x, x ∂pi) - a
    linarith
  have hp := (integral_wrightMeasureSel_tendsto_atTop ha hb (fun x : ℝ => x)
    continuous_id).const_mul (a + b)
  have hn := (integral_wrightMeasureSel_tendsto_atBot ha hb (fun x : ℝ => x)
    continuous_id).const_mul (a + b)
  constructor
  · convert hp.sub_const a using 1
    · funext sigma
      exact hid sigma
    · congr 1
      ring
  · convert hn.sub_const a using 1
    · funext sigma
      exact hid sigma
    · congr 1
      ring

end Rhone.Diffusion
