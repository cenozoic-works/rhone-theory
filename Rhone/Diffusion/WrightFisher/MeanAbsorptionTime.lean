/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.Boundary.BoundaryTimeOccupation
public import Rhone.Diffusion.WrightFisher.BoundaryAbsorption
public import Rhone.Diffusion.WrightFisher.AbsorptionEntropy
public import Rhone.Diffusion.KimuraOhtaAbsorption
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Expected first boundary time of the neutral Wright–Fisher law -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherDiffusionLaw.lintegral_firstBoundaryTime_le
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    (∫⁻ w, wfFirstBoundaryTime w ∂P) ≤ 2 := by
  have := hP.isProbabilityMeasure
  let Z (n : ℕ) (w : C(ℝ≥0, ℝ)) := min (n : ℝ≥0∞) (wfFirstBoundaryTime w)
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    measurable_const.min measurable_wfFirstBoundaryTime
  have hZf : ∀ n w, Z n w ≠ ⊤ := fun n w => ne_top_of_le_ne_top
    (by finiteness) (min_le_left _ _)
  have hZi : ∀ n, Integrable (fun w => (Z n w).toReal) P := by
    intro n
    refine Integrable.mono' (integrable_const (n : ℝ))
      (hZm n).ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (by finiteness : (n : ℝ≥0∞) ≠ ⊤) (min_le_left _ _)
  have hreal : ∀ n, (fun w => (Z n w).toReal) =ᵐ[P]
      wfInteriorOccupation (n : ℝ≥0) := by
    intro n
    filter_upwards [hP.mem, hP.boundary_absorbing_ae] with w hw ha
    have he := wfInteriorOccupation_eq_min_firstBoundaryTime w hw ha (n : ℝ≥0)
    have hn : 0 ≤ wfInteriorOccupation (n : ℝ≥0) w :=
      intervalIntegral.integral_nonneg_of_forall (by positivity) fun u =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hh := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal hn, ENNReal.coe_natCast, Z] using hh.symm
  have hb : ∀ n, (∫⁻ w, Z n w ∂P) ≤ 2 := by
    intro n
    have he := ofReal_integral_eq_lintegral_ofReal (hZi n)
      (ae_of_all _ fun w => ENNReal.toReal_nonneg (a := Z n w))
    simp only [ENNReal.ofReal_toReal (hZf n _)] at he
    rw [← he, integral_congr_ae (hreal n)]
    exact (ENNReal.ofReal_le_ofReal (hP.interiorOccupation_le (n : ℝ≥0))).trans_eq
      (by norm_num)
  have hs : ∀ w, (⨆ n, Z n w) = wfFirstBoundaryTime w := by
    intro w
    change (⨆ n : ℕ, (n : ℝ≥0∞) ⊓ wfFirstBoundaryTime w) = _
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  have hm : Monotone Z := by
    intro n m hnm w
    exact min_le_min (by exact_mod_cast hnm) le_rfl
  calc
    _ = ∫⁻ w, ⨆ n, Z n w ∂P := by simp only [hs]
    _ = ⨆ n, ∫⁻ w, Z n w ∂P := lintegral_iSup hZm hm
    _ ≤ 2 := iSup_le hb

theorem IsWrightFisherDiffusionLaw.integrable_firstBoundaryTime_toReal
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    Integrable (fun w => (wfFirstBoundaryTime w).toReal) P := by
  exact integrable_toReal_of_lintegral_ne_top measurable_wfFirstBoundaryTime.aemeasurable
    (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)

theorem IsWrightFisherDiffusionLaw.integral_firstBoundaryTime_polynomialOccupation
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) :
    (∫ w, (∫ u in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
      (wfInteriorPolynomial (n + 1)).eval (w u.toNNReal)) ∂P) =
      (wfAbsorptionPolynomial n).eval x := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  let f (w : E) (t : ℝ≥0) := (wfAbsorptionPolynomial n).eval (w t)
  let g (w : E) (u : ℝ) := (wfInteriorPolynomial (n + 1)).eval (w u.toNNReal)
  let J (w : E) (t : ℝ) := ∫ u in (0 : ℝ)..t, g w u
  have hgc : Continuous g.uncurry :=
    (wfInteriorPolynomial (n + 1)).continuous.comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hjc : Continuous J.uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hgc
  have hgt : ∀ w, Continuous (g w) := fun w =>
    hgc.comp (continuous_const.prodMk continuous_id)
  have hfinite : ∀ᵐ w ∂P, τ w ≠ ⊤ :=
    (ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)).mono
        fun _ h => h.ne
  have hzero : ∀ t : ℝ, t = 0 ∨ t = 1 →
      (wfInteriorPolynomial (n + 1)).eval t = 0 ∧
      (wfAbsorptionPolynomial n).eval t = 0 := by
    intro t ht
    rcases ht with rfl | rfl <;>
      simp [wfInteriorPolynomial, wfAbsorptionPolynomial, eval_finsetSum]
  have hafter : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (τ w).toNNReal ≤ t → w t = 0 ∨ w t = 1 := by
    filter_upwards [hfinite, hP.boundary_absorbing_ae] with w hw ha
    have he : τ w ≤ ((τ w).toNNReal : ℝ≥0∞) :=
      le_of_eq (ENNReal.coe_toNNReal hw).symm
    have hh := (wfFirstBoundaryTime_le_iff w (τ w).toNNReal).mp he
    rcases hh with ⟨s, hs, hs0⟩ | ⟨s, hs, hs1⟩
    · have hl := (wfFirstBoundaryTime_le_iff w s).mpr (Or.inl ⟨s, le_rfl, hs0⟩)
      change τ w ≤ (s : ℝ≥0∞) at hl
      rw [← ENNReal.coe_toNNReal hw] at hl
      have hls : (τ w).toNNReal ≤ s := by exact_mod_cast hl
      have heq : s = (τ w).toNNReal := le_antisymm hs hls
      intro t ht
      exact Or.inl (ha.1 s t (heq ▸ ht) hs0)
    · have hl := (wfFirstBoundaryTime_le_iff w s).mpr (Or.inr ⟨s, le_rfl, hs1⟩)
      change τ w ≤ (s : ℝ≥0∞) at hl
      rw [← ENNReal.coe_toNNReal hw] at hl
      have hls : (τ w).toNNReal ≤ s := by exact_mod_cast hl
      have heq : s = (τ w).toNNReal := le_antisymm hs hls
      intro t ht
      exact Or.inr (ha.2 s t (heq ▸ ht) hs1)
  have hJstable : ∀ᵐ w ∂P, ∀ T : ℝ, (τ w).toReal ≤ T →
      J w T = J w (τ w).toReal := by
    filter_upwards [hafter] with w hw
    intro T hT
    have hz : (∫ u in (τ w).toReal..T, g w u) = 0 := by
      calc
        _ = ∫ _u in (τ w).toReal..T, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hT] at hu
          have hle : (τ w).toNNReal ≤ u.toNNReal := by
            change (τ w).toReal ≤ (u.toNNReal : ℝ)
            exact hu.1.trans (Real.le_coe_toNNReal u)
          exact (hzero _ (hw _ hle)).1
        _ = 0 := intervalIntegral.integral_zero
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hgt w).intervalIntegrable (0 : ℝ) (τ w).toReal)
      ((hgt w).intervalIntegrable (τ w).toReal T)
    change J w (τ w).toReal + _ = J w T at he
    rw [hz, add_zero] at he
    exact he.symm
  have hJbound : ∀ w, (∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1) →
      ∀ T : ℝ, 0 ≤ T → ‖J w T‖ ≤ T := by
    intro w hw T hT
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g w) (a := (0 : ℝ)) (b := T) (C := (1 : ℝ)) (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..T, g w u‖ ≤ T
      calc
        _ ≤ 1 * |T - 0| := hh
        _ = T := by rw [one_mul, sub_zero]; exact abs_of_nonneg hT
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
  have hJτbound : ∀ k : ℕ, ∀ᵐ w ∂P, ‖J w (k : ℝ)‖ ≤ (τ w).toReal := by
    intro k
    filter_upwards [hP.mem, hJstable] with w hw hs
    by_cases hk : (k : ℝ) ≤ (τ w).toReal
    · exact (hJbound w hw _ (by positivity)).trans hk
    · rw [hs _ (le_of_not_ge hk)]
      exact hJbound w hw _ ENNReal.toReal_nonneg
  have hJmeas : AEStronglyMeasurable (fun w => J w (τ w).toReal) P :=
    (hjc.measurable.comp (measurable_id.prodMk
      measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable
  have hJlim : ∀ᵐ w ∂P, Tendsto (fun k : ℕ => J w (k : ℝ)) atTop
      (𝓝 (J w (τ w).toReal)) := by
    filter_upwards [hJstable] with w hw
    obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toReal
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (hw _ (hk.trans (by exact_mod_cast hm))).symm
  have hFlim : ∀ᵐ w ∂P, Tendsto (fun k : ℕ => f w (k : ℝ≥0)) atTop (𝓝 0) := by
    filter_upwards [hafter] with w hw
    obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toNNReal
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (hzero _ (hw _ (hk.trans (by exact_mod_cast hm)))).2.symm
  have hFi : ∀ t, Integrable (fun w : E => f w t) P := by
    intro t
    refine Integrable.mono' (integrable_const (2 : ℝ))
      ((wfAbsorptionPolynomial n).continuous.comp
        (continuous_eval_const t)).aestronglyMeasurable ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfAbsorptionPolynomial_bounds n (hw t)).2
    · exact (wfAbsorptionPolynomial_bounds n (hw t)).1
  have hJi : ∀ k : ℕ, Integrable (fun w => J w (k : ℝ)) P := fun k =>
    Integrable.mono' hP.integrable_firstBoundaryTime_toReal
      (hjc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (hJτbound k)
  have hmean : ∀ k : ℕ, (∫ w, f w (k : ℝ≥0) ∂P) +
      (∫ w, J w (k : ℝ) ∂P) = (wfAbsorptionPolynomial n).eval x := by
    intro k
    have hm := hP.martingale (fun y => (wfAbsorptionPolynomial n).eval y)
      ⟨wfAbsorptionPolynomial n, rfl⟩ 0 (k : ℝ≥0) zero_le 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      NNReal.coe_natCast, wfGenerator_wfAbsorptionPolynomial,
      intervalIntegral.integral_neg, sub_neg_eq_add] at hm
    have he := integral_add ((hFi (k : ℝ≥0)).sub (hFi 0)) (hJi k)
    have hs := integral_sub (hFi (k : ℝ≥0)) (hFi 0)
    simp only [Pi.sub_apply] at he hs
    change (∫ w, f w (k : ℝ≥0) - f w 0 + J w (k : ℝ) ∂P) = 0 at hm
    rw [he, hs] at hm
    have hx : (∫ w, f w 0 ∂P) = (wfAbsorptionPolynomial n).eval x := by
      calc
        _ = ∫ _w : E, (wfAbsorptionPolynomial n).eval x ∂P :=
          integral_congr_ae (hP.start.mono fun w hw =>
            congrArg (fun y => (wfAbsorptionPolynomial n).eval y) hw)
        _ = (wfAbsorptionPolynomial n).eval x := by
          simpa only [probReal_univ, one_smul] using
            (integral_const (μ := P) ((wfAbsorptionPolynomial n).eval x))
    rw [hx] at hm
    linarith
  have hFbound : ∀ k : ℕ, ∀ᵐ w ∂P, ‖f w (k : ℝ≥0)‖ ≤ (2 : ℝ) := by
    intro k
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfAbsorptionPolynomial_bounds n (hw _)).2
    · exact (wfAbsorptionPolynomial_bounds n (hw _)).1
  have hLF := tendsto_integral_of_dominated_convergence (fun _ : E => (2 : ℝ))
    (fun k => (hFi (k : ℝ≥0)).aestronglyMeasurable) (integrable_const _) hFbound hFlim
  have hLJ := tendsto_integral_of_dominated_convergence (fun w => (τ w).toReal)
    (fun k => (hJi k).aestronglyMeasurable) hP.integrable_firstBoundaryTime_toReal
    hJτbound hJlim
  have hL := hLF.add hLJ
  simp only [integral_zero, zero_add] at hL
  have he := tendsto_nhds_unique hL
    (show Tendsto (fun k : ℕ => (∫ w, f w (k : ℝ≥0) ∂P) +
      (∫ w, J w (k : ℝ) ∂P)) atTop (𝓝 ((wfAbsorptionPolynomial n).eval x)) from
      by simpa only [hmean] using tendsto_const_nhds)
  exact he

theorem IsWrightFisherDiffusionLaw.lintegral_firstBoundaryTime
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    (∫⁻ w, wfFirstBoundaryTime w ∂P) =
      ENNReal.ofReal (neutralAbsorptionTime x) := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  let g (n : ℕ) (w : E) (u : ℝ) :=
    (wfInteriorPolynomial (n + 1)).eval (w u.toNNReal)
  let J (n : ℕ) (w : E) (t : ℝ) := ∫ u in (0 : ℝ)..t, g n w u
  have hgc : ∀ n, Continuous (g n).uncurry := fun n =>
    (wfInteriorPolynomial (n + 1)).continuous.comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hjc : ∀ n, Continuous (J n).uncurry := fun n =>
    intervalIntegral.continuous_parametric_primitive_of_continuous (hgc n)
  have hgt : ∀ n w, Continuous (g n w) := fun n w =>
    (hgc n).comp (continuous_const.prodMk continuous_id)
  have hfinite : ∀ᵐ w ∂P, τ w ≠ ⊤ :=
    (ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)).mono
        fun _ h => h.ne
  have hbound : ∀ n, ∀ᵐ w ∂P, ‖J n w (τ w).toReal‖ ≤ (τ w).toReal := by
    intro n
    filter_upwards [hP.mem] with w hw
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g n w) (a := (0 : ℝ)) (b := (τ w).toReal) (C := (1 : ℝ))
      (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..(τ w).toReal, g n w u‖ ≤ (τ w).toReal
      calc
        _ ≤ 1 * |(τ w).toReal - 0| := hh
        _ = (τ w).toReal := by
          rw [one_mul, sub_zero]
          exact abs_of_nonneg ENNReal.toReal_nonneg
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
  have hmeas : ∀ n, AEStronglyMeasurable (fun w => J n w (τ w).toReal) P := fun n =>
    ((hjc n).measurable.comp (measurable_id.prodMk
      measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => J n w (τ w).toReal) atTop
      (𝓝 ((τ w).toReal)) := by
    filter_upwards [hP.mem, hP.boundary_absorbing_ae, hfinite] with w hw ha hf
    have ho : wfInteriorOccupation (τ w).toNNReal w = (τ w).toReal := by
      have he := wfInteriorOccupation_eq_min_firstBoundaryTime w hw ha (τ w).toNNReal
      change ENNReal.ofReal (wfInteriorOccupation (τ w).toNNReal w) =
        min ((τ w).toNNReal : ℝ≥0∞) (τ w) at he
      rw [ENNReal.coe_toNNReal hf, min_self] at he
      have hn : 0 ≤ wfInteriorOccupation (τ w).toNNReal w :=
        intervalIntegral.integral_nonneg_of_forall (by positivity) fun u =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hh := congrArg ENNReal.toReal he
      simpa only [ENNReal.toReal_ofReal hn] using hh
    have hc : Tendsto (fun n => J n w (τ w).toReal) atTop
        (𝓝 (wfInteriorOccupation (τ w).toNNReal w)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => (1 : ℝ))
      · exact Eventually.of_forall fun n => (hgt n w).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
          · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun u _ => tendsto_wfInteriorPolynomial_eval (hw _)
    simpa only [ho] using hc
  have hL := tendsto_integral_of_dominated_convergence (fun w => (τ w).toReal)
    hmeas hP.integrable_firstBoundaryTime_toReal hbound hlim
  have hLn := tendsto_wfAbsorptionPolynomial_eval hP.start_mem
  have he : (∫ w, (τ w).toReal ∂P) = neutralAbsorptionTime x := by
    apply tendsto_nhds_unique hL
    change Tendsto (fun n => (wfAbsorptionPolynomial n).eval x) atTop
      (𝓝 (neutralAbsorptionTime x)) at hLn
    exact hLn.congr' (Eventually.of_forall fun n =>
      (hP.integral_firstBoundaryTime_polynomialOccupation n).symm)
  have hi := ofReal_integral_eq_lintegral_ofReal hP.integrable_firstBoundaryTime_toReal
    (ae_of_all _ fun w => ENNReal.toReal_nonneg (a := τ w))
  have hl : (∫⁻ w, ENNReal.ofReal ((τ w).toReal) ∂P) = ∫⁻ w, τ w ∂P :=
    lintegral_congr_ae (hfinite.mono fun w hw => ENNReal.ofReal_toReal hw)
  rw [he, hl] at hi
  exact hi.symm

theorem IsWrightFisherDiffusionLaw.integral_firstBoundaryTime_toReal
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    (∫ w, (wfFirstBoundaryTime w).toReal ∂P) = neutralAbsorptionTime x := by
  have hf : ∀ᵐ w ∂P, wfFirstBoundaryTime w < ⊤ :=
    ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)
  have hn : 0 ≤ neutralAbsorptionTime x := by
    exact ge_of_tendsto (tendsto_wfAbsorptionPolynomial_eval hP.start_mem)
      (Eventually.of_forall fun n => (wfAbsorptionPolynomial_bounds n hP.start_mem).1)
  rw [integral_toReal measurable_wfFirstBoundaryTime.aemeasurable hf,
    hP.lintegral_firstBoundaryTime, ENNReal.toReal_ofReal hn]

end Rhone.Diffusion
