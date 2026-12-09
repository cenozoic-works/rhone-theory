/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.ConditionedFixationLaw
public import Rhone.Diffusion.WrightFisher.ConditionalAbsorptionPolynomial
public import Rhone.Diffusion.WrightFisher.MeanAbsorptionTime
public import Mathlib.Probability.ConditionalProbability

/-!
# Expected first boundary time conditional on neutral fixation -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherDiffusionLaw.integrable_cond_firstBoundaryTime_toReal
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hx : 0 < x) :
    Integrable (fun w => (wfFirstBoundaryTime w).toReal)
      (ProbabilityTheory.cond P wfFirstOneBeforeZero) := by
  have := hP.isProbabilityMeasure
  have hmass : P wfFirstOneBeforeZero = ENNReal.ofReal x :=
    hP.first_one_before_zero_probability
  have hpos : P wfFirstOneBeforeZero ≠ 0 := by
    rw [hmass]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hx)
  exact hP.integrable_firstBoundaryTime_toReal.restrict.smul_measure
    (ENNReal.inv_ne_top.mpr hpos)

theorem IsWrightFisherDiffusionLaw.integral_cond_firstBoundaryTime_polynomialOccupation
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hx : 0 < x) (n : ℕ) :
    (∫ w, (∫ u in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
      (wfConditionalOccupationPolynomial n).eval (w u.toNNReal))
      ∂ProbabilityTheory.cond P wfFirstOneBeforeZero) =
      (wfConditionalAbsorptionPolynomial n).eval x := by
  have := hP.isProbabilityMeasure
  let Q := ProbabilityTheory.cond P wfFirstOneBeforeZero
  have hQ := hP.cond_first_one_isMutationLaw hx
  have := hQ.isProbabilityMeasure
  have hAC : Q ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  let f (w : E) (t : ℝ≥0) := (wfConditionalAbsorptionPolynomial n).eval (w t)
  let g (w : E) (u : ℝ) := (wfConditionalOccupationPolynomial n).eval (w u.toNNReal)
  let J (w : E) (t : ℝ) := ∫ u in (0 : ℝ)..t, g w u
  have hgc : Continuous g.uncurry :=
    (wfConditionalOccupationPolynomial n).continuous.comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hjc : Continuous J.uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hgc
  have hgt : ∀ w, Continuous (g w) := fun w =>
    hgc.comp (continuous_const.prodMk continuous_id)
  have hfinite : ∀ᵐ w ∂Q, τ w ≠ ⊤ := hAC.ae_le
    ((ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)).mono
        fun _ h => h.ne)
  have hzero : (wfConditionalOccupationPolynomial n).eval 1 = 0 ∧
      (wfConditionalAbsorptionPolynomial n).eval 1 = 0 := by
    simp [wfConditionalOccupationPolynomial, wfConditionalAbsorptionPolynomial,
      eval_finsetSum]
  have hafter : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, (τ w).toNNReal ≤ t → w t = 1 := by
    filter_upwards [hfinite, hAC.ae_le hP.boundary_absorbing_ae,
      ProbabilityTheory.ae_cond_mem measurableSet_wfFirstOneBeforeZero] with w hw ha hF
    obtain ⟨t₁, ht₁, hbefore⟩ := hF
    have hnever : ∀ s : ℝ≥0, w s ≠ 0 := by
      intro s hs
      rcases le_total s t₁ with hle | hle
      · exact hbefore s hle hs
      · have hh := ha.2 t₁ s hle ht₁
        rw [hs] at hh
        exact zero_ne_one hh
    have he : τ w ≤ ((τ w).toNNReal : ℝ≥0∞) :=
      le_of_eq (ENNReal.coe_toNNReal hw).symm
    have hh := (wfFirstBoundaryTime_le_iff w (τ w).toNNReal).mp he
    rcases hh with ⟨s, _, hs0⟩ | ⟨s, hs, hs1⟩
    · exact (hnever s hs0).elim
    · have hl := (wfFirstBoundaryTime_le_iff w s).mpr (Or.inr ⟨s, le_rfl, hs1⟩)
      change τ w ≤ (s : ℝ≥0∞) at hl
      rw [← ENNReal.coe_toNNReal hw] at hl
      have hls : (τ w).toNNReal ≤ s := by exact_mod_cast hl
      have heq : s = (τ w).toNNReal := le_antisymm hs hls
      intro t ht
      exact ha.2 s t (heq ▸ ht) hs1
  have hJstable : ∀ᵐ w ∂Q, ∀ T : ℝ, (τ w).toReal ≤ T →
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
          change (wfConditionalOccupationPolynomial n).eval (w u.toNNReal) = 0
          rw [hw _ hle]
          exact hzero.1
        _ = 0 := intervalIntegral.integral_zero
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hgt w).intervalIntegrable (0 : ℝ) (τ w).toReal)
      ((hgt w).intervalIntegrable (τ w).toReal T)
    change J w (τ w).toReal + _ = J w T at he
    rw [hz, add_zero] at he
    exact he.symm
  have hJbound : ∀ w, (∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1) →
      ∀ T : ℝ, 0 ≤ T → ‖J w T‖ ≤ 2 * T := by
    intro w hw T hT
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g w) (a := (0 : ℝ)) (b := T) (C := (2 : ℝ)) (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..T, g w u‖ ≤ 2 * T
      calc
        _ ≤ 2 * |T - 0| := hh
        _ = 2 * T := by rw [sub_zero, abs_of_nonneg hT]
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfConditionalOccupationPolynomial_bounds n (hw _)).2
      · exact (wfConditionalOccupationPolynomial_bounds n (hw _)).1
  have hJτbound : ∀ k : ℕ, ∀ᵐ w ∂Q, ‖J w (k : ℝ)‖ ≤ 2 * (τ w).toReal := by
    intro k
    filter_upwards [hQ.mem, hJstable] with w hw hs
    by_cases hk : (k : ℝ) ≤ (τ w).toReal
    · exact (hJbound w hw _ (by positivity)).trans (by gcongr)
    · rw [hs _ (le_of_not_ge hk)]
      exact hJbound w hw _ ENNReal.toReal_nonneg
  have hJmeas : AEStronglyMeasurable (fun w => J w (τ w).toReal) Q :=
    (hjc.measurable.comp (measurable_id.prodMk
      measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable
  have hJlim : ∀ᵐ w ∂Q, Tendsto (fun k : ℕ => J w (k : ℝ)) atTop
      (𝓝 (J w (τ w).toReal)) := by
    filter_upwards [hJstable] with w hw
    obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toReal
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (hw _ (hk.trans (by exact_mod_cast hm))).symm
  have hFlim : ∀ᵐ w ∂Q, Tendsto (fun k : ℕ => f w (k : ℝ≥0)) atTop (𝓝 0) := by
    filter_upwards [hafter] with w hw
    obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toNNReal
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    change 0 = (wfConditionalAbsorptionPolynomial n).eval (w (m : ℝ≥0))
    rw [hw _ (hk.trans (by exact_mod_cast hm))]
    exact hzero.2.symm
  have hFi : ∀ t, Integrable (fun w : E => f w t) Q := by
    intro t
    refine Integrable.mono' (integrable_const (2 : ℝ))
      ((wfConditionalAbsorptionPolynomial n).continuous.comp
        (continuous_eval_const t)).aestronglyMeasurable ?_
    filter_upwards [hQ.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfConditionalAbsorptionPolynomial_bounds n (hw t)).2
    · exact (wfConditionalAbsorptionPolynomial_bounds n (hw t)).1
  have hJi : ∀ k : ℕ, Integrable (fun w => J w (k : ℝ)) Q := fun k =>
    Integrable.mono' ((hP.integrable_cond_firstBoundaryTime_toReal hx).const_mul 2)
      (hjc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (hJτbound k)
  have hmean : ∀ k : ℕ, (∫ w, f w (k : ℝ≥0) ∂Q) +
      (∫ w, J w (k : ℝ) ∂Q) = (wfConditionalAbsorptionPolynomial n).eval x := by
    intro k
    have hm := hQ.martingale (fun y => (wfConditionalAbsorptionPolynomial n).eval y)
      ⟨wfConditionalAbsorptionPolynomial n, rfl⟩ 0 (k : ℝ≥0) zero_le 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      NNReal.coe_natCast, wfSelectionMutationGenerator_wfConditionalAbsorptionPolynomial,
      intervalIntegral.integral_neg, sub_neg_eq_add] at hm
    have he := integral_add ((hFi (k : ℝ≥0)).sub (hFi 0)) (hJi k)
    have hs := integral_sub (hFi (k : ℝ≥0)) (hFi 0)
    simp only [Pi.sub_apply] at he hs
    change (∫ w, f w (k : ℝ≥0) - f w 0 + J w (k : ℝ) ∂Q) = 0 at hm
    rw [he, hs] at hm
    have hx : (∫ w, f w 0 ∂Q) = (wfConditionalAbsorptionPolynomial n).eval x := by
      calc
        _ = ∫ _w : E, (wfConditionalAbsorptionPolynomial n).eval x ∂Q :=
          integral_congr_ae (hQ.start.mono fun w hw =>
            congrArg (fun y => (wfConditionalAbsorptionPolynomial n).eval y) hw)
        _ = (wfConditionalAbsorptionPolynomial n).eval x := by
          simpa only [probReal_univ, one_smul] using
            (integral_const (μ := Q) ((wfConditionalAbsorptionPolynomial n).eval x))
    rw [hx] at hm
    linarith
  have hFbound : ∀ k : ℕ, ∀ᵐ w ∂Q, ‖f w (k : ℝ≥0)‖ ≤ (2 : ℝ) := by
    intro k
    filter_upwards [hQ.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfConditionalAbsorptionPolynomial_bounds n (hw _)).2
    · exact (wfConditionalAbsorptionPolynomial_bounds n (hw _)).1
  have hLF := tendsto_integral_of_dominated_convergence (fun _ : E => (2 : ℝ))
    (fun k => (hFi (k : ℝ≥0)).aestronglyMeasurable) (integrable_const _) hFbound hFlim
  have hLJ := tendsto_integral_of_dominated_convergence (fun w => 2 * (τ w).toReal)
    (fun k => (hJi k).aestronglyMeasurable)
    ((hP.integrable_cond_firstBoundaryTime_toReal hx).const_mul 2)
    hJτbound hJlim
  have hL := hLF.add hLJ
  simp only [integral_zero, zero_add] at hL
  have he := tendsto_nhds_unique hL
    (show Tendsto (fun k : ℕ => (∫ w, f w (k : ℝ≥0) ∂Q) +
      (∫ w, J w (k : ℝ) ∂Q)) atTop (𝓝 ((wfConditionalAbsorptionPolynomial n).eval x)) from
      by simpa only [hmean] using tendsto_const_nhds)
  exact he

/-- Source: durrett2008, sec. 7.9, Thm 7.17, eq. (7.55), p. 288. -/
theorem IsWrightFisherDiffusionLaw.lintegral_cond_firstBoundaryTime
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hx : 0 < x) :
    (∫⁻ w, wfFirstBoundaryTime w
      ∂ProbabilityTheory.cond P wfFirstOneBeforeZero) =
      ENNReal.ofReal (-2 * (1 - x) * Real.log (1 - x) / x) := by
  let Q := ProbabilityTheory.cond P wfFirstOneBeforeZero
  have hQ := hP.cond_first_one_isMutationLaw hx
  have := hQ.isProbabilityMeasure
  have hAC : Q ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  let g (n : ℕ) (w : E) (u : ℝ) :=
    (wfConditionalOccupationPolynomial n).eval (w u.toNNReal)
  let J (n : ℕ) (w : E) (t : ℝ) := ∫ u in (0 : ℝ)..t, g n w u
  have hgc : ∀ n, Continuous (g n).uncurry := fun n =>
    (wfConditionalOccupationPolynomial n).continuous.comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hjc : ∀ n, Continuous (J n).uncurry := fun n =>
    intervalIntegral.continuous_parametric_primitive_of_continuous (hgc n)
  have hgt : ∀ n w, Continuous (g n w) := fun n w =>
    (hgc n).comp (continuous_const.prodMk continuous_id)
  have hfinite : ∀ᵐ w ∂Q, τ w ≠ ⊤ := hAC.ae_le
    ((ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)).mono
        fun _ h => h.ne)
  have hbound : ∀ n, ∀ᵐ w ∂Q, ‖J n w (τ w).toReal‖ ≤ 2 * (τ w).toReal := by
    intro n
    filter_upwards [hQ.mem] with w hw
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g n w) (a := (0 : ℝ)) (b := (τ w).toReal) (C := (2 : ℝ))
      (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..(τ w).toReal, g n w u‖ ≤ 2 * (τ w).toReal
      calc
        _ ≤ 2 * |(τ w).toReal - 0| := hh
        _ = 2 * (τ w).toReal := by
          rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfConditionalOccupationPolynomial_bounds n (hw _)).2
      · exact (wfConditionalOccupationPolynomial_bounds n (hw _)).1
  have hmeas : ∀ n, AEStronglyMeasurable (fun w => J n w (τ w).toReal) Q := fun n =>
    ((hjc n).measurable.comp (measurable_id.prodMk
      measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable
  have hlim : ∀ᵐ w ∂Q, Tendsto (fun n => J n w (τ w).toReal) atTop
      (𝓝 ((τ w).toReal)) := by
    filter_upwards [hQ.mem, hfinite] with w hw hf
    have ho : (∫ u in (0 : ℝ)..(τ w).toReal,
        (Iio (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) =
        (τ w).toReal := by
      calc
        _ = ∫ _u in (0 : ℝ)..(τ w).toReal, (1 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le ENNReal.toReal_nonneg
          intro u hu
          have hult : u.toNNReal < (τ w).toNNReal := by
            change (u.toNNReal : ℝ) < (τ w).toReal
            rw [Real.coe_toNNReal u hu.1.le]
            exact hu.2
          have hn : w u.toNNReal ≠ 1 := by
            intro hh
            have hl := (wfFirstBoundaryTime_le_iff w u.toNNReal).mpr
              (Or.inr ⟨u.toNNReal, le_rfl, hh⟩)
            change τ w ≤ (u.toNNReal : ℝ≥0∞) at hl
            rw [← ENNReal.coe_toNNReal hf] at hl
            have hle : (τ w).toNNReal ≤ u.toNNReal := by exact_mod_cast hl
            exact (not_le_of_gt hult) hle
          exact indicator_of_mem (show w u.toNNReal ∈ Iio (1 : ℝ) from
            lt_of_le_of_ne (hw _).2 hn) _
        _ = (τ w).toReal := by simp
    have hc : Tendsto (fun n => J n w (τ w).toReal) atTop
        (𝓝 (∫ u in (0 : ℝ)..(τ w).toReal,
          (Iio (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => (2 : ℝ))
      · exact Eventually.of_forall fun n => (hgt n w).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact (wfConditionalOccupationPolynomial_bounds n (hw _)).2
          · exact (wfConditionalOccupationPolynomial_bounds n (hw _)).1
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun u _ => tendsto_wfConditionalOccupationPolynomial_eval (hw _)
    simpa only [ho] using hc
  have hL := tendsto_integral_of_dominated_convergence (fun w => 2 * (τ w).toReal)
    hmeas ((hP.integrable_cond_firstBoundaryTime_toReal hx).const_mul 2) hbound hlim
  have hLn := tendsto_wfConditionalAbsorptionPolynomial_eval ⟨hx, hP.start_mem.2⟩
  have he : (∫ w, (τ w).toReal ∂Q) =
      -2 * (1 - x) * Real.log (1 - x) / x := by
    apply tendsto_nhds_unique hL
    exact hLn.congr' (Eventually.of_forall fun n =>
      (hP.integral_cond_firstBoundaryTime_polynomialOccupation hx n).symm)
  have hi := ofReal_integral_eq_lintegral_ofReal (hP.integrable_cond_firstBoundaryTime_toReal hx)
    (ae_of_all _ fun w => ENNReal.toReal_nonneg (a := τ w))
  have hl : (∫⁻ w, ENNReal.ofReal ((τ w).toReal) ∂Q) = ∫⁻ w, τ w ∂Q :=
    lintegral_congr_ae (hfinite.mono fun w hw => ENNReal.ofReal_toReal hw)
  rw [he, hl] at hi
  exact hi.symm

/-- Source: durrett2008, sec. 7.9, Thm 7.17, eq. (7.55), p. 288. -/
theorem IsWrightFisherDiffusionLaw.integral_cond_firstBoundaryTime_toReal
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hx : 0 < x) :
    (∫ w, (wfFirstBoundaryTime w).toReal
      ∂ProbabilityTheory.cond P wfFirstOneBeforeZero) =
      -2 * (1 - x) * Real.log (1 - x) / x := by
  have hAC : ProbabilityTheory.cond P wfFirstOneBeforeZero ≪ P :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hf : ∀ᵐ w ∂ProbabilityTheory.cond P wfFirstOneBeforeZero,
      wfFirstBoundaryTime w < ⊤ := hAC.ae_le
    (ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le))
  have hn : 0 ≤ -2 * (1 - x) * Real.log (1 - x) / x := by
    exact ge_of_tendsto
      (tendsto_wfConditionalAbsorptionPolynomial_eval ⟨hx, hP.start_mem.2⟩)
      (Eventually.of_forall fun n =>
        (wfConditionalAbsorptionPolynomial_bounds n hP.start_mem).1)
  rw [integral_toReal measurable_wfFirstBoundaryTime.aemeasurable hf,
    hP.lintegral_cond_firstBoundaryTime hx, ENNReal.toReal_ofReal hn]

end Rhone.Diffusion
