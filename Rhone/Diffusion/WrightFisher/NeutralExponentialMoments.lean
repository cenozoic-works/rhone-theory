/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module
public import Rhone.Diffusion.WrightFisher.MeanAbsorptionTime
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Actual neutral absorption exponential moments -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction
theorem entropy_bounds {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    neutralAbsorptionTime z ∈ Icc (0 : ℝ) (2 * Real.log 2) := by
  have he : neutralAbsorptionTime z = 2 * Real.binEntropy z := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [neutralAbsorptionTime, Real.negMulLog_eq_neg]
    ring
  rw [he]
  constructor
  · exact mul_nonneg (by norm_num) (Real.binEntropy_nonneg hz.1 hz.2)
  · exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (by norm_num)
theorem neutral_residual
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (T : ℝ≥0) :
    (∫ w, max ((wfFirstBoundaryTime w).toReal - (T : ℝ)) 0 ∂P) =
      ∫ w, neutralAbsorptionTime (w T) ∂P := by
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
  have hJi (n : ℕ) : Integrable (fun w => J n w T) P := by
    refine Integrable.of_bound
      ((hjc n).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable T ?_
    filter_upwards [hP.mem] with w hw
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := g n w) (a := (0 : ℝ)) (b := T) (C := (1 : ℝ)) (fun u _ => ?_)
    · simpa only [one_mul, sub_zero, abs_of_nonneg T.coe_nonneg] using hh
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
  have hFi (n : ℕ) (t : ℝ≥0) :
      Integrable (fun w : E => (wfAbsorptionPolynomial n).eval (w t)) P := by
    refine Integrable.of_bound
      ((wfAbsorptionPolynomial n).continuous.comp
        (continuous_eval_const t)).aestronglyMeasurable 2 ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfAbsorptionPolynomial_bounds n (hw t)).2
    · exact (wfAbsorptionPolynomial_bounds n (hw t)).1
  have hmean (n : ℕ) :
      (∫ w : E, (wfAbsorptionPolynomial n).eval (w T) ∂P) +
      (∫ w, J n w T ∂P) = (wfAbsorptionPolynomial n).eval x := by
    have hm := hP.martingale (fun y => (wfAbsorptionPolynomial n).eval y)
      ⟨wfAbsorptionPolynomial n, rfl⟩ 0 T zero_le 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      wfGenerator_wfAbsorptionPolynomial,
      intervalIntegral.integral_neg, sub_neg_eq_add] at hm
    have he := integral_add ((hFi n T).sub (hFi n 0)) (hJi n)
    have hs := integral_sub (hFi n T) (hFi n 0)
    simp only [Pi.sub_apply] at he hs
    change (∫ w : E, (wfAbsorptionPolynomial n).eval (w T) -
      (wfAbsorptionPolynomial n).eval (w 0) + J n w T ∂P) = 0 at hm
    rw [he, hs] at hm
    have hx : (∫ w : E, (wfAbsorptionPolynomial n).eval (w 0) ∂P) =
        (wfAbsorptionPolynomial n).eval x := by
      rw [integral_congr_ae (hP.start.mono fun w hw =>
        congrArg (fun y => (wfAbsorptionPolynomial n).eval y) hw)]
      simp
    rw [hx] at hm
    linarith
  have hJlim : ∀ᵐ w ∂P, Tendsto (fun n => J n w T) atTop
      (𝓝 (min (T : ℝ) (τ w).toReal)) := by
    filter_upwards [hP.mem, hP.boundary_absorbing_ae, hfinite] with w hw ha hf
    have he := wfInteriorOccupation_eq_min_firstBoundaryTime w hw ha T
    have hn : 0 ≤ wfInteriorOccupation T w :=
      intervalIntegral.integral_nonneg_of_forall T.coe_nonneg fun u =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hrepr : ENNReal.ofReal (wfInteriorOccupation T w) =
        ENNReal.ofReal (min (T : ℝ) (τ w).toReal) := by
      simpa only [ENNReal.ofReal_min, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal hf] using he
    have hocc : wfInteriorOccupation T w = min (T : ℝ) (τ w).toReal := by
      have hh := congrArg ENNReal.toReal hrepr
      simpa only [ENNReal.toReal_ofReal hn,
        ENNReal.toReal_ofReal (le_min T.coe_nonneg ENNReal.toReal_nonneg)] using hh
    have hl : Tendsto (fun n => J n w T) atTop (𝓝 (wfInteriorOccupation T w)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => (1 : ℝ))
      · exact Eventually.of_forall fun n => (hgt n w).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
          · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun u _ => tendsto_wfInteriorPolynomial_eval (hw _)
    simpa only [hocc] using hl
  have hLF := tendsto_integral_of_dominated_convergence (fun _ : E => (2 : ℝ))
    (fun n => (hFi n T).aestronglyMeasurable) (integrable_const _)
    (fun n => hP.mem.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (wfAbsorptionPolynomial_bounds n (hw T)).1]
      exact (wfAbsorptionPolynomial_bounds n (hw T)).2)
    (hP.mem.mono fun w hw => tendsto_wfAbsorptionPolynomial_eval (hw T))
  have hLJ := tendsto_integral_of_dominated_convergence (fun _ : E => (T : ℝ))
    (fun n => (hJi n).aestronglyMeasurable) (integrable_const _)
    (fun n => hP.mem.mono fun w hw => by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := g n w) (a := (0 : ℝ)) (b := T) (C := (1 : ℝ)) (fun u _ => ?_)
      · simpa only [one_mul, sub_zero, abs_of_nonneg T.coe_nonneg] using hh
      · rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).2
        · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hw _)).1)
    hJlim
  have hid := tendsto_nhds_unique (hLF.add hLJ)
    ((tendsto_wfAbsorptionPolynomial_eval hP.start_mem).congr'
      (Eventually.of_forall fun n => (hmean n).symm))
  change (∫ w : E, neutralAbsorptionTime (w T) ∂P) +
    (∫ w : E, min (T : ℝ) (τ w).toReal ∂P) = neutralAbsorptionTime x at hid
  have hmini : Integrable (fun w : E => min (T : ℝ) (τ w).toReal) P := by
    refine Integrable.of_bound
      (measurable_const.min measurable_wfFirstBoundaryTime.ennreal_toReal).aestronglyMeasurable T ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min T.coe_nonneg ENNReal.toReal_nonneg)]
      exact min_le_left _ _
  have heq : (fun w : E => max ((τ w).toReal - (T : ℝ)) 0) =
      fun w : E => (τ w).toReal - min (T : ℝ) (τ w).toReal := by
    funext w
    rcases le_total (T : ℝ) (τ w).toReal with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
  rw [heq, integral_sub hP.integrable_firstBoundaryTime_toReal hmini,
    hP.integral_firstBoundaryTime_toReal]
  linarith
theorem neutral_residual_bound
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ w, ENNReal.ofReal (max ((wfFirstBoundaryTime w).toReal - s) 0) ∂P) ≤
      ENNReal.ofReal (2 * Real.log 2) * P {w | s < (wfFirstBoundaryTime w).toReal} := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  have hfinite : ∀ᵐ w ∂P, τ w ≠ ⊤ :=
    (ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)).mono
        fun _ h => h.ne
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
  have hVi : Integrable (fun w : E => neutralAbsorptionTime (w s.toNNReal)) P := by
    refine Integrable.of_bound
      (continuous_neutralAbsorptionTime.comp (continuous_eval_const _)).aestronglyMeasurable
      (2 * Real.log 2) ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (entropy_bounds (hw _)).1]
    exact (entropy_bounds (hw _)).2
  have hRi : Integrable (fun w : E => max ((τ w).toReal - s) 0) P := by
    refine Integrable.mono' hP.integrable_firstBoundaryTime_toReal
      ((measurable_wfFirstBoundaryTime.ennreal_toReal.sub measurable_const).max
        measurable_const).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ hs) ENNReal.toReal_nonneg
  have hid := neutral_residual hP s.toNNReal
  rw [Real.coe_toNNReal s hs] at hid
  rw [← ofReal_integral_eq_lintegral_ofReal hRi
    (ae_of_all _ fun _ => le_max_right _ _), hid,
    ofReal_integral_eq_lintegral_ofReal hVi
      (hP.mem.mono fun w hw => (entropy_bounds (hw _)).1)]
  calc
    _ ≤ ∫⁻ w : E, ({w : E | s < (τ w).toReal}).indicator
        (fun _ => ENNReal.ofReal (2 * Real.log 2)) w ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hP.mem, hafter] with w hw ha
      by_cases ht : s < (τ w).toReal
      · rw [indicator_of_mem (show w ∈ {w : E | s < (τ w).toReal} from ht)]
        exact ENNReal.ofReal_le_ofReal (entropy_bounds (hw _)).2
      · rw [indicator_of_notMem (show w ∉ {w : E | s < (τ w).toReal} from ht)]
        have hh : (τ w).toNNReal ≤ s.toNNReal := by
          change (τ w).toReal ≤ (s.toNNReal : ℝ)
          exact (le_of_not_gt ht).trans (Real.le_coe_toNNReal s)
        rcases ha _ hh with h | h
        · simp only [h, neutralAbsorptionTime_zero, ENNReal.ofReal_zero, le_refl]
        · simp only [h, neutralAbsorptionTime_one, ENNReal.ofReal_zero, le_refl]
    _ = _ := by
      rw [lintegral_indicator (measurableSet_lt measurable_const
        measurable_wfFirstBoundaryTime.ennreal_toReal), setLIntegral_const, mul_comm]
theorem triangle_pow (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t)^n *
      ENNReal.ofReal (max (a-t) 0)) =
        ENNReal.ofReal (a^(n+2) / (((n : ℝ)+1)*((n : ℝ)+2))) := by
  have hcut : (Ioi (0 : ℝ)).indicator (fun t => (ENNReal.ofReal t)^n *
      ENNReal.ofReal (max (a-t) 0)) =
      (Ioc (0 : ℝ) a).indicator (fun t => ENNReal.ofReal (t^n*(a-t))) := by
    funext t
    by_cases ht : 0 < t
    · by_cases hta : t ≤ a
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
          indicator_of_mem (show t ∈ Ioc (0 : ℝ) a from ⟨ht, hta⟩),
          max_eq_left (sub_nonneg.mpr hta), ENNReal.ofReal_mul (pow_nonneg ht.le n),
          ENNReal.ofReal_pow ht.le]
      · have hat : a ≤ t := le_of_not_ge hta
        have hn : t ∉ Ioc (0 : ℝ) a := fun hh => hta hh.2
        simp only [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), indicator_of_notMem hn,
          max_eq_right (sub_nonpos.mpr hat), ENNReal.ofReal_zero, mul_zero]
    · have hn : t ∉ Ioc (0 : ℝ) a := fun hh => ht hh.1
      rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), indicator_of_notMem hn]
  rw [← lintegral_indicator measurableSet_Ioi, hcut,
    lintegral_indicator measurableSet_Ioc]
  have hi : Integrable (fun t : ℝ => t^n*(a-t)) (volume.restrict (Ioc 0 a)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      ((continuous_id.pow n |>.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 a)
  have hn : ∀ᵐ t ∂volume.restrict (Ioc 0 a), 0 ≤ t^n*(a-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  rw [← intervalIntegral.integral_of_le ha]
  have he : (fun t : ℝ => t^n*(a-t)) = fun t => a*t^n - t^(n+1) := by
    funext t
    rw [pow_succ]
    ring
  rw [he, intervalIntegral.integral_sub
    (f := fun t : ℝ => a*t^n) (g := fun t : ℝ => t^(n+1))
    (((continuous_id.pow n).intervalIntegrable 0 a).const_mul a)
      ((continuous_id.pow (n+1)).intervalIntegrable 0 a),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [zero_pow (by omega : n+1 ≠ 0), zero_pow (by omega : n+1+1 ≠ 0),
    sub_zero, Nat.cast_add, Nat.cast_one]
  have h1 : (n : ℝ)+1 ≠ 0 := by positivity
  have h2 : (n : ℝ)+2 ≠ 0 := by positivity
  rw [show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
  field_simp
  rw [show n+2 = n+1+1 by omega, pow_succ]
  ring
theorem neutral_moment_step
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) :
    (∫⁻ w, (ENNReal.ofReal (wfFirstBoundaryTime w).toReal)^(n+2) ∂P) ≤
      ENNReal.ofReal (2 * Real.log 2) *
        (∫⁻ w, (ENNReal.ofReal (wfFirstBoundaryTime w).toReal)^(n+1) ∂P) *
          ENNReal.ofReal ((n : ℝ)+2) := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let A : E → ℝ := fun w => (wfFirstBoundaryTime w).toReal
  let L (j : ℕ) := ∫⁻ w, (ENNReal.ofReal (A w))^j ∂P
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let B := ENNReal.ofReal ((n : ℝ)+1)
  let C := ENNReal.ofReal ((n : ℝ)+2)
  let M := ENNReal.ofReal (2 * Real.log 2)
  have hA : Measurable A := measurable_wfFirstBoundaryTime.ennreal_toReal
  have hAnn (w : E) : 0 ≤ A w := ENNReal.toReal_nonneg
  have hb : 0 < (n : ℝ)+1 := by positivity
  have hc : 0 < (n : ℝ)+2 := by positivity
  have hB0 : B ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hBtop : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBCtop : B*C ≠ ⊤ := by dsimp [B,C]; finiteness
  have hmul : ENNReal.ofReal (((n : ℝ)+1)*((n : ℝ)+2)) = B*C :=
    ENNReal.ofReal_mul hb.le
  have htriangle :
      (∫⁻ t, (ENNReal.ofReal t)^n *
        (∫⁻ w, ENNReal.ofReal (max (A w-t) 0) ∂P) ∂ν) = L (n+2)/(B*C) := by
    have hm : Measurable (fun z : ℝ × E => (ENNReal.ofReal z.1)^n *
        ENNReal.ofReal (max (A z.2-z.1) 0)) :=
      (measurable_fst.ennreal_ofReal.pow_const n).mul
        (((hA.comp measurable_snd).sub measurable_fst).max measurable_const).ennreal_ofReal
    calc
      _ = ∫⁻ t, (∫⁻ w, (ENNReal.ofReal t)^n *
          ENNReal.ofReal (max (A w-t) 0) ∂P) ∂ν := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun t => (lintegral_const_mul' _ _ (by finiteness)).symm
      _ = ∫⁻ w, (∫⁻ t, (ENNReal.ofReal t)^n *
          ENNReal.ofReal (max (A w-t) 0) ∂ν) ∂P :=
        lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ w, (ENNReal.ofReal (A w))^(n+2) * (B*C)⁻¹ ∂P := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun w => by
          change (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal t)^n *
            ENNReal.ofReal (max (A w-t) 0)) = (ENNReal.ofReal (A w))^(n+2) * (B*C)⁻¹
          rw [triangle_pow n (A w) (hAnn w),
            ENNReal.ofReal_div_of_pos (mul_pos hb hc), ENNReal.ofReal_pow (hAnn w), hmul]
          rfl
      _ = _ := lintegral_mul_const _ (hA.ennreal_ofReal.pow_const (n+2))
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => t^n) P
    (ae_of_all _ hAnn) hA.aemeasurable
    (fun t _ => (continuous_id.pow n).intervalIntegrable 0 t)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => pow_nonneg ht.le n)
  simp only [integral_pow, zero_pow (by omega : n+1 ≠ 0), sub_zero] at hl
  have hleft :
      (∫⁻ w, ENNReal.ofReal (A w^(n+1)/((n : ℝ)+1)) ∂P) = L (n+1)/B := by
    calc
      _ = ∫⁻ w, (ENNReal.ofReal (A w))^(n+1) * B⁻¹ ∂P := by
        apply lintegral_congr_ae
        exact ae_of_all _ fun w => by
          change ENNReal.ofReal (A w^(n+1)/((n : ℝ)+1)) =
            (ENNReal.ofReal (A w))^(n+1) * B⁻¹
          rw [ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_pow (hAnn w)]
          rfl
      _ = _ := lintegral_mul_const _ (hA.ennreal_ofReal.pow_const (n+1))
  rw [hleft] at hl
  have htail : (∫⁻ t, (ENNReal.ofReal t)^n * P {w | t < A w} ∂ν) = L (n+1)/B := by
    calc
      _ = ∫⁻ t, P {w | t < A w} * ENNReal.ofReal (t^n) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [ENNReal.ofReal_pow ht.le, mul_comm]
      _ = _ := hl.symm
  have hi : L (n+2)/(B*C) ≤ M*(L (n+1)/B) := by
    rw [← htriangle]
    calc
      _ ≤ ∫⁻ t, (ENNReal.ofReal t)^n * (M * P {w | t < A w}) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_le_mul_right (neutral_residual_bound hP t ht.le) _
      _ = M * (∫⁻ t, (ENNReal.ofReal t)^n * P {w | t < A w} ∂ν) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr_ae
        exact ae_of_all _ fun _ => by dsimp only [M]; ac_rfl
      _ = _ := by rw [htail]
  have hh := (ENNReal.div_le_iff (mul_ne_zero hB0 hC0) hBCtop).mp hi
  change L (n+2) ≤ M * L (n+1) * C
  calc
    _ ≤ (M * (L (n+1)/B))*(B*C) := hh
    _ = M*((L (n+1)/B)*B)*C := by ac_rfl
    _ = _ := by rw [ENNReal.div_mul_cancel hB0 hBtop]
theorem neutral_moment_bound
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) :
    (∫⁻ w, (ENNReal.ofReal (wfFirstBoundaryTime w).toReal)^(n+1) ∂P) ≤
      ENNReal.ofReal (((n+1).factorial : ℝ) * (2 * Real.log 2)^n *
        neutralAbsorptionTime x) := by
  have := hP.isProbabilityMeasure
  have hm : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hv : 0 ≤ neutralAbsorptionTime x := (entropy_bounds hP.start_mem).1
  induction n with
  | zero =>
    have hf : ∀ᵐ w ∂P, wfFirstBoundaryTime w ≠ ⊤ :=
      (ae_lt_top measurable_wfFirstBoundaryTime
        (ne_top_of_le_ne_top (by finiteness) hP.lintegral_firstBoundaryTime_le)).mono
          fun _ h => h.ne
    have he : (∫⁻ w, ENNReal.ofReal (wfFirstBoundaryTime w).toReal ∂P) =
        ENNReal.ofReal (neutralAbsorptionTime x) := by
      calc
        _ = ∫⁻ w, wfFirstBoundaryTime w ∂P :=
          lintegral_congr_ae (hf.mono fun _ h => ENNReal.ofReal_toReal h)
        _ = _ := hP.lintegral_firstBoundaryTime
    simpa only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, pow_zero,
      one_mul] using he.le
  | succ n ih =>
    have hc : 0 ≤ ((n+1).factorial : ℝ) * (2 * Real.log 2)^n *
        neutralAbsorptionTime x := by positivity
    have he : (((n+2).factorial : ℝ) * (2 * Real.log 2)^(n+1) *
        neutralAbsorptionTime x) =
        (2 * Real.log 2) *
          (((n+1).factorial : ℝ) * (2 * Real.log 2)^n * neutralAbsorptionTime x) *
            ((n : ℝ)+2) := by
      rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ, pow_succ]
      push_cast
      ring
    calc
      _ ≤ ENNReal.ofReal (2 * Real.log 2) *
          (∫⁻ w, (ENNReal.ofReal (wfFirstBoundaryTime w).toReal)^(n+1) ∂P) *
            ENNReal.ofReal ((n : ℝ)+2) := neutral_moment_step hP n
      _ ≤ ENNReal.ofReal (2 * Real.log 2) *
          ENNReal.ofReal (((n+1).factorial : ℝ) * (2 * Real.log 2)^n *
            neutralAbsorptionTime x) * ENNReal.ofReal ((n : ℝ)+2) :=
        mul_le_mul_left (mul_le_mul_right ih _) _
      _ = _ := by
        rw [show n+1+1 = n+2 by omega, he,
          ENNReal.ofReal_mul (mul_nonneg hm.le hc), ENNReal.ofReal_mul hm.le]
theorem neutral_exp_lintegral_le
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P)
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hsmall : lambda * (2 * Real.log 2) < 1) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (lambda * (wfFirstBoundaryTime w).toReal)) ∂P) ≤
      ENNReal.ofReal (1 + lambda * neutralAbsorptionTime x /
        (1 - lambda * (2 * Real.log 2))) := by
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let A : E → ℝ := fun w => (wfFirstBoundaryTime w).toReal
  let L (n : ℕ) := ∫⁻ w, (ENNReal.ofReal (A w))^n ∂P
  let c (n : ℕ) : ℝ := lambda^n / (n.factorial : ℝ)
  let M := 2 * Real.log 2
  let V := neutralAbsorptionTime x
  have hA : Measurable A := measurable_wfFirstBoundaryTime.ennreal_toReal
  have hAnn (w : E) : 0 ≤ A w := ENNReal.toReal_nonneg
  have hm : 0 < M := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hv : 0 ≤ V := (entropy_bounds hP.start_mem).1
  have hc (n : ℕ) : 0 ≤ c n := div_nonneg (pow_nonneg hlambda _) (Nat.cast_nonneg _)
  have hs (w : E) :
      ENNReal.ofReal (Real.exp (lambda*A w)) =
        ∑' n : ℕ, ENNReal.ofReal (c n) * (ENNReal.ofReal (A w))^n := by
    have hh := NormedSpace.expSeries_div_hasSum_exp (lambda*A w)
    rw [← Real.exp_eq_exp_ℝ] at hh
    rw [← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (pow_nonneg (mul_nonneg hlambda (hAnn w)) _) (Nat.cast_nonneg _))
      hh.summable]
    congr 1
    funext n
    have he : (lambda*A w)^n/(n.factorial : ℝ) = c n * A w^n := by
      dsimp [c]
      rw [mul_pow]
      ring
    rw [he, ENNReal.ofReal_mul (hc n), ENNReal.ofReal_pow (hAnn w)]
  have ht (n : ℕ) :
      ENNReal.ofReal (c (n+1)) * L (n+1) ≤
        ENNReal.ofReal (lambda*V*(lambda*M)^n) := by
    have he : c (n+1)*(((n+1).factorial : ℝ)*M^n*V) =
        lambda*V*(lambda*M)^n := by
      have hf : ((n+1).factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (n+1)
      dsimp [c]
      rw [mul_pow, pow_succ]
      field_simp [hf]
      ring
    calc
      _ ≤ ENNReal.ofReal (c (n+1)) *
          ENNReal.ofReal (((n+1).factorial : ℝ)*M^n*V) :=
        mul_le_mul_right (neutral_moment_bound hP n) _
      _ = _ := by rw [← ENNReal.ofReal_mul (hc (n+1)), he]
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg hlambda hm.le) hsmall).mul_left
    (lambda*V)
  have hgn (n : ℕ) : 0 ≤ lambda*V*(lambda*M)^n := by positivity
  have hS : 0 ≤ lambda*V*(1-lambda*M)⁻¹ := by
    exact mul_nonneg (mul_nonneg hlambda hv)
      (inv_nonneg.mpr (sub_nonneg.mpr hsmall.le))
  change (∫⁻ w, ENNReal.ofReal (Real.exp (lambda*A w)) ∂P) ≤
    ENNReal.ofReal (1+lambda*V/(1-lambda*M))
  calc
    _ = ∫⁻ w, ∑' n : ℕ, ENNReal.ofReal (c n) * (ENNReal.ofReal (A w))^n ∂P :=
      lintegral_congr_ae (ae_of_all _ hs)
    _ = ∑' n : ℕ, ∫⁻ w, ENNReal.ofReal (c n) * (ENNReal.ofReal (A w))^n ∂P :=
      lintegral_tsum (fun n =>
        (measurable_const.mul (hA.ennreal_ofReal.pow_const n)).aemeasurable)
    _ = ∑' n : ℕ, ENNReal.ofReal (c n) * L n := by
      congr 1
      funext n
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = 1 + ∑' n : ℕ, ENNReal.ofReal (c (n+1)) * L (n+1) := by
      rw [tsum_eq_zero_add' ENNReal.summable]
      simp only [c, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one,
        L, lintegral_one, measure_univ, one_mul]
    _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (lambda*V*(lambda*M)^n) :=
      add_le_add_right (ENNReal.tsum_le_tsum ht) 1
    _ = ENNReal.ofReal (1+lambda*V/(1-lambda*M)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hgn hg.summable, hg.tsum_eq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hS, div_eq_mul_inv]

theorem IsWrightFisherDiffusionLaw.integral_exp_firstBoundaryTime_le
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P)
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hsmall : lambda * (2 * Real.log 2) < 1) :
    Integrable (fun w => Real.exp (lambda * (wfFirstBoundaryTime w).toReal)) P ∧
      (∫ w, Real.exp (lambda * (wfFirstBoundaryTime w).toReal) ∂P) ≤
        1 + lambda * neutralAbsorptionTime x /
          (1 - lambda * (2 * Real.log 2)) := by
  have := hP.isProbabilityMeasure
  have hn : ∀ᵐ w ∂P, 0 ≤ Real.exp (lambda * (wfFirstBoundaryTime w).toReal) :=
    ae_of_all _ fun _ => (Real.exp_pos _).le
  have hb := neutral_exp_lintegral_le hP lambda hlambda hsmall
  have hi : Integrable (fun w => Real.exp (lambda * (wfFirstBoundaryTime w).toReal)) P :=
    ⟨(measurable_const.mul measurable_wfFirstBoundaryTime.ennreal_toReal).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff ?_).mp ?_⟩
  · have hv := (entropy_bounds hP.start_mem).1
    exact add_nonneg zero_le_one
      (div_nonneg (mul_nonneg hlambda hv) (sub_nonneg.mpr hsmall.le))
  · rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact hb

theorem IsWrightFisherDiffusionLaw.integral_pow_firstBoundaryTime_le
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) :
    Integrable (fun w => (wfFirstBoundaryTime w).toReal ^ n) P ∧
      (∫ w, (wfFirstBoundaryTime w).toReal ^ n ∂P) ≤
        2 * (n.factorial : ℝ) * (4 * Real.log 2) ^ n
 := by
  have := hP.isProbabilityMeasure
  let C := 4 * Real.log 2
  let k := C⁻¹
  have hC : 0 < C := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hk : 0 < k := inv_pos.mpr hC
  have hm : k*(2*Real.log 2) = 1/2 := by
    dsimp [k,C]
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne'
    field_simp
    ring
  have hE := hP.integral_exp_firstBoundaryTime_le k hk.le
    (by rw [hm]; norm_num)
  have hE2 : (∫ w, Real.exp (k*(wfFirstBoundaryTime w).toReal) ∂P) ≤ 2 := by
    apply hE.2.trans
    have hv := (entropy_bounds hP.start_mem).2
    have hh := mul_le_mul_of_nonneg_left hv hk.le
    rw [hm] at hh
    rw [hm]
    norm_num
    nlinarith
  let B := (n.factorial : ℝ)*C^n
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC.le _)
  have hp (w : C(ℝ≥0, ℝ)) : (wfFirstBoundaryTime w).toReal^n ≤
      B * Real.exp (k*(wfFirstBoundaryTime w).toReal) := by
    let a := (wfFirstBoundaryTime w).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hh := Real.pow_div_factorial_le_exp (k*a) (mul_nonneg hk.le ha) n
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hh' := (div_le_iff₀ hf).mp hh
    have he : C*(k*a)=a := by
      dsimp [k]
      rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    calc
      _ = (C*(k*a))^n := congrArg (fun z : ℝ => z^n) he.symm
      _ = C^n*(k*a)^n := mul_pow _ _ _
      _ ≤ C^n*(Real.exp (k*a)*(n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hh' (pow_nonneg hC.le _)
      _ = _ := by dsimp [B,a]; ring
  have hi : Integrable (fun w => (wfFirstBoundaryTime w).toReal^n) P := by
    refine Integrable.mono' (hE.1.const_mul B)
      (measurable_wfFirstBoundaryTime.ennreal_toReal.pow_const n).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ENNReal.toReal_nonneg n)]
      exact hp w
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ w, B*Real.exp (k*(wfFirstBoundaryTime w).toReal) ∂P :=
      integral_mono hi (hE.1.const_mul B) hp
    _ = B*(∫ w, Real.exp (k*(wfFirstBoundaryTime w).toReal) ∂P) :=
      integral_const_mul _ _
    _ ≤ B*2 := mul_le_mul_of_nonneg_left hE2 hB
    _ = _ := by dsimp [B,C]; ring
end Rhone.Diffusion
