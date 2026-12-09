/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.Conditioning
public import Rhone.Diffusion.WrightFisher.Selection.AbsorptionMeanBound
public import Rhone.Diffusion.KimuraGreenPolynomialForcing
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selected conditional mean from the killed Green kernel -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

/--
Source: durrett2008, “sec. 7.8, 7.26, eq. (7.48), pp. 284–285”; durrett2008, “sec. 7.9, eq. (7.51),
p. 288”; durrett2008, “Example 7.30, p. 291”. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lintegral_cond_firstBoundaryTime_eq_green
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P)
    (hx : 0 < x) :
    (∫⁻ w, wfFirstBoundaryTime w
      ∂ProbabilityTheory.cond P wfFirstOneBeforeZero) =
      ENNReal.ofReal
        (∫ y in (0 : ℝ)..1,
          (2 * kimuraFixationFn sigma (min x y) *
            (1 - kimuraFixationFn sigma (max x y)) *
            kimuraFixationFn sigma y) /
          (y * (1 - y) * deriv (kimuraFixationFn sigma) y *
            kimuraFixationFn sigma x)) := by
  classical
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  let h := kimuraFixationFn sigma
  let Q := ProbabilityTheory.cond P wfFirstOneBeforeZero
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨hc, m, M, hm, hM, hgeo⟩ := kimuraFixationFn_geometry sigma
  have hxunit := hP.start_mem
  have hhpos : 0 < h x := (mul_pos hm hx).trans_le (hgeo x hxunit).2.2.1
  have hrange : ∀ z ∈ Icc (0 : ℝ) 1, h z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have he := hgeo z hz
    constructor
    · exact (mul_nonneg hm.le hz.1).trans he.2.2.1
    · have := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
      linarith [he.2.2.2.2.1]
  have hmass : P wfFirstOneBeforeZero = ENNReal.ofReal (h x) :=
    hP.first_one_before_zero_probability
  have hmasspos : P wfFirstOneBeforeZero ≠ 0 := by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr hhpos).ne'
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hmasspos
  have hAC : Q ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hQmem : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1 := hAC.ae_le hP.mem
  obtain ⟨K, hK, hmeanbound⟩ := selected_firstBoundaryTime_bound sigma
  have hfiniteP : ∀ᵐ w ∂P, τ w ≠ ⊤ :=
    (ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) (hmeanbound hP))).mono fun _ hw => hw.ne
  have hfiniteQ : ∀ᵐ w ∂Q, τ w ≠ ⊤ := hAC.ae_le hfiniteP
  have hτP : Integrable (fun w : E => (τ w).toReal) P :=
    integrable_toReal_of_lintegral_ne_top measurable_wfFirstBoundaryTime.aemeasurable
      (ne_top_of_le_ne_top (by finiteness) (hmeanbound hP))
  have hτQ : Integrable (fun w : E => (τ w).toReal) Q :=
    hτP.restrict.smul_measure (ENNReal.inv_ne_top.mpr hmasspos)
  have hafterP : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (τ w).toNNReal ≤ t → w t = 0 ∨ w t = 1 := by
    filter_upwards [hfiniteP, hP.boundary_absorbing_ae] with w hw ha
    have he : τ w ≤ ((τ w).toNNReal : ℝ≥0∞) :=
      le_of_eq (ENNReal.coe_toNNReal hw).symm
    have hh := (wfFirstBoundaryTime_le_iff w (τ w).toNNReal).mp he
    rcases hh with ⟨s, hs, hs0⟩ | ⟨s, hs, hs1⟩
    · intro t ht
      exact Or.inl (ha.1 s t (hs.trans ht) hs0)
    · intro t ht
      exact Or.inr (ha.2 s t (hs.trans ht) hs1)
  have hafterQ : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, (τ w).toNNReal ≤ t → w t = 0 ∨ w t = 1 := hAC.ae_le hafterP
  have hstable (g : ℝ → ℝ) (hg : Continuous g) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
      (w : E) (hw : ∀ t : ℝ≥0, (τ w).toNNReal ≤ t → w t = 0 ∨ w t = 1)
      (T : ℝ) (hT : (τ w).toReal ≤ T) :
      (∫ u in (0 : ℝ)..T, g (w u.toNNReal)) =
        ∫ u in (0 : ℝ)..(τ w).toReal, g (w u.toNNReal) := by
    have hcont : Continuous (fun u : ℝ => g (w u.toNNReal)) :=
      hg.comp (w.continuous.comp continuous_real_toNNReal)
    have hz : (∫ u in (τ w).toReal..T, g (w u.toNNReal)) = 0 := by
      calc
        _ = ∫ _u in (τ w).toReal..T, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hT] at hu
          have hle : (τ w).toNNReal ≤ u.toNNReal := by
            change (τ w).toReal ≤ (u.toNNReal : ℝ)
            exact hu.1.trans (Real.le_coe_toNNReal u)
          rcases hw _ hle with he | he <;> simp [he, hg0, hg1]
        _ = 0 := intervalIntegral.integral_zero
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (0 : ℝ) (τ w).toReal)
      (hcont.intervalIntegrable (τ w).toReal T)
    rw [hz, add_zero] at he
    exact he.symm
  have hint (μ : Measure E) [IsProbabilityMeasure μ]
      (hmem : ∀ᵐ w ∂μ, ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1)
      (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ≥0) :
      Integrable (fun w : E => g (w t)) μ := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (0 : ℝ) 1))
    apply Integrable.of_bound (hg.comp (continuous_eval_const t)).aestronglyMeasurable |B|
    filter_upwards [hmem] with w hw
    exact (hB _ (hw t)).trans (le_abs_self B)
  have htime (μ : Measure E) [IsProbabilityMeasure μ]
      (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ z, ‖g z‖ ≤ 1) (T : ℝ≥0) :
      (∫ w : E, (∫ u in (0 : ℝ)..T, g (w u.toNNReal)) ∂μ) =
        ∫ u in (0 : ℝ)..T, ∫ w : E, g (w u.toNNReal) ∂μ := by
    have hi : Integrable (Function.uncurry fun (u : ℝ) (w : E) => g (w u.toNNReal))
        ((volume.restrict (uIoc (0 : ℝ) T)).prod μ) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) T)) := by
        rw [uIoc_of_le T.coe_nonneg]
        infer_instance
      apply Integrable.of_bound
        (hg.comp (continuous_eval.comp
          (continuous_snd.prodMk (continuous_real_toNNReal.comp
            continuous_fst)))).aestronglyMeasurable 1
      exact ae_of_all _ fun z => hb _
    exact (intervalIntegral_integral_swap hi).symm
  have hdensity (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ≥0) :
      (∫ w : E, g (w t) ∂Q) = (∫ w : E, h (w t) * g (w t) ∂P) / h x := by
    let G : ℝ →ᵇ ℝ :=
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun z : Icc (0 : ℝ) 1 => g z, hg.comp continuous_subtype_val⟩).compContinuous
          ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
    let B : (Fin 1 → ℝ) →ᵇ ℝ := G.compContinuous ⟨fun z => z 0, continuous_apply 0⟩
    have hd := hP.integral_cond_first_one_cylinder hx t 1 (fun _ => t) (fun _ => le_rfl) B
    calc
      _ = ∫ w : E, B (fun _ => w t) ∂Q := by
        apply integral_congr_ae
        filter_upwards [hQmem] with w hw
        change g (w t) = g (clampUnit (w t))
        rw [clampUnit_of_mem (hw t)]
      _ = _ := by
        rw [hd]
        congr 1
        apply integral_congr_ae
        filter_upwards [hP.mem] with w hw
        change h (w t) * g (clampUnit (w t)) = h (w t) * g (w t)
        rw [clampUnit_of_mem (hw t)]
  have hoccupation (g u : ℝ → ℝ) (hg : Continuous g)
      (hg0 : g 0 = 0) (hg1 : g 1 = 0)
      (hgb : ∀ z ∈ Icc (0 : ℝ) 1, g z ∈ Icc (0 : ℝ) 1)
      (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
      (hAu : ∀ z, wfSelectionMutationGenerator sigma 0 0 u z = -(h z * g z)) :
      (∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, g (w s.toNNReal)) ∂Q) =
        u x / h x := by
    let G : ℝ → ℝ := fun z => g (clampUnit z)
    let V : ℝ → ℝ := fun z => h (clampUnit z) * G z
    have hGc : Continuous G := hg.comp continuous_clampUnit
    have hVc : Continuous V := (hc.continuous.comp continuous_clampUnit).mul hGc
    have hGmem : ∀ z, G z ∈ Icc (0 : ℝ) 1 := fun z => hgb _ (clampUnit_mem z)
    have hVmem : ∀ z, V z ∈ Icc (0 : ℝ) 1 := by
      intro z
      exact ⟨mul_nonneg (hrange _ (clampUnit_mem z)).1 (hGmem z).1,
        (mul_le_mul_of_nonneg_left (hGmem z).2
          (hrange _ (clampUnit_mem z)).1).trans
          (by simpa using (hrange _ (clampUnit_mem z)).2)⟩
    have hGb : ∀ z, ‖G z‖ ≤ 1 := fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGmem z).1]; exact (hGmem z).2
    have hVb : ∀ z, ‖V z‖ ≤ 1 := fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hVmem z).1]; exact (hVmem z).2
    have hG0 : G 0 = 0 := by simp [G, clampUnit_of_mem, hg0]
    have hG1 : G 1 = 0 := by simp [G, clampUnit_of_mem, hg1]
    let J (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, G (w s.toNNReal)
    let L (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, V (w s.toNNReal)
    have hJc : Continuous J.uncurry :=
      intervalIntegral.continuous_parametric_primitive_of_continuous
        (f := fun (w : E) (s : ℝ) => G (w s.toNNReal))
        (hGc.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
    have hLc : Continuous L.uncurry :=
      intervalIntegral.continuous_parametric_primitive_of_continuous
        (f := fun (w : E) (s : ℝ) => V (w s.toNNReal))
        (hVc.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
    have hbound (f : ℝ → ℝ) (hf : ∀ z, ‖f z‖ ≤ 1) (w : E) (T : ℝ) (hT : 0 ≤ T) :
        ‖∫ s in (0 : ℝ)..T, f (w s.toNNReal)‖ ≤ T := by
      simpa only [one_mul, sub_zero, abs_of_nonneg hT] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := T) (C := (1 : ℝ)) (fun s _ => hf (w s.toNNReal)))
    have hJi (T : ℝ≥0) : Integrable (fun w => J w T) Q :=
      Integrable.of_bound (hJc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable T
        (ae_of_all _ fun w => hbound G hGb w T T.coe_nonneg)
    have hLi (T : ℝ≥0) : Integrable (fun w => L w T) P :=
      Integrable.of_bound (hLc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable T
        (ae_of_all _ fun w => hbound V hVb w T T.coe_nonneg)
    have hJL (T : ℝ≥0) : (∫ w, J w T ∂Q) = (∫ w, L w T ∂P) / h x := by
      rw [show (∫ w, J w T ∂Q) = ∫ s in (0 : ℝ)..T, ∫ w : E, G (w s.toNNReal) ∂Q from
        htime Q G hGc hGb T]
      simp_rw [hdensity G hGc]
      rw [intervalIntegral.integral_div]
      congr 1
      rw [show (∫ w, L w T ∂P) = ∫ s in (0 : ℝ)..T, ∫ w : E, V (w s.toNNReal) ∂P from
        htime P V hVc hVb T]
      apply intervalIntegral.integral_congr
      intro s _
      apply integral_congr_ae
      filter_upwards [hP.mem] with w hw
      dsimp only [V]
      rw [clampUnit_of_mem (hw s.toNNReal)]
    have hmean (T : ℝ≥0) :
        (∫ w : E, u (w T) ∂P) + h x * (∫ w, J w T ∂Q) = u x := by
      have hd := hP.martingale_contDiff hu 0 T zero_le 0 Fin.elim0
        (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
      have heq : (fun w : E => u (w T) - u (w 0) -
          ∫ s in (0 : ℝ)..T, wfSelectionMutationGenerator sigma 0 0 u (w s.toNNReal)) =ᵐ[P]
          fun w => u (w T) - u (w 0) + L w T := by
        filter_upwards [hP.mem] with w hw
        simp_rw [hAu]
        rw [intervalIntegral.integral_neg, sub_neg_eq_add]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only [V, G]
        rw [clampUnit_of_mem (hw s.toNNReal)]
      simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] at hd
      rw [integral_congr_ae heq] at hd
      have hadd := integral_add ((hint P hP.mem u hu.continuous T).sub
        (hint P hP.mem u hu.continuous 0)) (hLi T)
      have hsub := integral_sub (hint P hP.mem u hu.continuous T)
        (hint P hP.mem u hu.continuous 0)
      simp only [Pi.sub_apply] at hadd hsub
      rw [hadd, hsub] at hd
      have hs : (∫ w : E, u (w 0) ∂P) = u x := by
        rw [integral_congr_ae (hP.start.mono fun w hw => congrArg u hw)]
        simp
      rw [hs] at hd
      have hrel := hJL T
      have hm : h x * (∫ w, J w T ∂Q) = ∫ w, L w T ∂P := by
        rw [hrel]; field_simp
      linarith
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    have hFlim : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => u (w (n : ℝ≥0))) atTop (𝓝 0) := by
      filter_upwards [hafterP] with w hw
      obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toNNReal
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      rcases hw (n : ℝ≥0) (hk.trans (by exact_mod_cast hn)) with he | he <;>
        simp [he, hu0, hu1]
    have hLF := tendsto_integral_of_dominated_convergence (fun _ : E => |B|)
      (fun n : ℕ => (hint P hP.mem u hu.continuous (n : ℝ≥0)).aestronglyMeasurable)
      (integrable_const _) (fun n => hP.mem.mono fun w hw =>
        (hB _ (hw (n : ℝ≥0))).trans (le_abs_self B)) hFlim
    have hJstable : ∀ᵐ w ∂Q, ∀ T : ℝ, (τ w).toReal ≤ T → J w T = J w (τ w).toReal :=
      hafterQ.mono fun w hw T hT => hstable G hGc hG0 hG1 w hw T hT
    have hJbound : ∀ n : ℕ, ∀ᵐ w ∂Q, ‖J w (n : ℝ)‖ ≤ (τ w).toReal := by
      intro n
      filter_upwards [hJstable] with w hw
      by_cases hn : (n : ℝ) ≤ (τ w).toReal
      · exact (hbound G hGb w n (by positivity)).trans hn
      · rw [hw _ (le_of_not_ge hn)]
        exact hbound G hGb w _ ENNReal.toReal_nonneg
    have hJlim : ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => J w (n : ℝ)) atTop
        (𝓝 (J w (τ w).toReal)) := by
      filter_upwards [hJstable] with w hw
      obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toReal
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (hw _ (hk.trans (by exact_mod_cast hn))).symm
    have hLJ := tendsto_integral_of_dominated_convergence (fun w : E => (τ w).toReal)
      (fun n : ℕ => (hJi (n : ℝ≥0)).aestronglyMeasurable) hτQ hJbound hJlim
    have hlim := hLF.add (hLJ.const_mul (h x))
    simp only [integral_zero, zero_add] at hlim
    have he : h x * (∫ w, J w (τ w).toReal ∂Q) = u x :=
      tendsto_nhds_unique hlim (by
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun n : ℕ => (hmean (n : ℝ≥0)).symm)
    have heq : (∫ w, J w (τ w).toReal ∂Q) =
        ∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, g (w s.toNNReal)) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hQmem] with w hw
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only [G]
      rw [clampUnit_of_mem (hw s.toNNReal)]
    rw [heq] at he
    exact (eq_div_iff hhpos.ne').mpr (by simpa only [mul_comm] using he)
  let q (n : ℕ) : ℝ[X] := ∑ k ∈ Finset.range n, (1 - X * (1 - X)) ^ k
  let c (n : ℕ) (z : ℝ) := 1 - (1 - z * (1 - z)) ^ n
  have hfactor (n : ℕ) (z : ℝ) : z * (1 - z) * (q n).eval z = c n z := by
    have he := mul_neg_geom_sum (1 - z * (1 - z)) n
    simpa only [q, eval_finsetSum, eval_pow, eval_sub, eval_one, eval_mul, eval_X,
      sub_sub_cancel] using he
  have hccont (n : ℕ) : Continuous (c n) := by dsimp only [c]; fun_prop
  have hcends (n : ℕ) : c n 0 = 0 ∧ c n 1 = 0 := by simp [c]
  have hcbound (n : ℕ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      c n z ∈ Icc (0 : ℝ) 1 := by
    have hv : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
    have hv1 : z * (1 - z) ≤ 1 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hp := pow_le_one₀ (n := n) (sub_nonneg.mpr hv1) (by linarith : 1 - z * (1-z) ≤ 1)
    constructor <;> dsimp only [c]
    · linarith
    · linarith [pow_nonneg (sub_nonneg.mpr hv1) n]
  have hclim {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n => c n z) atTop (𝓝 1) := by
    have hv : 0 < z * (1 - z) := mul_pos hz.1 (sub_pos.mpr hz.2)
    have hv1 : z * (1 - z) ≤ 1 := by nlinarith [sq_nonneg (z - 1 / 2)]
    simpa only [c, sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hv1)
        (show 1 - z * (1 - z) < 1 by linarith))
  let u (n : ℕ) (z : ℝ) :=
    2 * (1 - h z) * (∫ y in (0 : ℝ)..z, (h y)^2 * (q n).eval y / deriv h y) +
      2 * h z * (∫ y in z..(1 : ℝ), h y * (1 - h y) * (q n).eval y / deriv h y)
  have hucore (n : ℕ) : ContDiff ℝ 2 (u n) ∧ u n 0 = 0 ∧ u n 1 = 0 ∧
      ∀ z, wfSelectionMutationGenerator sigma 0 0 (u n) z = -(h z * c n z) := by
    have he := kimuraGreen_polynomial_forcing sigma (q n)
    dsimp only at he
    refine ⟨he.1, he.2.1, he.2.2.1, ?_⟩
    intro z
    rw [he.2.2.2, ← hfactor]
    ring
  have hJmean (n : ℕ) :
      (∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, c n (w s.toNNReal)) ∂Q) = u n x / h x :=
    hoccupation (c n) (u n) (hccont n) (hcends n).1 (hcends n).2
      (fun z hz => hcbound n hz) (hucore n).1 (hucore n).2.1
      (hucore n).2.2.1 (hucore n).2.2.2
  let J (n : ℕ) (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, c n (w s.toNNReal)
  have hJc (n : ℕ) : Continuous (J n).uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (w : E) (s : ℝ) => c n (w s.toNNReal))
      ((hccont n).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hJbound : ∀ n : ℕ, ∀ᵐ w ∂Q, ‖J n w (τ w).toReal‖ ≤ (τ w).toReal := by
    intro n
    filter_upwards [hQmem] with w hw
    simpa only [one_mul, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (τ w).toReal) (C := (1 : ℝ)) (fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcbound n (hw s.toNNReal)).1]
          exact (hcbound n (hw s.toNNReal)).2))
  have hJlim : ∀ᵐ w ∂Q, Tendsto (fun n => J n w (τ w).toReal) atTop
      (𝓝 ((τ w).toReal)) := by
    filter_upwards [hQmem, hfiniteQ] with w hw hf
    have hi (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (τ w).toReal) :
        w s.toNNReal ∈ Ioo (0 : ℝ) 1 := by
      have hlt : s.toNNReal < (τ w).toNNReal := by
        change (s.toNNReal : ℝ) < (τ w).toReal
        rw [Real.coe_toNNReal s hs.1.le]
        exact hs.2
      have hnot : w s.toNNReal ≠ 0 ∧ w s.toNNReal ≠ 1 := by
        constructor <;> intro he
        · have hh := (wfFirstBoundaryTime_le_iff w s.toNNReal).mpr (Or.inl ⟨_, le_rfl, he⟩)
          change τ w ≤ (s.toNNReal : ℝ≥0∞) at hh
          rw [← ENNReal.coe_toNNReal hf] at hh
          exact (not_le_of_gt hlt) (by exact_mod_cast hh)
        · have hh := (wfFirstBoundaryTime_le_iff w s.toNNReal).mpr (Or.inr ⟨_, le_rfl, he⟩)
          change τ w ≤ (s.toNNReal : ℝ≥0∞) at hh
          rw [← ENNReal.coe_toNNReal hf] at hh
          exact (not_le_of_gt hlt) (by exact_mod_cast hh)
      exact ⟨lt_of_le_of_ne (hw _).1 hnot.1.symm, lt_of_le_of_ne (hw _).2 hnot.2⟩
    have he : Tendsto (fun n => J n w (τ w).toReal) atTop
        (𝓝 (∫ _s in (0 : ℝ)..(τ w).toReal, (1 : ℝ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => (1 : ℝ))
      · exact Eventually.of_forall fun n =>
          ((hccont n).comp (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcbound n (hw s.toNNReal)).1]
          exact (hcbound n (hw s.toNNReal)).2
      · exact intervalIntegrable_const
      · filter_upwards [Measure.ae_ne volume (τ w).toReal] with s hsτ
        intro hs
        rw [uIoc_of_le ENNReal.toReal_nonneg] at hs
        exact hclim (hi s ⟨hs.1, lt_of_le_of_ne hs.2 hsτ⟩)
    simpa using he
  have hLJ := tendsto_integral_of_dominated_convergence (fun w : E => (τ w).toReal)
    (fun n => ((hJc n).measurable.comp (measurable_id.prodMk
      measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable)
    hτQ hJbound hJlim
  let Kgreen (y : ℝ) :=
    (2 * h (min x y) * (1 - h (max x y)) * h y) /
      (y * (1-y) * deriv h y * h x)
  have hdc : Continuous (deriv h) := by
    have hd : ContDiff ℝ 1 (deriv h) :=
      (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) h from hc) |>.2.2
    exact hd.continuous
  have hKm : Measurable Kgreen := by
    dsimp only [Kgreen]
    exact (((measurable_const.mul (hc.continuous.measurable.comp
      (measurable_const.min measurable_id))).mul
      (measurable_const.sub (hc.continuous.measurable.comp
        (measurable_const.max measurable_id)))).mul hc.continuous.measurable).div
      (((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable).mul
        measurable_const)
  let B := 2 * M^2 / (m * h x)
  have hBnonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hKbound {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
      Kgreen y ∈ Icc (0 : ℝ) B := by
    have hy0 := hy.1
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hyu : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hmin : min x y ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hxunit.1 hyu.1, (min_le_left x y).trans hxunit.2⟩
    have hmax : max x y ∈ Icc (0 : ℝ) 1 :=
      ⟨hxunit.1.trans (le_max_left x y), max_le hxunit.2 hyu.2⟩
    have hyh := (hrange y hyu).1
    have ha0 := (hrange _ hmin).1
    have hb0 := sub_nonneg.mpr (hrange _ hmax).2
    have ha : h (min x y) ≤ M * y :=
      (hgeo _ hmin).2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right x y) hM.le)
    have hb : 1 - h (max x y) ≤ M * (1-y) :=
      (hgeo _ hmax).2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right x y) 1) hM.le)
    have hnum : 2 * h (min x y) * (1-h (max x y)) * h y ≤ 2 * M^2 * y * (1-y) := by
      calc
        _ ≤ (2 * h (min x y) * (1-h (max x y))) * 1 :=
          mul_le_mul_of_nonneg_left (hrange y hyu).2 (by positivity)
        _ ≤ 2 * (M*y) * (M*(1-y)) := by
          simpa only [mul_one, mul_assoc] using
            mul_le_mul_of_nonneg_left
              (mul_le_mul ha hb hb0 (mul_nonneg hM.le hy0.le)) (by norm_num : (0:ℝ)≤2)
        _ = _ := by ring
    have hd := (hgeo y hyu).1
    have hden : 0 < y*(1-y)*m*h x := by positivity
    have hdenle : y*(1-y)*m*h x ≤ y*(1-y)*deriv h y*h x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (mul_nonneg hy0.le hy1.le)) hhpos.le
    constructor
    · exact div_nonneg (by positivity) (hden.le.trans hdenle)
    · calc
        _ ≤ (2*M^2*y*(1-y))/(y*(1-y)*deriv h y*h x) :=
          div_le_div_of_nonneg_right hnum (hden.le.trans hdenle)
        _ ≤ (2*M^2*y*(1-y))/(y*(1-y)*m*h x) :=
          div_le_div_of_nonneg_left (by positivity) hden hdenle
        _ = B := by dsimp only [B]; field_simp [hy0.ne', hy1.ne', hm.ne', hhpos.ne']
  have hKai : IntervalIntegrable Kgreen volume 0 1 := by
    rw [intervalIntegrable_iff' ]
    rw [uIcc_of_le zero_le_one]
    apply Integrable.mono' (integrable_const B)
      hKm.aestronglyMeasurable.restrict
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      (Measure.ae_ne volume (0 : ℝ)).filter_mono ae_restrict_le,
      (Measure.ae_ne volume (1 : ℝ)).filter_mono ae_restrict_le] with y hy hy0 hy1
    rw [Real.norm_eq_abs, abs_of_nonneg (hKbound ⟨lt_of_le_of_ne hy.1 hy0.symm,
      lt_of_le_of_ne hy.2 hy1⟩).1]
    exact (hKbound ⟨lt_of_le_of_ne hy.1 hy0.symm, lt_of_le_of_ne hy.2 hy1⟩).2
  have hurep (n : ℕ) : u n x / h x = ∫ y in (0 : ℝ)..1, Kgreen y * c n y := by
    have hi := hKai.mul_continuousOn (hccont n).continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hi.mono_set (by
        rw [uIcc_of_le hxunit.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hxunit.2))
      (hi.mono_set (by
        rw [uIcc_of_le hxunit.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hxunit.1 le_rfl))
    have hlow : (∫ y in (0 : ℝ)..x, Kgreen y * c n y) =
        (2 * (1-h x) / h x) *
          (∫ y in (0 : ℝ)..x, (h y)^2 * (q n).eval y / deriv h y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hxunit.1
      intro y hy
      have hy1 : y < 1 := hy.2.trans_le hxunit.2
      have hd : deriv h y ≠ 0 := ne_of_gt (hm.trans_le (hgeo y ⟨hy.1.le, hy1.le⟩).1)
      dsimp only [Kgreen]
      rw [min_eq_right hy.2.le, max_eq_left hy.2.le, ← hfactor n y]
      field_simp [hy.1.ne', (sub_pos.mpr hy1).ne', hd, hhpos.ne']
    have hhigh : (∫ y in x..(1 : ℝ), Kgreen y * c n y) =
        2 * (∫ y in x..(1 : ℝ), h y * (1-h y) * (q n).eval y / deriv h y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hxunit.2
      intro y hy
      have hy0 : 0 < y := hx.trans hy.1
      have hd : deriv h y ≠ 0 := ne_of_gt (hm.trans_le (hgeo y ⟨hy0.le, hy.2.le⟩).1)
      dsimp only [Kgreen]
      rw [min_eq_left hy.1.le, max_eq_right hy.1.le, ← hfactor n y]
      field_simp [hy0.ne', (sub_pos.mpr hy.2).ne', hd, hhpos.ne']
    rw [hlow, hhigh] at hsplit
    rw [← hsplit]
    dsimp only [u]
    field_simp
  have hLK : Tendsto (fun n => ∫ y in (0 : ℝ)..1, Kgreen y * c n y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, Kgreen y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => B)
    · exact Eventually.of_forall fun n => (hKm.mul (hccont n).measurable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      have hyi : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKbound hyi).1
        (hcbound n ⟨hyi.1.le, hyi.2.le⟩).1)]
      exact (mul_le_of_le_one_right (hKbound hyi).1
        (hcbound n ⟨hyi.1.le, hyi.2.le⟩).2).trans (hKbound hyi).2
    · exact intervalIntegrable_const
    · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      simpa only [mul_one] using
        (hclim ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).const_mul (Kgreen y)
  have he : (∫ w : E, (τ w).toReal ∂Q) = ∫ y in (0 : ℝ)..1, Kgreen y := by
    apply tendsto_nhds_unique hLJ
    exact hLK.congr' (Eventually.of_forall fun n => (hJmean n).trans (hurep n) |>.symm)
  have hi := ofReal_integral_eq_lintegral_ofReal hτQ
    (ae_of_all _ fun w => ENNReal.toReal_nonneg (a := τ w))
  have hl : (∫⁻ w, ENNReal.ofReal ((τ w).toReal) ∂Q) = ∫⁻ w, τ w ∂Q :=
    lintegral_congr_ae (hfiniteQ.mono fun w hw => ENNReal.ofReal_toReal hw)
  rw [he, hl] at hi
  exact hi.symm

end Rhone.Diffusion
