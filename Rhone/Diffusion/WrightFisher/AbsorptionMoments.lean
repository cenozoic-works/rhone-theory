/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MeanAbsorptionTime
public import Rhone.Diffusion.WrightFisher.GreenOccupation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Actual Wright–Fisher absorption second moment and variance

Source: durrett2008, sec. 7.6, Thm 7.13, pp. 275–276. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

/--
Source: durrett2008, “Theorem 7.13”; durrett2008, sec. 7.6, pp. 275–276. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lintegral_firstBoundaryTime_sq_eq_green
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    let K : ℝ → ℝ → ℝ := fun z y =>
      (2 * kimuraFixationFn sigma (min z y) *
        (1 - kimuraFixationFn sigma (max z y))) /
        (y * (1 - y) * deriv (kimuraFixationFn sigma) y)
    let M1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..1, K z y
    (∫⁻ w, (wfFirstBoundaryTime w) ^ 2 ∂P) < ⊤ ∧
      (∫⁻ w, (wfFirstBoundaryTime w) ^ 2 ∂P) =
        ENNReal.ofReal (2 * ∫ y in (0 : ℝ)..1, K x y * M1 y) := by
  classical
  dsimp only
  let K : ℝ → ℝ → ℝ := fun z y =>
    (2 * kimuraFixationFn sigma (min z y) *
      (1 - kimuraFixationFn sigma (max z y))) /
      (y * (1-y) * deriv (kimuraFixationFn sigma) y)
  let M1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..1, K z y
  have hpotential (p : Polynomial ℝ) :
      let h : ℝ → ℝ := kimuraFixationFn sigma
      let u : ℝ → ℝ := fun x =>
        2 * (1 - h x) *
          (∫ y in (0 : ℝ)..x, h y * p.eval y / deriv h y) +
        2 * h x *
          (∫ y in x..(1 : ℝ), (1 - h y) * p.eval y / deriv h y)
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
        ∀ x : ℝ, wfSelectionMutationGenerator sigma 0 0 u x =
          -(x * (1 - x) * p.eval x) := by
    classical
    let h : ℝ → ℝ := kimuraFixationFn sigma
    have hC2 : ContDiff ℝ 2 h := (kimuraFixationFn_geometry sigma).1
    have hjet : (∀ z : ℝ, 0 < deriv h z) ∧
        ∀ z : ℝ, deriv (deriv h) z = -(2 * sigma) * deriv h z := by
      by_cases hs : sigma = 0
      · subst sigma
        simp only [h, kimuraFixationFn_zero_left]
        norm_num
      · have hd (z : ℝ) : HasDerivAt h
            (2 * sigma * Real.exp (-(2 * sigma * z)) /
              (1 - Real.exp (-(2 * sigma)))) z := by
          change HasDerivAt (kimuraFixationFn sigma) _ z
          rw [kimuraFixationFn_of_ne hs]
          unfold kimuraFixation
          have hl : HasDerivAt (fun y : ℝ => -(2 * sigma * y)) (-(2 * sigma)) z := by
            simpa using ((hasDerivAt_id z).const_mul (2 * sigma)).fun_neg
          convert ((hl.exp).const_sub 1).div_const
            (1 - Real.exp (-(2 * sigma))) using 1
          ring
        have hdf : deriv h = fun z => 2 * sigma * Real.exp (-(2 * sigma * z)) /
            (1 - Real.exp (-(2 * sigma))) := funext fun z => (hd z).deriv
        refine ⟨?_, ?_⟩
        · intro z
          rw [(hd z).deriv]
          rcases lt_or_gt_of_ne hs with hsneg | hspos
          · apply div_pos_of_neg_of_neg
            · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hsneg)
                (Real.exp_pos _)
            · have he : 1 < Real.exp (-(2 * sigma)) := Real.one_lt_exp_iff.mpr (by linarith)
              linarith
          · apply div_pos
            · positivity
            · have he : Real.exp (-(2 * sigma)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              linarith
        · intro z
          have hl : HasDerivAt (fun y : ℝ => -(2 * sigma * y)) (-(2 * sigma)) z := by
            simpa using ((hasDerivAt_id z).const_mul (2 * sigma)).fun_neg
          have hh := ((hl.exp.const_mul (2 * sigma)).div_const
            (1 - Real.exp (-(2 * sigma)))).deriv
          rw [hdf]
          rw [hh]
          ring
    have hn (z : ℝ) : deriv h z ≠ 0 := (hjet.1 z).ne'
    have hC1 : ContDiff ℝ 1 h := hC2.of_le (by norm_num)
    have hprime : ContDiff ℝ 1 (deriv h) := hC2.deriv' (n := 1)
    have hp : ContDiff ℝ 1 (fun z : ℝ => p.eval z) := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
    let f : ℝ → ℝ := fun y => h y * p.eval y / deriv h y
    let g : ℝ → ℝ := fun y => (1 - h y) * p.eval y / deriv h y
    have hf : ContDiff ℝ 1 f := (hC1.mul hp).div hprime hn
    have hg : ContDiff ℝ 1 g := ((contDiff_const.sub hC1).mul hp).div hprime hn
    have hsmooth (v : ℝ → ℝ) (hv : ContDiff ℝ 1 v) (a : ℝ) :
        ContDiff ℝ 2 (fun x => ∫ y in a..x, v y) := by
      apply (contDiff_succ_iff_deriv (n := 1)).mpr
      refine ⟨fun x => (hv.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt,
        ?_, ?_⟩
      · norm_num
      · have hd : deriv (fun x => ∫ y in a..x, v y) = v :=
          funext fun x => (hv.continuous.integral_hasStrictDerivAt a x).hasDerivAt.deriv
        rw [hd]
        exact hv
    let I : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
    let J : ℝ → ℝ := fun x => ∫ y in x..(1 : ℝ), g y
    have hI : ContDiff ℝ 2 I := hsmooth f hf 0
    have hJfun : J = fun x => -(∫ y in (1 : ℝ)..x, g y) := by
      funext x
      exact intervalIntegral.integral_symm (μ := volume) (f := g) (a := 1) (b := x)
    have hJ : ContDiff ℝ 2 J := by
      rw [hJfun]
      exact (hsmooth g hg 1).neg
    have hId (x : ℝ) : HasDerivAt I (f x) x :=
      (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hJd (x : ℝ) : HasDerivAt J (-g x) x := by
      rw [hJfun]
      exact (hg.continuous.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
    let u : ℝ → ℝ := fun x => 2 * (1 - h x) * I x + 2 * h x * J x
    have hu : ContDiff ℝ 2 u :=
      ((contDiff_const.mul (contDiff_const.sub hC2)).mul hI).add
        ((contDiff_const.mul hC2).mul hJ)
    have hud (x : ℝ) : HasDerivAt u (2 * deriv h x * (J x - I x)) x := by
      have hh := (hC2.differentiable (by norm_num) x).hasDerivAt
      have he := (((hh.const_sub 1).const_mul 2).mul (hId x)).add
        ((hh.const_mul 2).mul (hJd x))
      convert he using 1
      simp only [f, g]
      field_simp [hn x]
      ring
    have hudfun : deriv u = fun x => 2 * deriv h x * (J x - I x) :=
      funext fun x => (hud x).deriv
    have hudd (x : ℝ) : HasDerivAt (deriv u)
        (2 * deriv (deriv h) x * (J x - I x) - 2 * p.eval x) x := by
      have hh := (hprime.differentiable (by norm_num) x).hasDerivAt
      rw [hudfun]
      convert ((hh.const_mul 2).mul ((hJd x).sub (hId x))) using 1
      simp only [f, g, Pi.sub_apply]
      field_simp [hn x]
      ring
    change ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧ _
    refine ⟨hu, ?_, ?_, ?_⟩
    · simp [u, I, J, h, kimuraFixationFn_zero]
    · simp [u, I, J, h, kimuraFixationFn_one]
    · intro x
      rw [wfSelectionMutationGenerator, wfGenerator, (hud x).deriv, (hudd x).deriv, hjet.2 x]
      ring
  let E := C(ℝ≥0, ℝ)
  let τ := wfFirstBoundaryTime
  let h := kimuraFixationFn sigma
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨hc, m, M, hm, hM, hgeo⟩ := kimuraFixationFn_geometry sigma
  have hxunit := hP.start_mem
  have hrange : ∀ z ∈ Icc (0 : ℝ) 1, h z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have he := hgeo z hz
    constructor
    · exact (mul_nonneg hm.le hz.1).trans he.2.2.1
    · have := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
      linarith [he.2.2.2.2.1]
  obtain ⟨Ctime, hCtime, hmeanbound⟩ := selected_firstBoundaryTime_bound sigma
  have hfiniteP : ∀ᵐ w ∂P, τ w ≠ ⊤ :=
    (ae_lt_top measurable_wfFirstBoundaryTime
      (ne_top_of_le_ne_top (by finiteness) (hmeanbound hP))).mono fun _ hw => hw.ne
  have hτP : Integrable (fun w : E => (τ w).toReal) P :=
    integrable_toReal_of_lintegral_ne_top measurable_wfFirstBoundaryTime.aemeasurable
      (ne_top_of_le_ne_top (by finiteness) (hmeanbound hP))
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
    2 * (1 - h z) * (∫ y in (0 : ℝ)..z, h y * (q n).eval y / deriv h y) +
      2 * h z * (∫ y in z..(1 : ℝ), (1 - h y) * (q n).eval y / deriv h y)
  have hucore (n : ℕ) : ContDiff ℝ 2 (u n) ∧ u n 0 = 0 ∧ u n 1 = 0 ∧
      ∀ z, wfSelectionMutationGenerator sigma 0 0 (u n) z = -(c n z) := by
    have he := hpotential (q n)
    dsimp only at he
    refine ⟨he.1, he.2.1, he.2.2.1, ?_⟩
    intro z
    rw [he.2.2.2, ← hfactor]
  have hdc : Continuous (deriv h) := by
    have hd : ContDiff ℝ 1 (deriv h) :=
      (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) h from hc) |>.2.2
    exact hd.continuous
  have hKm (z : ℝ) : Measurable (K z) := by
    dsimp only [K, h]
    exact ((measurable_const.mul (hc.continuous.measurable.comp
      (measurable_const.min measurable_id))).mul
      (measurable_const.sub (hc.continuous.measurable.comp
        (measurable_const.max measurable_id)))).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable)
  let B := 2 * M^2 / m
  have hBnonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hKbound {z y : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
      K z y ∈ Icc (0 : ℝ) B := by
    have hy0 := hy.1
    have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hyu : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hmin : min z y ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hz.1 hyu.1, (min_le_left z y).trans hz.2⟩
    have hmax : max z y ∈ Icc (0 : ℝ) 1 :=
      ⟨hz.1.trans (le_max_left z y), max_le hz.2 hyu.2⟩
    have hyh := (hrange y hyu).1
    have ha0 := (hrange _ hmin).1
    have hb0 := sub_nonneg.mpr (hrange _ hmax).2
    have ha : h (min z y) ≤ M * y :=
      (hgeo _ hmin).2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right z y) hM.le)
    have hb : 1 - h (max z y) ≤ M * (1-y) :=
      (hgeo _ hmax).2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right z y) 1) hM.le)
    have hnum : 2 * h (min z y) * (1-h (max z y)) ≤ 2 * M^2 * y * (1-y) := by
      calc
        _ ≤ 2 * (M*y) * (M*(1-y)) := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left
              (mul_le_mul ha hb hb0 (mul_nonneg hM.le hy0.le)) (by norm_num : (0:ℝ)≤2)
        _ = _ := by ring
    have hd := (hgeo y hyu).1
    have hden : 0 < y*(1-y)*m := by positivity
    have hdenle : y*(1-y)*m ≤ y*(1-y)*deriv h y :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hy0.le hy1.le)
    constructor
    · exact div_nonneg (by positivity) (hden.le.trans hdenle)
    · calc
        _ ≤ (2*M^2*y*(1-y))/(y*(1-y)*deriv h y) :=
          div_le_div_of_nonneg_right hnum (hden.le.trans hdenle)
        _ ≤ (2*M^2*y*(1-y))/(y*(1-y)*m) :=
          div_le_div_of_nonneg_left (by positivity) hden hdenle
        _ = B := by dsimp only [B]; field_simp [hy0.ne', hy1.ne', hm.ne']
  have hKai (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (K z) volume 0 1 := by
    rw [intervalIntegrable_iff' ]
    rw [uIcc_of_le zero_le_one]
    apply Integrable.mono' (integrable_const B)
      (hKm z).aestronglyMeasurable.restrict
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      (Measure.ae_ne volume (0 : ℝ)).filter_mono ae_restrict_le,
      (Measure.ae_ne volume (1 : ℝ)).filter_mono ae_restrict_le] with y hy hy0 hy1
    rw [Real.norm_eq_abs, abs_of_nonneg (hKbound hz ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0),
      lt_of_le_of_ne hy.2 hy1⟩).1]
    exact (hKbound hz ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩).2
  have hurep (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      u n z = ∫ y in (0 : ℝ)..1, K z y * c n y := by
    have hi := (hKai z hz).mul_continuousOn (hccont n).continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hi.mono_set (by
        rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hz.2))
      (hi.mono_set (by
        rw [uIcc_of_le hz.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hz.1 le_rfl))
    have hlow : (∫ y in (0 : ℝ)..z, K z y * c n y) =
        (2 * (1-h z)) *
          (∫ y in (0 : ℝ)..z, h y * (q n).eval y / deriv h y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hz.1
      intro y hy
      have hy1 : y < 1 := hy.2.trans_le hz.2
      have hd : deriv h y ≠ 0 := ne_of_gt (hm.trans_le (hgeo y ⟨hy.1.le, hy1.le⟩).1)
      dsimp only [K, h]
      rw [min_eq_right hy.2.le, max_eq_left hy.2.le, ← hfactor n y]
      field_simp [hy.1.ne', (sub_pos.mpr hy1).ne', hd]
    have hhigh : (∫ y in z..(1 : ℝ), K z y * c n y) =
        2 * h z * (∫ y in z..(1 : ℝ), (1-h y) * (q n).eval y / deriv h y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hz.2
      intro y hy
      have hy0 : 0 < y := hz.1.trans_lt hy.1
      have hd : deriv h y ≠ 0 := ne_of_gt (hm.trans_le (hgeo y ⟨hy0.le, hy.2.le⟩).1)
      dsimp only [K, h]
      rw [min_eq_left hy.1.le, max_eq_right hy.1.le, ← hfactor n y]
      field_simp [hy0.ne', (sub_pos.mpr hy.2).ne', hd]
    rw [hlow, hhigh] at hsplit
    rw [← hsplit]
  have hLK (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => ∫ y in (0 : ℝ)..1, K z y * c n y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, K z y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => B)
    · exact Eventually.of_forall fun n => ((hKm z).mul (hccont n).measurable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      have hyi : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKbound hz hyi).1
        (hcbound n ⟨hyi.1.le, hyi.2.le⟩).1)]
      exact (mul_le_of_le_one_right (hKbound hz hyi).1
        (hcbound n ⟨hyi.1.le, hyi.2.le⟩).2).trans (hKbound hz hyi).2
    · exact intervalIntegrable_const
    · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      simpa only [mul_one] using
        (hclim ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).const_mul (K z y)
  have hulim (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => u n z) atTop (𝓝 (M1 z)) :=
    (hLK z hz).congr' (Eventually.of_forall fun n => (hurep n z hz).symm)
  have hMbound (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : M1 z ∈ Icc (0 : ℝ) B := by
    constructor
    · apply intervalIntegral.integral_nonneg zero_le_one
      intro y hy
      by_cases hy0 : y = 0
      · simp [hy0, K]
      by_cases hy1 : y = 1
      · simp [hy1, K]
      exact (hKbound hz ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩).1
    · have he := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (1 : ℝ)) (C := B) (f := K z) (fun y hy => ?_)
      · have hn := (le_abs_self (M1 z)).trans (by simpa [Real.norm_eq_abs] using he)
        exact hn
      · by_cases hy0 : y = 0
        · simp [hy0, K, hBnonneg]
        by_cases hy1 : y = 1
        · simp [hy1, K, hBnonneg]
        rw [uIoc_of_le zero_le_one] at hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hKbound hz ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).1]
        exact (hKbound hz ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).2
  let F : ℝ → ℝ := fun z => M1 (clampUnit z)
  have hFc : Continuous F := by
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ : ℝ => B)
    · intro z
      exact (hKm (clampUnit z)).aestronglyMeasurable.restrict
    · intro z
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs, abs_of_nonneg
        (hKbound (clampUnit_mem z) ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).1]
      exact (hKbound (clampUnit_mem z) ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).2
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun y _ => by
        change Continuous (fun z : ℝ =>
          2 * h (min (clampUnit z) y) * (1-h (max (clampUnit z) y)) /
            (y*(1-y)*deriv h y))
        exact ((continuous_const.mul (hc.continuous.comp
          (continuous_clampUnit.min continuous_const))).mul
          (continuous_const.sub (hc.continuous.comp
            (continuous_clampUnit.max continuous_const)))).div_const _
  have hFmem (z : ℝ) : F z ∈ Icc (0 : ℝ) B := hMbound _ (clampUnit_mem z)
  have hMF (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : F z = M1 z := by
    dsimp only [F]
    rw [clampUnit_of_mem hz]
  have hMends : M1 0 = 0 ∧ M1 1 = 0 := by
    constructor
    · change (∫ y in (0 : ℝ)..1, K 0 y) = 0
      calc
        _ = ∫ _y in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le zero_le_one] at hy
          simp [K, min_eq_left hy.1, kimuraFixationFn_zero]
        _ = 0 := intervalIntegral.integral_zero
    · change (∫ y in (0 : ℝ)..1, K 1 y) = 0
      calc
        _ = ∫ _y in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le zero_le_one] at hy
          simp [K, max_eq_left hy.2, kimuraFixationFn_one]
        _ = 0 := intervalIntegral.integral_zero
  have hunbound (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ‖u n z‖ ≤ B := by
    rw [hurep n z hz]
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 : ℝ)) (C := B)
      (f := fun y => K z y * c n y) (fun y hy => ?_)
    · simpa using he
    · by_cases hy1 : y = 1
      · simp [hy1, K, hBnonneg]
      rw [uIoc_of_le zero_le_one] at hy
      have hyi : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hKbound hz hyi).1,
        Real.norm_eq_abs, abs_of_nonneg (hcbound n ⟨hyi.1.le, hyi.2.le⟩).1]
      exact (mul_le_of_le_one_right (hKbound hz hyi).1
        (hcbound n ⟨hyi.1.le, hyi.2.le⟩).2).trans (hKbound hz hyi).2
  let J (n : ℕ) (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, c n (w s.toNNReal)
  have hJc (n : ℕ) : Continuous (J n).uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (w : E) (s : ℝ) => c n (w s.toNNReal))
      ((hccont n).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hJbound (n : ℕ) (w : E) (hw : ∀ t : ℝ≥0, w t ∈ Icc (0 : ℝ) 1)
      (T : ℝ≥0) : ‖J n w T‖ ≤ T := by
    simpa only [one_mul, sub_zero, abs_of_nonneg T.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ)) (fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcbound n (hw s.toNNReal)).1]
          exact (hcbound n (hw s.toNNReal)).2))
  have hJi (n : ℕ) (T : ℝ≥0) : Integrable (fun w => J n w T) P :=
    Integrable.of_bound ((hJc n).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable T
      (hP.mem.mono fun w hw => hJbound n w hw T)
  have hmean (n : ℕ) (T : ℝ≥0) :
      (∫ w : E, u n (w T) ∂P) + (∫ w, J n w T ∂P) = u n x := by
    have hd := hP.martingale_contDiff (hucore n).1 0 T zero_le 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      (hucore n).2.2.2, intervalIntegral.integral_neg, sub_neg_eq_add] at hd
    have hadd := integral_add ((hint P hP.mem (u n) (hucore n).1.continuous T).sub
      (hint P hP.mem (u n) (hucore n).1.continuous 0)) (hJi n T)
    have hsub := integral_sub (hint P hP.mem (u n) (hucore n).1.continuous T)
      (hint P hP.mem (u n) (hucore n).1.continuous 0)
    simp only [Pi.sub_apply] at hadd hsub
    change (∫ w : E, u n (w T) - u n (w 0) + J n w T ∂P) = 0 at hd
    rw [hadd, hsub] at hd
    have hs : (∫ w : E, u n (w 0) ∂P) = u n x := by
      rw [integral_congr_ae (hP.start.mono fun w hw => congrArg (u n) hw)]
      simp
    rw [hs] at hd
    linarith
  have hcpoint {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => c n z) atTop
        (𝓝 ((Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => 1) z)) := by
    by_cases hz0 : z = 0
    · subst z
      simp [c]
    by_cases hz1 : z = 1
    · subst z
      simp [c]
    have hzi : z ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩
    simpa only [indicator_of_mem hzi] using hclim hzi
  have hJlim (T : ℝ≥0) : ∀ᵐ w ∂P, Tendsto (fun n => J n w T) atTop
      (𝓝 (min (T : ℝ) (τ w).toReal)) := by
    filter_upwards [hP.mem, hP.boundary_absorbing_ae, hfiniteP] with w hw ha hf
    have he := wfInteriorOccupation_eq_min_firstBoundaryTime w hw ha T
    have hn : 0 ≤ wfInteriorOccupation T w :=
      intervalIntegral.integral_nonneg_of_forall T.coe_nonneg fun s =>
        indicator_nonneg (fun _ _ => zero_le_one) _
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
      · exact Eventually.of_forall fun n =>
          ((hccont n).comp (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcbound n (hw s.toNNReal)).1]
          exact (hcbound n (hw s.toNNReal)).2
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun s _ => hcpoint (hw s.toNNReal)
    simpa only [hocc] using hl
  have hresidual0 (T : ℝ≥0) :
      (∫ w : E, F (w T) ∂P) + (∫ w : E, min (T : ℝ) (τ w).toReal ∂P) = M1 x := by
    have hpotlim : ∀ᵐ w ∂P, Tendsto (fun n => u n (w T)) atTop (𝓝 (F (w T))) := by
      filter_upwards [hP.mem] with w hw
      rw [hMF _ (hw T)]
      exact hulim (w T) (hw T)
    have hLF := tendsto_integral_of_dominated_convergence (fun _ : E => B)
      (fun n : ℕ => (hint P hP.mem (u n) (hucore n).1.continuous T).aestronglyMeasurable)
      (integrable_const _) (fun n => hP.mem.mono fun w hw => hunbound n _ (hw T))
      hpotlim
    have hLJ := tendsto_integral_of_dominated_convergence (fun _ : E => (T : ℝ))
      (fun n => (hJi n T).aestronglyMeasurable) (integrable_const _)
      (fun n => hP.mem.mono fun w hw => hJbound n w hw T) (hJlim T)
    have he := tendsto_nhds_unique (hLF.add hLJ)
      ((hulim x hxunit).congr' (Eventually.of_forall fun n => (hmean n T).symm))
    exact he
  have hτmean : (∫ w : E, (τ w).toReal ∂P) = M1 x := by
    have he := ofReal_integral_eq_lintegral_ofReal hτP
      (ae_of_all _ fun w => ENNReal.toReal_nonneg (a := τ w))
    have hl : (∫⁻ w, ENNReal.ofReal ((τ w).toReal) ∂P) = ∫⁻ w, τ w ∂P :=
      lintegral_congr_ae (hfiniteP.mono fun w hw => ENNReal.ofReal_toReal hw)
    rw [hl, hP.lintegral_firstBoundaryTime_eq_green] at he
    change ENNReal.ofReal (∫ w : E, (τ w).toReal ∂P) = ENNReal.ofReal (M1 x) at he
    have hn : 0 ≤ (∫ w : E, (τ w).toReal ∂P) :=
      integral_nonneg fun _ => ENNReal.toReal_nonneg
    have hh := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal (hMbound x hxunit).1] at hh
    exact hh
  let R (s : ℝ) (w : E) := max ((τ w).toReal - s) 0
  have hRi (s : ℝ) (hs : 0 ≤ s) : Integrable (R s) P := by
    apply Integrable.mono' hτP
      ((measurable_wfFirstBoundaryTime.ennreal_toReal.sub measurable_const).max
        measurable_const).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ hs) ENNReal.toReal_nonneg
  have hresidual (s : ℝ) (hs : 0 ≤ s) :
      (∫ w : E, R s w ∂P) = ∫ w : E, F (w s.toNNReal) ∂P := by
    have heq : R s = fun w : E => (τ w).toReal - min s (τ w).toReal := by
      funext w
      dsimp only [R]
      rcases le_total s (τ w).toReal with hle | hle
      · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
      · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
    have hmini : Integrable (fun w : E => min s (τ w).toReal) P := by
      apply Integrable.of_bound
        (measurable_const.min measurable_wfFirstBoundaryTime.ennreal_toReal).aestronglyMeasurable s
      exact ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hs ENNReal.toReal_nonneg)]
        exact min_le_left _ _
    rw [heq, integral_sub hτP hmini, hτmean]
    have he := hresidual0 s.toNNReal
    rw [Real.coe_toNNReal s hs] at he
    linarith
  let ν : Measure ℝ := volume.restrict (Ici 0)
  have hRmeas : Measurable (fun z : ℝ × E => ENNReal.ofReal (R z.1 z.2)) :=
    (((measurable_wfFirstBoundaryTime.ennreal_toReal.comp measurable_snd).sub
      measurable_fst).max measurable_const).ennreal_ofReal
  have hFmeas : Measurable (fun z : ℝ × E => ENNReal.ofReal (F (z.2 z.1.toNNReal))) :=
    (hFc.comp (continuous_eval.comp
      (continuous_snd.prodMk
        (continuous_real_toNNReal.comp continuous_fst)))).measurable.ennreal_ofReal
  have hFi (s : ℝ) : Integrable (fun w : E => F (w s.toNNReal)) P := by
    apply Integrable.of_bound (hFc.comp (continuous_eval_const s.toNNReal)).aestronglyMeasurable B
    exact ae_of_all _ fun w => by
      change ‖F (w s.toNNReal)‖ ≤ B
      rw [Real.norm_eq_abs, abs_of_nonneg (hFmem _).1]
      exact (hFmem _).2
  have hsliceeq (s : ℝ) (hs : 0 ≤ s) :
      (∫⁻ w : E, ENNReal.ofReal (R s w) ∂P) =
        ∫⁻ w : E, ENNReal.ofReal (F (w s.toNNReal)) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hRi s hs)
      (ae_of_all _ fun _ => le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal (hFi s)
        (ae_of_all _ fun w => (hFmem _).1), hresidual s hs]
  have htimeeq :
      (∫⁻ w : E, ∫⁻ s, ENNReal.ofReal (R s w) ∂ν ∂P) =
        ∫⁻ w : E, ∫⁻ s, ENNReal.ofReal (F (w s.toNNReal)) ∂ν ∂P := by
    calc
      _ = ∫⁻ s, ∫⁻ w : E, ENNReal.ofReal (R s w) ∂P ∂ν :=
        (lintegral_lintegral_swap hRmeas.aemeasurable).symm
      _ = ∫⁻ s, ∫⁻ w : E, ENNReal.ofReal (F (w s.toNNReal)) ∂P ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        exact hsliceeq s hs
      _ = _ := lintegral_lintegral_swap hFmeas.aemeasurable
  have htriangle (a : ℝ) (ha : 0 ≤ a) :
      (∫⁻ s, ENNReal.ofReal (max (a-s) 0) ∂ν) = ENNReal.ofReal (a^2/2) := by
    have hcut : (Ici (0 : ℝ)).indicator (fun s => ENNReal.ofReal (max (a-s) 0)) =
        (Icc (0 : ℝ) a).indicator (fun s => ENNReal.ofReal (a-s)) := by
      funext s
      by_cases hs0 : 0 ≤ s
      · by_cases hsa : s ≤ a
        · simp [hs0, hsa]
        · have has : a ≤ s := le_of_not_ge hsa
          simp [hs0, hsa, has]
      · have hn : s ∉ Icc (0 : ℝ) a := fun hh => hs0 hh.1
        simp [hs0, hn]
    change (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (max (a-s) 0)) = _
    rw [← lintegral_indicator measurableSet_Ici, hcut,
      lintegral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hi : Integrable (fun s : ℝ => a-s) (volume.restrict (Ioc 0 a)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
        ((continuous_const.sub continuous_id).intervalIntegrable 0 a)
    have hn : ∀ᵐ s ∂volume.restrict (Ioc 0 a), 0 ≤ a-s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact sub_nonneg.mpr hs.2
    have he := ofReal_integral_eq_lintegral_ofReal hi hn
    rw [← he]
    congr 1
    rw [← intervalIntegral.integral_of_le ha]
    have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := a)
      (f := fun _ : ℝ => a) (g := fun s : ℝ => s)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 a)
    rw [hsub, intervalIntegral.integral_const, integral_id]
    ring
  have hfull : ∀ᵐ w ∂P,
      (∫⁻ s, ENNReal.ofReal (F (w s.toNNReal)) ∂ν) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..(τ w).toReal, F (w s.toNNReal)) := by
    filter_upwards [hafterP] with w hw
    let a := (τ w).toReal
    have hcut : (Ici (0 : ℝ)).indicator (fun s => ENNReal.ofReal (F (w s.toNNReal))) =
        (Icc (0 : ℝ) a).indicator (fun s => ENNReal.ofReal (F (w s.toNNReal))) := by
      funext s
      by_cases hs0 : 0 ≤ s
      · by_cases hsa : s ≤ a
        · simp [hs0, hsa]
        · have hle : (τ w).toNNReal ≤ s.toNNReal := by
            change a ≤ (s.toNNReal : ℝ)
            exact (le_of_not_ge hsa).trans (Real.le_coe_toNNReal s)
          have hzero : F (w s.toNNReal) = 0 := by
            rcases hw s.toNNReal hle with hh | hh
            · rw [hh, hMF 0 (by norm_num), hMends.1]
            · rw [hh, hMF 1 (by norm_num), hMends.2]
          simp [hs0, hsa, hzero]
      · have hn : s ∉ Icc (0 : ℝ) a := fun hh => hs0 hh.1
        simp [hs0, hn]
    change (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (F (w s.toNNReal))) = _
    rw [← lintegral_indicator measurableSet_Ici, hcut,
      lintegral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hi : Integrable (fun s : ℝ => F (w s.toNNReal))
        (volume.restrict (Ioc 0 a)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ENNReal.toReal_nonneg).mp
        ((hFc.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 a)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => (hFmem _).1),
      ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
  have hO := hP.integral_firstBoundaryTime_occupation_eq_green F hFc
  have hOend : (∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, F (w s.toNNReal)) ∂P) =
      ∫ y in (0 : ℝ)..1, K x y * M1 y := by
    rw [hO.2]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    change K x y * F y = K x y * M1 y
    rw [hMF y hy]
  have hOlin : (∫⁻ w : E, ∫⁻ s, ENNReal.ofReal (F (w s.toNNReal)) ∂ν ∂P) =
      ENNReal.ofReal (∫ y in (0 : ℝ)..1, K x y * M1 y) := by
    rw [lintegral_congr_ae hfull,
      ← ofReal_integral_eq_lintegral_ofReal hO.1
        (ae_of_all _ fun w => intervalIntegral.integral_nonneg_of_forall
          ENNReal.toReal_nonneg fun s => (hFmem _).1), hOend]
  have hmoment : (∫⁻ w : E, (τ w)^2 ∂P) =
      ENNReal.ofReal (2 * ∫ y in (0 : ℝ)..1, K x y * M1 y) := by
    calc
      _ = ∫⁻ w : E, (2 : ℝ≥0∞) * (∫⁻ s, ENNReal.ofReal (R s w) ∂ν) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hfiniteP] with w hw
        rw [htriangle (τ w).toReal ENNReal.toReal_nonneg]
        calc
          _ = ENNReal.ofReal ((τ w).toReal^2) := by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw]
          _ = ENNReal.ofReal ((2 : ℝ) * ((τ w).toReal^2 / 2)) := by congr 1; ring
          _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = (2 : ℝ≥0∞) * ∫⁻ w : E, ∫⁻ s, ENNReal.ofReal (R s w) ∂ν ∂P :=
        lintegral_const_mul' _ _ (by finiteness)
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (∫ y in (0 : ℝ)..1, K x y * M1 y) :=
        by rw [htimeeq, hOlin]
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  exact ⟨by rw [hmoment]; exact ENNReal.ofReal_lt_top, hmoment⟩

/--
Source: durrett2008, “Theorem 7.13”; durrett2008, sec. 7.6, pp. 275–276. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.variance_firstBoundaryTime_eq_green
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    let K : ℝ → ℝ → ℝ := fun z y =>
      (2 * kimuraFixationFn sigma (min z y) *
        (1 - kimuraFixationFn sigma (max z y))) /
        (y * (1 - y) * deriv (kimuraFixationFn sigma) y)
    let M1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..1, K z y
    ProbabilityTheory.variance (fun w => (wfFirstBoundaryTime w).toReal) P =
      (2 * ∫ y in (0 : ℝ)..1, K x y * M1 y) - (M1 x) ^ 2 := by
  classical
  dsimp only
  let K : ℝ → ℝ → ℝ := fun z y =>
    (2 * kimuraFixationFn sigma (min z y) *
      (1 - kimuraFixationFn sigma (max z y))) /
      (y * (1-y) * deriv (kimuraFixationFn sigma) y)
  let M1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..1, K z y
  let τ := wfFirstBoundaryTime
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨_, m, M, hm, _, hgeo⟩ := kimuraFixationFn_geometry sigma
  have hrange : ∀ z ∈ Icc (0 : ℝ) 1, kimuraFixationFn sigma z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    have he := hgeo z hz
    constructor
    · exact (mul_nonneg hm.le hz.1).trans he.2.2.1
    · have := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
      linarith [he.2.2.2.2.1]
  have hKnn (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (y : ℝ)
      (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ K z y := by
    have hmin : min z y ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hz.1 hy.1, (min_le_left z y).trans hz.2⟩
    have hmax : max z y ∈ Icc (0 : ℝ) 1 :=
      ⟨hz.1.trans (le_max_left z y), max_le hz.2 hy.2⟩
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (hrange _ hmin).1)
        (sub_nonneg.mpr (hrange _ hmax).2))
      (mul_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) (hm.le.trans (hgeo y hy).1))
  have hMnn (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ M1 z :=
    intervalIntegral.integral_nonneg zero_le_one (hKnn z hz)
  have hRnn : 0 ≤ 2 * ∫ y in (0 : ℝ)..1, K x y * M1 y :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one
      fun y hy => mul_nonneg (hKnn x hP.start_mem y hy) (hMnn y hy))
  have hsecond := hP.lintegral_firstBoundaryTime_sq_eq_green
  dsimp only at hsecond
  have hsqmeas : Measurable (fun w : C(ℝ≥0, ℝ) => (τ w)^2) :=
    measurable_wfFirstBoundaryTime.pow_const 2
  have hsqfinite : ∀ᵐ w ∂P, (τ w)^2 < ⊤ :=
    ae_lt_top hsqmeas (ne_of_lt hsecond.1)
  have hsqI : Integrable (fun w : C(ℝ≥0, ℝ) => (τ w).toReal^2) P := by
    simpa only [ENNReal.toReal_pow] using
      (integrable_toReal_of_lintegral_ne_top hsqmeas.aemeasurable (ne_of_lt hsecond.1))
  have hLp : MemLp (fun w : C(ℝ≥0, ℝ) => (τ w).toReal) 2 P :=
    (memLp_two_iff_integrable_sq
      measurable_wfFirstBoundaryTime.ennreal_toReal.aestronglyMeasurable).mpr hsqI
  have hsquare : (∫ w : C(ℝ≥0, ℝ), (τ w).toReal^2 ∂P) =
      2 * ∫ y in (0 : ℝ)..1, K x y * M1 y := by
    have he := integral_toReal hsqmeas.aemeasurable hsqfinite
    simp only [ENNReal.toReal_pow] at he
    rw [hsecond.2, ENNReal.toReal_ofReal hRnn] at he
    exact he
  obtain ⟨C, _, hbound⟩ := selected_firstBoundaryTime_bound sigma
  have hf : ∀ᵐ w ∂P, τ w < ⊤ :=
    ae_lt_top measurable_wfFirstBoundaryTime (ne_top_of_le_ne_top (by finiteness) (hbound hP))
  have hfirst : (∫ w : C(ℝ≥0, ℝ), (τ w).toReal ∂P) = M1 x := by
    rw [integral_toReal measurable_wfFirstBoundaryTime.aemeasurable hf,
      hP.lintegral_firstBoundaryTime_eq_green, ENNReal.toReal_ofReal (hMnn x hP.start_mem)]
  rw [ProbabilityTheory.variance_eq_sub hLp]
  change (∫ w : C(ℝ≥0, ℝ), (τ w).toReal^2 ∂P) -
    (∫ w : C(ℝ≥0, ℝ), (τ w).toReal ∂P)^2 = _
  rw [hsquare, hfirst]

/--
Source: durrett2008, “Theorem 7.13”; durrett2008, sec. 7.6, pp. 275–276. -/
theorem IsWrightFisherDiffusionLaw.variance_firstBoundaryTime_eq_green
    {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) :
    let K0 : ℝ → ℝ → ℝ := fun z y =>
      (2 * min z y * (1 - max z y)) / (y * (1 - y))
    let M1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..1, K0 z y
    ProbabilityTheory.variance (fun w => (wfFirstBoundaryTime w).toReal) P =
      (2 * ∫ y in (0 : ℝ)..1, K0 x y * M1 y) - (M1 x) ^ 2 := by
  have h0 : IsWrightFisherSelectionMutationDiffusionLaw 0 0 0 x P := by
    have hg : wfSelectionMutationGenerator 0 0 0 = wfGenerator := by
      funext f z
      simp [wfSelectionMutationGenerator]
    change IsMartingaleSolution (wfSelectionMutationGenerator 0 0 0)
      polynomialFunctions (Icc 0 1) x P
    rw [hg]
    exact hP
  have he := h0.variance_firstBoundaryTime_eq_green
  simpa only [kimuraFixationFn_zero_left, deriv_id'', mul_one] using he

end Rhone.Diffusion
