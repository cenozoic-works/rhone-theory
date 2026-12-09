/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.AbsorptionMeanBound
public import Rhone.Diffusion.KimuraGreenPolynomialForcing

/-!
# Selected actual occupation for continuous signed forcing -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Source: durrett2008, “Theorem 7.12”; durrett2008, sec. 7.6, p. 274. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.integral_firstBoundaryTime_occupation_eq_green
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
      f (w t.toNNReal)) P ∧
    (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
      f (w t.toNNReal)) ∂P) =
      ∫ y in (0 : ℝ)..1,
        ((2 * kimuraFixationFn sigma (min x y) *
          (1 - kimuraFixationFn sigma (max x y))) /
          (y * (1 - y) * deriv (kimuraFixationFn sigma) y)) * f y := by
  classical
  have hpotential (p : ℝ → ℝ) (hpC : Continuous p) :
      let h : ℝ → ℝ := kimuraFixationFn sigma
      let u : ℝ → ℝ := fun x =>
        2 * (1 - h x) *
          (∫ y in (0 : ℝ)..x, h y * p y / deriv h y) +
        2 * h x *
          (∫ y in x..(1 : ℝ), (1 - h y) * p y / deriv h y)
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
        ∀ x : ℝ, wfSelectionMutationGenerator sigma 0 0 u x =
          -(x * (1 - x) * p x) := by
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
    let f : ℝ → ℝ := fun y => h y * p y / deriv h y
    let g : ℝ → ℝ := fun y => (1 - h y) * p y / deriv h y
    have hf : Continuous f := (hC2.continuous.mul hpC).div hprime.continuous hn
    have hg : Continuous g := ((continuous_const.sub hC2.continuous).mul hpC).div
      hprime.continuous hn
    have hsmooth (v : ℝ → ℝ) (hv : Continuous v) (a : ℝ) :
        ContDiff ℝ 1 (fun x => ∫ y in a..x, v y) := by
      apply contDiff_one_iff_deriv.mpr
      refine ⟨fun x => (hv.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt, ?_⟩
      have hd : deriv (fun x => ∫ y in a..x, v y) = v :=
        funext fun x => (hv.integral_hasStrictDerivAt a x).hasDerivAt.deriv
      rw [hd]
      exact hv
    let I : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
    let J : ℝ → ℝ := fun x => ∫ y in x..(1 : ℝ), g y
    have hI : ContDiff ℝ 1 I := hsmooth f hf 0
    have hJfun : J = fun x => -(∫ y in (1 : ℝ)..x, g y) := by
      funext x
      exact intervalIntegral.integral_symm (μ := volume) (f := g) (a := 1) (b := x)
    have hJ : ContDiff ℝ 1 J := by
      rw [hJfun]
      exact (hsmooth g hg 1).neg
    have hId (x : ℝ) : HasDerivAt I (f x) x :=
      (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hJd (x : ℝ) : HasDerivAt J (-g x) x := by
      rw [hJfun]
      exact (hg.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
    let u : ℝ → ℝ := fun x => 2 * (1 - h x) * I x + 2 * h x * J x
    have huC1 : ContDiff ℝ 1 u :=
      ((contDiff_const.mul (contDiff_const.sub hC1)).mul hI).add
        ((contDiff_const.mul hC1).mul hJ)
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
    have hu : ContDiff ℝ 2 u := by
      apply (contDiff_succ_iff_deriv (n := 1)).mpr
      refine ⟨huC1.differentiable (by norm_num), ?_, ?_⟩
      · norm_num
      · rw [hudfun]
        exact (contDiff_const.mul hprime).mul (hJ.sub hI)
    have hudd (x : ℝ) : HasDerivAt (deriv u)
        (2 * deriv (deriv h) x * (J x - I x) - 2 * p x) x := by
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
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0 : ℝ) 1))
  let Cabs : ℝ := |Cf|
  have hCabs : 0 ≤ Cabs := abs_nonneg _
  have hfb {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : ‖f z‖ ≤ Cabs :=
    (hCf z hz).trans (le_abs_self Cf)
  obtain ⟨K, hK, hmeanbound⟩ := selected_firstBoundaryTime_bound sigma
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
  have hoccupation (g u : ℝ → ℝ) (hg : Continuous g)
      (hg0 : g 0 = 0) (hg1 : g 1 = 0)
      (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ z ∈ Icc (0 : ℝ) 1, ‖g z‖ ≤ C)
      (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
      (hAu : ∀ z, wfSelectionMutationGenerator sigma 0 0 u z = -(g z)) :
      (∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, g (w s.toNNReal)) ∂P) = u x := by
    let G : ℝ → ℝ := fun z => g (clampUnit z)
    have hGc : Continuous G := hg.comp continuous_clampUnit
    have hGb : ∀ z, ‖G z‖ ≤ C := fun z => hgb _ (clampUnit_mem z)
    have hG0 : G 0 = 0 := by simp [G, clampUnit_of_mem, hg0]
    have hG1 : G 1 = 0 := by simp [G, clampUnit_of_mem, hg1]
    let J (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, G (w s.toNNReal)
    have hJc : Continuous J.uncurry :=
      intervalIntegral.continuous_parametric_primitive_of_continuous
        (f := fun (w : E) (s : ℝ) => G (w s.toNNReal))
        (hGc.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
    have hbound (w : E) (T : ℝ) (hT : 0 ≤ T) : ‖J w T‖ ≤ C * T := by
      simpa only [sub_zero, abs_of_nonneg hT] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := T) (C := C) (fun s _ => hGb (w s.toNNReal)))
    have hJi (T : ℝ≥0) : Integrable (fun w => J w T) P :=
      Integrable.of_bound
        (hJc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (C * T)
        (ae_of_all _ fun w => hbound w T T.coe_nonneg)
    have hmean (T : ℝ≥0) : (∫ w : E, u (w T) ∂P) + (∫ w, J w T ∂P) = u x := by
      have hd := hP.martingale_contDiff hu 0 T zero_le 0 Fin.elim0
        (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
      have heq : (fun w : E => u (w T) - u (w 0) -
          ∫ s in (0 : ℝ)..T, wfSelectionMutationGenerator sigma 0 0 u (w s.toNNReal)) =ᵐ[P]
          fun w => u (w T) - u (w 0) + J w T := by
        filter_upwards [hP.mem] with w hw
        simp_rw [hAu]
        rw [intervalIntegral.integral_neg, sub_neg_eq_add]
        congr 1
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only [G]
        rw [clampUnit_of_mem (hw s.toNNReal)]
      simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] at hd
      rw [integral_congr_ae heq] at hd
      have hadd := integral_add ((hint P hP.mem u hu.continuous T).sub
        (hint P hP.mem u hu.continuous 0)) (hJi T)
      have hsub := integral_sub (hint P hP.mem u hu.continuous T)
        (hint P hP.mem u hu.continuous 0)
      simp only [Pi.sub_apply] at hadd hsub
      rw [hadd, hsub] at hd
      have hs : (∫ w : E, u (w 0) ∂P) = u x := by
        rw [integral_congr_ae (hP.start.mono fun w hw => congrArg u hw)]
        simp
      rw [hs] at hd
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
    have hJstable : ∀ᵐ w ∂P, ∀ T : ℝ, (τ w).toReal ≤ T → J w T = J w (τ w).toReal :=
      hafterP.mono fun w hw T hT => hstable G hGc hG0 hG1 w hw T hT
    have hJbound : ∀ n : ℕ, ∀ᵐ w ∂P, ‖J w (n : ℝ)‖ ≤ C * (τ w).toReal := by
      intro n
      filter_upwards [hJstable] with w hw
      by_cases hn : (n : ℝ) ≤ (τ w).toReal
      · exact (hbound w n (by positivity)).trans (mul_le_mul_of_nonneg_left hn hC)
      · rw [hw _ (le_of_not_ge hn)]
        exact hbound w _ ENNReal.toReal_nonneg
    have hJlim : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => J w (n : ℝ)) atTop
        (𝓝 (J w (τ w).toReal)) := by
      filter_upwards [hJstable] with w hw
      obtain ⟨k, hk⟩ := exists_nat_ge (τ w).toReal
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (hw _ (hk.trans (by exact_mod_cast hn))).symm
    have hLJ := tendsto_integral_of_dominated_convergence (fun w : E => C * (τ w).toReal)
      (fun n : ℕ => (hJi (n : ℝ≥0)).aestronglyMeasurable) (hτP.const_mul C) hJbound hJlim
    have hlim := hLF.add hLJ
    simp only [integral_zero, zero_add] at hlim
    have he : (∫ w, J w (τ w).toReal ∂P) = u x :=
      tendsto_nhds_unique hlim (by
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun n : ℕ => (hmean (n : ℝ≥0)).symm)
    have heq : (∫ w, J w (τ w).toReal ∂P) =
        ∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, g (w s.toNNReal)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.mem] with w hw
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only [G]
      rw [clampUnit_of_mem (hw s.toNNReal)]
    rw [heq] at he
    exact he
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
  have hfcBound (n : ℕ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      ‖f z * c n z‖ ≤ Cabs := by
    have he : ‖c n z‖ = c n z := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hcbound n hz).1]
    rw [norm_mul, he]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hcbound n hz).2).trans (hfb hz)
  let u (n : ℕ) (z : ℝ) :=
    2 * (1 - h z) * (∫ y in (0 : ℝ)..z, h y * (f y * (q n).eval y) / deriv h y) +
      2 * h z * (∫ y in z..(1 : ℝ), (1 - h y) * (f y * (q n).eval y) / deriv h y)
  have hucore (n : ℕ) : ContDiff ℝ 2 (u n) ∧ u n 0 = 0 ∧ u n 1 = 0 ∧
      ∀ z, wfSelectionMutationGenerator sigma 0 0 (u n) z = -(f z * c n z) := by
    have he := hpotential (fun y => f y * (q n).eval y) (hf.mul (q n).continuous)
    dsimp only at he
    refine ⟨he.1, he.2.1, he.2.2.1, ?_⟩
    intro z
    rw [he.2.2.2, ← hfactor]
    ring
  have hJmean (n : ℕ) :
      (∫ w : E, (∫ s in (0 : ℝ)..(τ w).toReal, f (w s.toNNReal) * c n (w s.toNNReal)) ∂P) = u n x :=
    hoccupation (fun z => f z * c n z) (u n) (hf.mul (hccont n))
      (by rw [(hcends n).1, mul_zero]) (by rw [(hcends n).2, mul_zero])
      Cabs hCabs (fun z hz => hfcBound n hz)
      (hucore n).1 (hucore n).2.1 (hucore n).2.2.1 (hucore n).2.2.2
  let J (n : ℕ) (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, f (w s.toNNReal) * c n (w s.toNNReal)
  have hJc (n : ℕ) : Continuous (J n).uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (w : E) (s : ℝ) => f (w s.toNNReal) * c n (w s.toNNReal))
      ((hf.mul (hccont n)).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hJbound : ∀ n : ℕ, ∀ᵐ w ∂P, ‖J n w (τ w).toReal‖ ≤ Cabs * (τ w).toReal := by
    intro n
    filter_upwards [hP.mem] with w hw
    simpa only [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (τ w).toReal) (C := Cabs)
        (fun s _ => hfcBound n (hw s.toNNReal)))
  have hJlim : ∀ᵐ w ∂P, Tendsto (fun n => J n w (τ w).toReal) atTop
      (𝓝 (∫ s in (0 : ℝ)..(τ w).toReal, f (w s.toNNReal))) := by
    filter_upwards [hP.mem, hfiniteP] with w hw hfin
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
          rw [← ENNReal.coe_toNNReal hfin] at hh
          exact (not_le_of_gt hlt) (by exact_mod_cast hh)
        · have hh := (wfFirstBoundaryTime_le_iff w s.toNNReal).mpr (Or.inr ⟨_, le_rfl, he⟩)
          change τ w ≤ (s.toNNReal : ℝ≥0∞) at hh
          rw [← ENNReal.coe_toNNReal hfin] at hh
          exact (not_le_of_gt hlt) (by exact_mod_cast hh)
      exact ⟨lt_of_le_of_ne (hw _).1 hnot.1.symm, lt_of_le_of_ne (hw _).2 hnot.2⟩
    have he : Tendsto (fun n => J n w (τ w).toReal) atTop
        (𝓝 (∫ s in (0 : ℝ)..(τ w).toReal, f (w s.toNNReal))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => Cabs)
      · exact Eventually.of_forall fun n =>
          ((hf.mul (hccont n)).comp
            (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun s _ => hfcBound n (hw s.toNNReal)
      · exact intervalIntegrable_const
      · filter_upwards [Measure.ae_ne volume (τ w).toReal] with s hsτ
        intro hs
        rw [uIoc_of_le ENNReal.toReal_nonneg] at hs
        simpa only [mul_one] using (hclim (hi s ⟨hs.1, lt_of_le_of_ne hs.2 hsτ⟩)).const_mul
          (f (w s.toNNReal))
    exact he
  have hLJ := tendsto_integral_of_dominated_convergence (fun w : E => Cabs * (τ w).toReal)
    (fun n => ((hJc n).measurable.comp (measurable_id.prodMk
      measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable)
    (hτP.const_mul Cabs) hJbound hJlim
  let Kgreen (y : ℝ) :=
    (2 * h (min x y) * (1 - h (max x y))) /
      (y * (1-y) * deriv h y)
  have hdc : Continuous (deriv h) := by
    have hd : ContDiff ℝ 1 (deriv h) :=
      (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) h from hc) |>.2.2
    exact hd.continuous
  have hKm : Measurable Kgreen := by
    dsimp only [Kgreen]
    exact ((measurable_const.mul (hc.continuous.measurable.comp
      (measurable_const.min measurable_id))).mul
      (measurable_const.sub (hc.continuous.measurable.comp
        (measurable_const.max measurable_id)))).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable)
  let B := 2 * M^2 / m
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
    have hnum : 2 * h (min x y) * (1-h (max x y)) ≤ 2 * M^2 * y * (1-y) := by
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
  have hurep (n : ℕ) : u n x = ∫ y in (0 : ℝ)..1, Kgreen y * (f y * c n y) := by
    have hi := hKai.mul_continuousOn (hf.mul (hccont n)).continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hi.mono_set (by
        rw [uIcc_of_le hxunit.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl hxunit.2))
      (hi.mono_set (by
        rw [uIcc_of_le hxunit.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hxunit.1 le_rfl))
    have hlow : (∫ y in (0 : ℝ)..x, Kgreen y * (f y * c n y)) =
        (2 * (1-h x)) *
          (∫ y in (0 : ℝ)..x, h y * (f y * (q n).eval y) / deriv h y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hxunit.1
      intro y hy
      have hy1 : y < 1 := hy.2.trans_le hxunit.2
      have hd : deriv h y ≠ 0 := ne_of_gt (hm.trans_le (hgeo y ⟨hy.1.le, hy1.le⟩).1)
      dsimp only [Kgreen]
      rw [min_eq_right hy.2.le, max_eq_left hy.2.le, ← hfactor n y]
      field_simp [hy.1.ne', (sub_pos.mpr hy1).ne', hd]
    have hhigh : (∫ y in x..(1 : ℝ), Kgreen y * (f y * c n y)) =
        2 * h x * (∫ y in x..(1 : ℝ), (1-h y) * (f y * (q n).eval y) / deriv h y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hxunit.2
      intro y hy
      have hy0 : 0 < y := hxunit.1.trans_lt hy.1
      have hd : deriv h y ≠ 0 := ne_of_gt (hm.trans_le (hgeo y ⟨hy0.le, hy.2.le⟩).1)
      dsimp only [Kgreen]
      rw [min_eq_left hy.1.le, max_eq_right hy.1.le, ← hfactor n y]
      field_simp [hy0.ne', (sub_pos.mpr hy.2).ne', hd]
    simp only [Pi.mul_apply] at hsplit
    rw [hlow, hhigh] at hsplit
    rw [← hsplit]
  have hLK : Tendsto (fun n => ∫ y in (0 : ℝ)..1, Kgreen y * (f y * c n y)) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, Kgreen y * f y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => B * Cabs)
    · exact Eventually.of_forall fun n =>
        (hKm.mul (hf.mul (hccont n)).measurable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      have hyi : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
      have hk : ‖Kgreen y‖ ≤ B := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hKbound hyi).1]
        exact (hKbound hyi).2
      rw [norm_mul]
      exact mul_le_mul hk (hfcBound n ⟨hyi.1.le, hyi.2.le⟩) (norm_nonneg _) hBnonneg
    · exact intervalIntegrable_const
    · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy1
      intro hy
      rw [uIoc_of_le zero_le_one] at hy
      simpa only [mul_one] using
        ((hclim ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).const_mul (f y)).const_mul (Kgreen y)
  let Jtarget (w : E) (T : ℝ) := ∫ s in (0 : ℝ)..T, f (w s.toNNReal)
  have hJtargetc : Continuous Jtarget.uncurry :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun (w : E) (s : ℝ) => f (w s.toNNReal))
      (hf.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  have hTargeti : Integrable (fun w : E => Jtarget w (τ w).toReal) P := by
    apply (hτP.const_mul Cabs).mono'
      (hJtargetc.measurable.comp (measurable_id.prodMk
        measurable_wfFirstBoundaryTime.ennreal_toReal)).aestronglyMeasurable
    filter_upwards [hP.mem] with w hw
    change ‖∫ s in (0 : ℝ)..(τ w).toReal, f (w s.toNNReal)‖ ≤ Cabs * (τ w).toReal
    simpa only [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (τ w).toReal) (C := Cabs)
        (fun s _ => hfb (hw s.toNNReal)))
  have he : (∫ w : E, Jtarget w (τ w).toReal ∂P) =
      ∫ y in (0 : ℝ)..1, Kgreen y * f y := by
    apply tendsto_nhds_unique hLJ
    exact hLK.congr' (Eventually.of_forall fun n => (hJmean n).trans (hurep n) |>.symm)
  exact ⟨hTargeti, he⟩

end Rhone.Diffusion
