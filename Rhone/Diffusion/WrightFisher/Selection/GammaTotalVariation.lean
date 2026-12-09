/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Provenance:
  source: https://github.com/leanprover-community/mathlib4
  commit: c55e6e786f49471c72fbddbec5415808896aec1e
  path: Mathlib/Probability/Distributions/Beta.lean; Mathlib/Probability/Distributions/Gamma.lean
  license: Apache-2.0
  authors: Tommy Löfgren, Josha Dekker and The Mathlib Community
  bib: mathlib2026_gamma_tv_c55e6e786
  declarations: >-
    Rhone.Diffusion.rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop <-
    ProbabilityTheory.betaMeasure;
    Rhone.Diffusion.rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop <-
    ProbabilityTheory.betaPDFReal;
    Rhone.Diffusion.rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop <-
    ProbabilityTheory.gammaMeasure;
    Rhone.Diffusion.rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop <-
    ProbabilityTheory.gammaPDFReal
  changes: >-
    Uses the Beta and Gamma withDensity definitions, PDF positivity and measurability, and the
    Gamma shape-then-rate convention; the target Gamma rate is one. The uniform Borel-test
    convergence and the min-density L1 argument are new, not source asymptotics or a library
    total-variation theorem.
Source: mathlib2026_gamma_tv_c55e6e786, “Beta.lean and Gamma.lean, actual densities”.
-/

module
public import Rhone.Diffusion.WrightFisher.Selection.StationaryCharacterization
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Actual rescaled selected Gamma limits for bounded Borel tests -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter Polynomial
open scoped Topology
theorem wrightDensitySel_partition_tendsto_gamma_atTop
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun sigma : ℝ => Real.exp (-(2 * sigma)) * (2 * sigma) ^ b *
        ∫ x in (0 : ℝ)..1, wrightDensitySel sigma a b x)
      Filter.atTop (nhds (Real.Gamma b)) := by
  have hLow (aa bb : ℝ) (haa : 0 < aa) (hbb : 0 < bb)
      (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
      (hgB : ∀ y : ℝ, 0 ≤ y → |g y| ≤ B * y ^ n) :
      Tendsto (fun r : ℝ => ∫ y in Ioi (0 : ℝ),
        (Iic (r / 2)).indicator
          (fun y : ℝ => g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)) y)
        atTop (𝓝 (∫ y in Ioi (0 : ℝ), g y * Real.exp (-y) * y ^ (bb - 1))) := by
    have hrc : ContinuousOn (fun z : ℝ => z ^ (aa - 1)) (Icc (1 / 2 : ℝ) 1) := by
      apply continuousOn_id.rpow_const
      intro z hz
      exact Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz.1))
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc
    let bound : ℝ → ℝ := fun y => (B * |L|) * (Real.exp (-y) * y ^ (bb + (n : ℝ) - 1))
    have hboundInt : IntegrableOn bound (Ioi (0 : ℝ)) :=
      (Real.GammaIntegral_convergent (by positivity : 0 < bb + (n : ℝ))).const_mul _
    have hdom : ∀ᶠ r : ℝ in atTop, ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
        ‖(Iic (r / 2)).indicator
          (fun y : ℝ => g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)) y‖ ≤
          bound y := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      by_cases hyr : y ≤ r / 2
      · rw [indicator_of_mem (show y ∈ Iic (r / 2) from hyr)]
        have harg : 1 - y / r ∈ Icc (1 / 2 : ℝ) 1 := by
          have hdiv : y / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
          constructor <;> linarith [div_nonneg hy.le hr.le]
        have hfac : |(1 - y / r) ^ (aa - 1)| ≤ |L| := by
          have hh : |(1 - y / r) ^ (aa - 1)| ≤ L := by
            simpa only [Real.norm_eq_abs] using hL _ harg
          exact hh.trans (le_abs_self L)
        have hpow : y ^ n * y ^ (bb - 1) = y ^ (bb + (n : ℝ) - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hy]
          congr 1
          ring
        rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hy.le _)]
        calc
          _ ≤ (B * y ^ n) * Real.exp (-y) * y ^ (bb - 1) * |L| := by
            have hh := mul_le_mul_of_nonneg_right (hgB y hy.le) (Real.exp_pos (-y)).le
            have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hy.le (bb - 1))
            exact mul_le_mul hh' hfac (abs_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg hy.le n))
                (Real.exp_pos _).le) (Real.rpow_nonneg hy.le _))
          _ = bound y := by dsimp [bound]; rw [← hpow]; ring
      · rw [indicator_of_notMem (show y ∉ Iic (r / 2) from hyr), norm_zero]
        dsimp [bound]
        exact mul_nonneg (mul_nonneg hB (abs_nonneg L))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
    have hlim : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
        Tendsto (fun r : ℝ => (Iic (r / 2)).indicator
          (fun y : ℝ => g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)) y)
          atTop (𝓝 (g y * Real.exp (-y) * y ^ (bb - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hbase : Tendsto (fun r : ℝ => 1 - y / r) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (show Tendsto (fun r : ℝ => y / r) atTop (𝓝 0) from
            tendsto_const_nhds.div_atTop tendsto_id)
      have hc : ContinuousAt (fun z : ℝ => z ^ (aa - 1)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hf := (hc.tendsto.comp hbase).const_mul (g y * Real.exp (-y) * y ^ (bb - 1))
      have heq : (fun r : ℝ => (Iic (r / 2)).indicator
          (fun y : ℝ => g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)) y)
          =ᶠ[atTop] (fun r : ℝ =>
            (g y * Real.exp (-y) * y ^ (bb - 1)) * (1 - y / r) ^ (aa - 1)) := by
        filter_upwards [eventually_ge_atTop (2 * y)] with r hr
        rw [indicator_of_mem (show y ∈ Iic (r / 2) by change y ≤ r / 2; linarith)]
      exact Tendsto.congr' heq.symm
        (by simpa only [Function.comp_def, Real.one_rpow, mul_one] using hf)
    apply tendsto_integral_filter_of_dominated_convergence bound
    · apply Eventually.of_forall
      intro r
      have hm : Measurable (fun y : ℝ =>
          g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)) := by fun_prop
      exact (hm.indicator measurableSet_Iic).aestronglyMeasurable
    · exact hdom
    · exact hboundInt
    · exact hlim
  have hChange (aa bb : ℝ) (g : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
      Real.exp (-r) * r ^ bb *
          (∫ x in (1 / 2 : ℝ)..1,
            g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) =
        ∫ y in (0 : ℝ)..(r / 2),
          g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1) := by
    let K (y : ℝ) := g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)
    have hs : r * (∫ x in (1 / 2 : ℝ)..1, K (r * (1 - x))) =
        ∫ y in (0 : ℝ)..(r / 2), K y := by
      have hh := intervalIntegral.smul_integral_comp_mul_add
        (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) K (-r) r
      rw [show -r * (1 / 2 : ℝ) + r = r / 2 by ring,
        show -r * 1 + r = 0 by ring, intervalIntegral.integral_symm (0 : ℝ) (r / 2)] at hh
      simp only [smul_eq_mul, neg_mul] at hh
      have heq : (fun x : ℝ => K (r * (1 - x))) = (fun x : ℝ => K (-r * x + r)) := by
        funext x
        congr 1
        ring
      rw [heq]
      simpa only [neg_mul] using neg_injective hh
    have hp (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
        (Real.exp (-r) * r ^ bb) *
            (g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) =
          r * K (r * (1 - x)) := by
      have harg : 1 - (r * (1 - x)) / r = x := by field_simp; ring
      have hpow : r ^ bb = r * r ^ (bb - 1) := by
        rw [Real.rpow_sub_one hr.ne']
        field_simp
      have he : Real.exp (-r) * Real.exp (r * x) = Real.exp (-(r * (1 - x))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [K]
      rw [harg, Real.mul_rpow hr.le (sub_nonneg.mpr hx.2), ← he, hpow]
      ring
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ x in (1 / 2 : ℝ)..1, r * K (r * (1 - x)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hp x (by simpa only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] using hx)
      _ = r * ∫ x in (1 / 2 : ℝ)..1, K (r * (1 - x)) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := hs
  have hTail (aa bb : ℝ) (haa : 0 < aa) (hbb : 0 < bb)
      (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
      (hgB : ∀ y : ℝ, 0 ≤ y → |g y| ≤ B * y ^ n) :
      Tendsto (fun r : ℝ => Real.exp (-r) * r ^ bb *
        (∫ x in (0 : ℝ)..(1 / 2),
          g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)))
        atTop (𝓝 0) := by
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hhalf, uIcc_of_le zero_le_one]
      intro x hx
      exact ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hW : IntervalIntegrable (wrightDensity aa bb) volume 0 (1 / 2) :=
      (intervalIntegrable_wrightDensity haa hbb).mono_set hsub
    let Z := ∫ x in (0 : ℝ)..(1 / 2), wrightDensity aa bb x
    have hZ : 0 ≤ Z := intervalIntegral.integral_nonneg hhalf (fun x hx =>
      mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2]) _))
    have hbound (r : ℝ) (hr : 0 < r) :
        ‖Real.exp (-r) * r ^ bb *
          (∫ x in (0 : ℝ)..(1 / 2),
            g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1))‖ ≤
          (B * Z) * (r ^ (bb + (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * r)) := by
      let K := Real.exp (-r) * r ^ bb
      let F (x : ℝ) :=
        g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)
      let C := B * r ^ (bb + (n : ℝ)) * Real.exp (-(1 / 2 : ℝ) * r)
      have hFi : IntervalIntegrable F volume 0 (1 / 2) := by
        have hh0 := (intervalIntegrable_wrightDensitySel (r / 2) haa hbb).continuousOn_mul
          (hg.comp (by fun_prop : Continuous (fun x : ℝ => r * (1 - x)))).continuousOn
        have hh := hh0.mono_set hsub
        simpa only [Function.comp_def, F, wrightDensitySel, wrightDensity,
          show 2 * (r / 2) = r by ring,
          mul_assoc] using hh
      have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.le _)
      have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
          ‖K * F x‖ ≤ C * wrightDensity aa bb x := by
        have hxn : 0 ≤ 1 - x := by linarith [hx.2]
        have hG : |g (r * (1 - x))| ≤ B * r ^ n := by
          have hh := hgB (r * (1 - x)) (mul_nonneg hr.le hxn)
          exact hh.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hr.le hxn)
              (show r * (1 - x) ≤ r by nlinarith [hx.1]) n) hB)
        have he : Real.exp (-r) * Real.exp (r * x) ≤ Real.exp (-(1 / 2 : ℝ) * r) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [hx.2]
        have hw : 0 ≤ wrightDensity aa bb x :=
          mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hxn _)
        have hpow : r ^ bb * r ^ n = r ^ (bb + (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        calc
          _ = (|g (r * (1 - x))| * (Real.exp (-r) * Real.exp (r * x))) *
              (r ^ bb * wrightDensity aa bb x) := by
            dsimp [K, F, wrightDensity]
            simp only [abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (Real.rpow_nonneg hr.le _),
              abs_of_nonneg (Real.rpow_nonneg hx.1 _),
              abs_of_nonneg (Real.rpow_nonneg hxn _)]
            ring
          _ ≤ (B * r ^ n * Real.exp (-(1 / 2 : ℝ) * r)) *
              (r ^ bb * wrightDensity aa bb x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hG he (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (mul_nonneg hB (pow_nonneg hr.le n)))
              (mul_nonneg (Real.rpow_nonneg hr.le _) hw)
          _ = C * wrightDensity aa bb x := by
            dsimp [C]
            rw [← hpow]
            ring
      change ‖K * ∫ x in (0 : ℝ)..(1 / 2), F x‖ ≤ _
      rw [← intervalIntegral.integral_const_mul]
      calc
        _ ≤ ∫ x in (0 : ℝ)..(1 / 2), ‖K * F x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hhalf
        _ ≤ ∫ x in (0 : ℝ)..(1 / 2), C * wrightDensity aa bb x :=
          intervalIntegral.integral_mono_on hhalf (hFi.const_mul K).norm (hW.const_mul C) hp
        _ = _ := by rw [intervalIntegral.integral_const_mul]; dsimp [C, Z]; ring
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (bb + (n : ℝ)) (1 / 2) (by norm_num)).const_mul (B * Z)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => hbound r hr)
      (by simpa only [mul_zero] using hlim)
  have hTotal (aa bb : ℝ) (haa : 0 < aa) (hbb : 0 < bb)
      (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
      (hgB : ∀ y : ℝ, 0 ≤ y → |g y| ≤ B * y ^ n) :
      Tendsto (fun r : ℝ => Real.exp (-r) * r ^ bb *
        (∫ x in (0 : ℝ)..1,
          g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)))
        atTop (𝓝 (∫ y in Ioi (0 : ℝ), g y * Real.exp (-y) * y ^ (bb - 1))) := by
    have hlow := hLow aa bb haa hbb g hg n B hB hgB
    have hright : Tendsto (fun r : ℝ => Real.exp (-r) * r ^ bb *
        (∫ x in (1 / 2 : ℝ)..1,
          g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)))
        atTop (𝓝 (∫ y in Ioi (0 : ℝ), g y * Real.exp (-y) * y ^ (bb - 1))) := by
      have heq : (fun r : ℝ => Real.exp (-r) * r ^ bb *
          (∫ x in (1 / 2 : ℝ)..1,
            g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)))
          =ᶠ[atTop] (fun r : ℝ => ∫ y in Ioi (0 : ℝ), (Iic (r / 2)).indicator
            (fun y : ℝ => g y * Real.exp (-y) * y ^ (bb - 1) *
              (1 - y / r) ^ (aa - 1)) y) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [hChange aa bb g r hr, intervalIntegral.integral_of_le (by positivity : 0 ≤ r / 2),
          integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have hset : Iic (r / 2) ∩ Ioi (0 : ℝ) = Ioc 0 (r / 2) := by
          ext y
          exact and_comm
        rw [hset]
      exact Tendsto.congr' heq.symm hlow
    have hsplit (r : ℝ) :
        (∫ x in (0 : ℝ)..1,
          g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) =
          (∫ x in (0 : ℝ)..(1 / 2),
            g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) +
          (∫ x in (1 / 2 : ℝ)..1,
            g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) := by
      have hi0 := (intervalIntegrable_wrightDensitySel (r / 2) haa hbb).continuousOn_mul
        (hg.comp (by fun_prop : Continuous (fun x : ℝ => r * (1 - x)))).continuousOn
      have hi : IntervalIntegrable (fun x : ℝ =>
          g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1))
          volume 0 1 := by
        simpa only [Function.comp_def, wrightDensitySel, wrightDensity,
          show 2 * (r / 2) = r by ring,
          mul_assoc] using hi0
      have hiL := hi.mono_set (show uIcc (0 : ℝ) (1 / 2) ⊆ uIcc (0 : ℝ) 1 by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
        intro x hx
        exact ⟨hx.1, hx.2.trans (by norm_num)⟩)
      have hiR := hi.mono_set (show uIcc (1 / 2 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
        intro x hx
        exact ⟨le_trans (by norm_num) hx.1, hx.2⟩)
      exact (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    have hsum := (hTail aa bb haa hbb g hg n B hB hgB).add hright
    convert hsum using 1
    · funext r
      rw [hsplit, mul_add]
    · simp only [zero_add]
  have hd := hTotal a b ha hb (fun _ : ℝ => (1 : ℝ)) continuous_const 0 1
    zero_le_one (fun _ _ => by norm_num)
  have hd' : Tendsto (fun r : ℝ => Real.exp (-r) * r ^ b *
      ∫ x in (0 : ℝ)..1, Real.exp (r * x) * x ^ (a - 1) * (1 - x) ^ (b - 1))
      atTop (𝓝 (Real.Gamma b)) := by
    simpa only [one_mul, Real.Gamma_eq_integral hb] using hd
  have hs := hd'.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  simpa only [Function.comp_def, id_eq, wrightDensitySel, wrightDensity, mul_assoc] using hs

theorem rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ sigma : ℝ in Filter.atTop, ∀ f : ℝ → ℝ,
      Measurable f → (∀ y : ℝ, |f y| ≤ 1) →
      |(∫ x, f (2 * sigma * (1 - x)) ∂wrightMeasureSel sigma a b) -
        ∫ y, f y ∂ProbabilityTheory.gammaMeasure b 1| < eps := by
  let RZ (sigma : ℝ) := ∫ x in (0 : ℝ)..1, wrightDensitySel sigma a b x
  let Z (r : ℝ) := Real.exp (-r) * r ^ b * RZ (r / 2)
  let W (r y : ℝ) := Real.exp (-y) * y ^ (b - 1) * (1 - y / r) ^ (a - 1)
  let q (r : ℝ) : ℝ → ℝ := (Ioo (0 : ℝ) r).indicator (fun y => W r y / Z r)
  let G (y : ℝ) := ProbabilityTheory.gammaPDFReal b 1 y
  have hRZ (sigma : ℝ) : 0 < RZ sigma := integral_wrightDensitySel_pos sigma ha hb
  have hZ (r : ℝ) (hr : 0 < r) : 0 < Z r := by
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)) (hRZ _)
  have hBetaNonneg (x : ℝ) : 0 ≤ ProbabilityTheory.betaPDFReal a b x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact (ProbabilityTheory.betaPDFReal_pos hx.1 hx.2 ha hb).le
    · simp only [ProbabilityTheory.betaPDFReal,
        ite_eq_right (show ¬(0 < x ∧ x < 1) from hx), le_refl]
  have hDensity (sigma : ℝ) (g : ℝ → ℝ) :
      (∫ x, g x ∂wrightMeasureSel sigma a b) =
        (∫ x in (0 : ℝ)..1, g x * wrightDensitySel sigma a b x) / RZ sigma := by
    let beta := ProbabilityTheory.betaMeasure a b
    have hm : Measurable (ProbabilityTheory.betaPDF a b) :=
      (ProbabilityTheory.measurable_betaPDFReal a b).ennreal_ofReal
    have ht : ∀ᵐ x : ℝ ∂volume, ProbabilityTheory.betaPDF a b x < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have hp (x : ℝ) : (ProbabilityTheory.betaPDF a b x).toReal =
        ProbabilityTheory.betaPDFReal a b x := by
      rw [ProbabilityTheory.betaPDF, ENNReal.toReal_ofReal (hBetaNonneg x)]
    have hn : (∫ x, Real.exp (2 * sigma * x) * g x ∂beta) =
        (1 / ProbabilityTheory.beta a b) *
          ∫ x in (0 : ℝ)..1, g x * wrightDensitySel sigma a b x := by
      dsimp only [beta]
      rw [ProbabilityTheory.betaMeasure, integral_withDensity_eq_integral_toReal_smul hm ht]
      simp only [hp, smul_eq_mul]
      have hz : ∀ x : ℝ, x ∉ Ioo (0 : ℝ) 1 →
          ProbabilityTheory.betaPDFReal a b x * (Real.exp (2 * sigma * x) * g x) = 0 := by
        intro x hx
        simp only [ProbabilityTheory.betaPDFReal,
          ite_eq_right (show ¬(0 < x ∧ x < 1) from hx), zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp only [ProbabilityTheory.betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx),
        wrightDensitySel, wrightDensity]
      ring
    have hd : (∫ x, Real.exp (2 * sigma * x) ∂beta) =
        (1 / ProbabilityTheory.beta a b) * RZ sigma := by
      simpa only [RZ, wrightDensitySel, mul_assoc] using
        integral_betaMeasure_eq_wrightDensity ha hb
          (fun x : ℝ => Real.exp (2 * sigma * x)) (by fun_prop)
    rw [wrightMeasureSel, integral_tilted]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div, hn, hd]
    exact mul_div_mul_left _ _ (one_div_ne_zero (ProbabilityTheory.beta_pos ha hb).ne')
  have hChangeAll (aa bb : ℝ) (g : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
      Real.exp (-r) * r ^ bb *
          (∫ x in (0 : ℝ)..1,
            g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) =
        ∫ y in (0 : ℝ)..r,
          g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1) := by
    let K (y : ℝ) := g y * Real.exp (-y) * y ^ (bb - 1) * (1 - y / r) ^ (aa - 1)
    have hs : r * (∫ x in (0 : ℝ)..1, K (r * (1 - x))) =
        ∫ y in (0 : ℝ)..r, K y := by
      have hh := intervalIntegral.smul_integral_comp_mul_add
        (a := (0 : ℝ)) (b := (1 : ℝ)) K (-r) r
      rw [show -r * (0 : ℝ) + r = r by ring,
        show -r * 1 + r = 0 by ring, intervalIntegral.integral_symm (0 : ℝ) r] at hh
      simp only [smul_eq_mul, neg_mul] at hh
      have heq : (fun x : ℝ => K (r * (1 - x))) = (fun x : ℝ => K (-r * x + r)) := by
        funext x
        congr 1
        ring
      rw [heq]
      simpa only [neg_mul] using neg_injective hh
    have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        (Real.exp (-r) * r ^ bb) *
            (g (r * (1 - x)) * Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)) =
          r * K (r * (1 - x)) := by
      have harg : 1 - (r * (1 - x)) / r = x := by field_simp; ring
      have hpow : r ^ bb = r * r ^ (bb - 1) := by
        rw [Real.rpow_sub_one hr.ne']
        field_simp
      have he : Real.exp (-r) * Real.exp (r * x) = Real.exp (-(r * (1 - x))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp only [K]
      rw [harg, Real.mul_rpow hr.le (sub_nonneg.mpr hx.2), ← he, hpow]
      ring
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ x in (0 : ℝ)..1, r * K (r * (1 - x)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hp x (by simpa only [uIcc_of_le zero_le_one] using hx)
      _ = r * ∫ x in (0 : ℝ)..1, K (r * (1 - x)) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := hs
  have hTransport (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ) :
      (∫ x, g (r * (1 - x)) ∂wrightMeasureSel (r / 2) a b) =
        ∫ y, g y * q r y := by
    have hK : Real.exp (-r) * r ^ b ≠ 0 := (mul_pos
      (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)).ne'
    have hc : (Real.exp (-r) * r ^ b) *
        (∫ x in (0 : ℝ)..1, g (r * (1 - x)) * Real.exp (r * x) *
          x ^ (a - 1) * (1 - x) ^ (b - 1)) =
        ∫ y in (0 : ℝ)..r, g y * W r y := by
      simpa only [W, mul_assoc] using hChangeAll a b g r hr
    have heq : (fun y : ℝ => g y * q r y) =
        (Ioo (0 : ℝ) r).indicator (fun y => g y * W r y / Z r) := by
      funext y
      by_cases hy : y ∈ Ioo (0 : ℝ) r
      · simp only [q, indicator_of_mem hy]
        ring
      · simp only [q, indicator_of_notMem hy, mul_zero]
    rw [heq, integral_indicator measurableSet_Ioo, integral_div,
      hDensity (r / 2) (fun x : ℝ => g (r * (1 - x)))]
    simp only [wrightDensitySel, wrightDensity, show 2 * (r / 2) = r by ring]
    have hh := (mul_div_mul_left
      (∫ x in (0 : ℝ)..1, g (r * (1 - x)) * Real.exp (r * x) *
        x ^ (a - 1) * (1 - x) ^ (b - 1)) (RZ (r / 2)) hK).symm
    rw [hc] at hh
    simpa only [Z, mul_assoc, intervalIntegral.integral_of_le hr.le,
      integral_Ioc_eq_integral_Ioo] using hh
  have hqm (r : ℝ) : Measurable (q r) := by
    have hm : Measurable (fun y : ℝ => W r y / Z r) := by dsimp [W]; fun_prop
    exact hm.indicator measurableSet_Ioo
  have hqn (r y : ℝ) : 0 ≤ q r y := by
    by_cases hy : y ∈ Ioo (0 : ℝ) r
    · simp only [q, indicator_of_mem hy]
      have hr : 0 < r := lt_trans hy.1 hy.2
      have harg : 0 ≤ 1 - y / r := sub_nonneg.mpr ((div_le_one hr).mpr hy.2.le)
      exact div_nonneg (mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.1.le _))
        (Real.rpow_nonneg harg _)) (hZ r hr).le
    · simp only [q, indicator_of_notMem hy, le_refl]
  have hqmass (r : ℝ) (hr : 0 < r) : (∫ y, q r y) = 1 := by
    have := isProbabilityMeasure_wrightMeasureSel (r / 2) ha hb
    have hh := (hTransport r hr (fun _ : ℝ => (1 : ℝ))).symm
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] using hh
  have hqi (r : ℝ) (hr : 0 < r) : Integrable (q r) := by
    by_contra hh
    have hz := integral_undef hh
    rw [hqmass r hr] at hz
    norm_num at hz
  have hGm : Measurable G := ProbabilityTheory.measurable_gammaPDFReal b 1
  have hGn (y : ℝ) : 0 ≤ G y :=
    ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) y
  have hGammaTransport (g : ℝ → ℝ) :
      (∫ y, g y ∂ProbabilityTheory.gammaMeasure b 1) = ∫ y, g y * G y := by
    have hm : Measurable (ProbabilityTheory.gammaPDF b 1) :=
      (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
    have ht : ∀ᵐ y : ℝ ∂volume, ProbabilityTheory.gammaPDF b 1 y < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [ProbabilityTheory.gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm ht]
    have hp (y : ℝ) : (ProbabilityTheory.gammaPDF b 1 y).toReal = G y := by
      rw [ProbabilityTheory.gammaPDF, ENNReal.toReal_ofReal (hGn y)]
    simp only [hp, smul_eq_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => mul_comm _ _
  have hGmass : (∫ y, G y) = 1 := by
    have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num : (0 : ℝ) < 1)
    have hh := (hGammaTransport (fun _ : ℝ => (1 : ℝ))).symm
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] using hh
  have hGi : Integrable G := by
    by_contra hh
    have hz := integral_undef hh
    rw [hGmass] at hz
    norm_num at hz
  have hZlim : Tendsto Z atTop (𝓝 (Real.Gamma b)) := by
    have hh := (wrightDensitySel_partition_tendsto_gamma_atTop ha hb).comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    have he (r : ℝ) : 2 * (r / 2) = r := by ring
    simpa only [Z, RZ, Function.comp_def, he, id_eq] using hh
  have hqlim : ∀ᵐ y : ℝ ∂volume, Tendsto (fun r : ℝ => q r y) atTop (𝓝 (G y)) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hzero (r : ℝ) : q r y = 0 := by
        simp only [q, indicator_of_notMem
          (show y ∉ Ioo (0 : ℝ) r from fun h => (not_lt_of_gt hy) h.1)]
      have hgzero : G y = 0 := by
        simp only [G, ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hy)]
      simp only [hzero, hgzero]
      exact tendsto_const_nhds
    · have hbase : Tendsto (fun r : ℝ => 1 - y / r) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          (show Tendsto (fun r : ℝ => y / r) atTop (𝓝 0) from
            tendsto_const_nhds.div_atTop tendsto_id)
      have hc : ContinuousAt (fun x : ℝ => x ^ (a - 1)) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have hWlim : Tendsto (fun r : ℝ => W r y) atTop
          (𝓝 (Real.exp (-y) * y ^ (b - 1))) := by
        simpa only [W, Function.comp_def, Real.one_rpow, mul_one] using
          (hc.tendsto.comp hbase).const_mul (Real.exp (-y) * y ^ (b - 1))
      have hl := hWlim.div hZlim (Real.Gamma_pos_of_pos hb).ne'
      have heq : (fun r : ℝ => q r y) =ᶠ[atTop] (fun r : ℝ => W r y / Z r) := by
        filter_upwards [eventually_gt_atTop y] with r hr
        simp only [q, indicator_of_mem (show y ∈ Ioo (0 : ℝ) r from ⟨hy, hr⟩)]
      have hg : G y = (Real.exp (-y) * y ^ (b - 1)) / Real.Gamma b := by
        simp only [G, ProbabilityTheory.gammaPDFReal, ite_eq_left hy.le,
          Real.one_rpow, one_mul]
        ring
      rw [hg]
      exact Tendsto.congr' heq.symm hl
  have hminBound (r y : ℝ) : ‖min (q r y) (G y)‖ ≤ G y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hqn r y) (hGn y))]
    exact min_le_right _ _
  have hmini (r : ℝ) : Integrable (fun y : ℝ => min (q r y) (G y)) :=
    hGi.mono' ((hqm r).min hGm).aestronglyMeasurable (ae_of_all _ fun y => hminBound r y)
  have hminLim : Tendsto (fun r : ℝ => ∫ y, min (q r y) (G y)) atTop (𝓝 1) := by
    rw [← hGmass]
    apply tendsto_integral_filter_of_dominated_convergence G
    · exact Eventually.of_forall fun r => ((hqm r).min hGm).aestronglyMeasurable
    · exact Eventually.of_forall fun r => ae_of_all _ fun y => hminBound r y
    · exact hGi
    · filter_upwards [hqlim] with y hy
      simpa only [min_self] using hy.min
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => G y) atTop (𝓝 (G y)))
  have hL1eq (r : ℝ) (hr : 0 < r) :
      (∫ y, |q r y - G y|) = 2 - 2 * ∫ y, min (q r y) (G y) := by
    have he (y : ℝ) : |q r y - G y| = q r y + G y - 2 * min (q r y) (G y) := by
      rcases le_total (q r y) (G y) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [integral_congr_ae (ae_of_all _ he),
      integral_sub (f := fun y : ℝ => q r y + G y)
        (g := fun y : ℝ => 2 * min (q r y) (G y))
        ((hqi r hr).add hGi) ((hmini r).const_mul 2),
      integral_add (hqi r hr) hGi, integral_const_mul, hqmass r hr, hGmass]
    ring
  have hL1 : Tendsto (fun r : ℝ => ∫ y, |q r y - G y|) atTop (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => 2 - 2 * ∫ y, min (q r y) (G y)) atTop (𝓝 0) := by
      simpa only [mul_one, sub_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2)).sub
          (hminLim.const_mul 2)
    exact hh.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => (hL1eq r hr).symm)
  have hBound (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) (hf : Measurable f)
      (hfb : ∀ y : ℝ, |f y| ≤ 1) :
      |(∫ x, f (r * (1 - x)) ∂wrightMeasureSel (r / 2) a b) -
          ∫ y, f y ∂ProbabilityTheory.gammaMeasure b 1| ≤ ∫ y, |q r y - G y| := by
    have hfn : ∀ᵐ y : ℝ ∂volume, ‖f y‖ ≤ 1 := by
      exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hfb y
    have hfiq := (hqi r hr).bdd_mul hf.aestronglyMeasurable hfn
    have hfiG := hGi.bdd_mul hf.aestronglyMeasurable hfn
    rw [hTransport r hr f, hGammaTransport f, ← integral_sub hfiq hfiG]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono_ae (hfiq.sub hfiG).abs ((hqi r hr).sub hGi).abs
    exact ae_of_all _ fun y => by
      change |f y * q r y - f y * G y| ≤ |q r y - G y|
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hfb y) (abs_nonneg _)).trans_eq (one_mul _)
  have hsmall : ∀ᶠ r : ℝ in atTop, (∫ y, |q r y - G y|) < eps :=
    hL1.eventually (eventually_lt_nhds heps)
  filter_upwards [(tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).eventually hsmall,
    eventually_gt_atTop (0 : ℝ)] with sigma hs hsig
  intro f hf hfb
  have hh := hBound (2 * sigma) (by positivity) f hf hfb
  rw [show (2 * sigma) / 2 = sigma by ring] at hh
  exact hh.trans_lt hs

theorem rescaled_wrightMeasureSel_uniform_measurable_gamma_atBot
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ sigma : ℝ in Filter.atBot, ∀ f : ℝ → ℝ,
      Measurable f → (∀ y : ℝ, |f y| ≤ 1) →
      |(∫ x, f ((-2 * sigma) * x) ∂wrightMeasureSel sigma a b) -
        ∫ y, f y ∂ProbabilityTheory.gammaMeasure a 1| < eps := by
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
  have hp := rescaled_wrightMeasureSel_uniform_measurable_gamma_atTop hb ha heps
  filter_upwards [tendsto_neg_atBot_atTop.eventually hp] with sigma hs
  intro f hf hfb
  have hh := hs f hf hfb
  have heq : (∫ x, f ((-2 * sigma) * x) ∂wrightMeasureSel sigma a b) =
      ∫ y, f (2 * (-sigma) * (1 - y)) ∂wrightMeasureSel (-sigma) b a := by
    rw [← href sigma, integral_map_equiv E]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change f ((-2 * sigma) * x) = f (2 * (-sigma) * (1 - (1 - x)))
      congr 1
      ring
  rw [heq]
  exact hh

end Rhone.Diffusion
