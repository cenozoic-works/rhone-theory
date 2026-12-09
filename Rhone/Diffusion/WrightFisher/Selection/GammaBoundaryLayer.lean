/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Provenance:
  source: https://github.com/leanprover-community/mathlib4
  commit: c55e6e786f49471c72fbddbec5415808896aec1e
  path: Mathlib/Probability/Distributions/Gamma.lean
  license: Apache-2.0
  authors: Josha Dekker and The Mathlib Community
  bib: mathlib2026_gamma_c55e6e786
  declarations: >-
    Rhone.Diffusion.integral_rescaled_wrightMeasureSel_tendsto_gamma_atTop <-
    ProbabilityTheory.gammaMeasure;
    Rhone.Diffusion.integral_rescaled_wrightMeasureSel_tendsto_gamma_atTop <-
    ProbabilityTheory.gammaPDFReal
  changes: >-
    Uses the withDensity Gamma definition and its positivity and finite-density interfaces to
    identify the limiting measure with shape b and rate one; negative selection swaps the shape
    to a. Gamma integral and convergence results are invoked, not copied. The boundary-layer and
    moment asymptotics are new and are not asserted to occur in the source.
Source: mathlib2026_gamma_c55e6e786, “Gamma.lean, shape/rate density normalization”.
-/

module
public import Rhone.Diffusion.WrightFisher.Selection.StationaryCharacterization
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Selected stationary Gamma boundary layers -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Set Filter Polynomial
open scoped Topology BoundedContinuousFunction
theorem integral_rescaled_wrightMeasureSel_tendsto_gamma_atTop
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ →ᵇ ℝ) :
    Filter.Tendsto
      (fun sigma : ℝ => ∫ x, f (2 * sigma * (1 - x)) ∂wrightMeasureSel sigma a b)
      Filter.atTop (nhds (∫ y, f y ∂ProbabilityTheory.gammaMeasure b 1)) := by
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
  have hGamma (bb : ℝ) (hbb : 0 < bb) (g : ℝ → ℝ) :
      (∫ y, g y ∂ProbabilityTheory.gammaMeasure bb 1) =
        (∫ y in Ioi (0 : ℝ), g y * Real.exp (-y) * y ^ (bb - 1)) / Real.Gamma bb := by
    have hmeas : Measurable (ProbabilityTheory.gammaPDF bb 1) :=
      (ProbabilityTheory.measurable_gammaPDFReal bb 1).ennreal_ofReal
    have htop : ∀ᵐ y : ℝ ∂volume, ProbabilityTheory.gammaPDF bb 1 y < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [ProbabilityTheory.gammaMeasure,
      integral_withDensity_eq_integral_toReal_smul hmeas htop]
    have hpdf (y : ℝ) : (ProbabilityTheory.gammaPDF bb 1 y).toReal =
        ProbabilityTheory.gammaPDFReal bb 1 y := by
      rw [ProbabilityTheory.gammaPDF, ENNReal.toReal_ofReal
        (ProbabilityTheory.gammaPDFReal_nonneg hbb (by norm_num) y)]
    simp only [hpdf, smul_eq_mul]
    have hz : ∀ᵐ y : ℝ ∂volume, y ∉ Ioi (0 : ℝ) →
        ProbabilityTheory.gammaPDFReal bb 1 y * g y = 0 := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy hnot
      have hneg : y < 0 := lt_of_le_of_ne (not_lt.mp hnot) hy
      simp only [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hneg), zero_mul]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz, ← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [ProbabilityTheory.gammaPDFReal, ite_eq_left hy.le, Real.one_rpow, one_mul]
    ring
  have hnum := hTotal a b ha hb f f.continuous 0 ‖f‖ (norm_nonneg _) (fun y _ => by
    simpa only [pow_zero, mul_one, Real.norm_eq_abs] using f.norm_coe_le_norm y)
  have hden := hTotal a b ha hb (fun _ : ℝ => (1 : ℝ)) continuous_const 0 1
    zero_le_one (fun _ _ => by norm_num)
  have hden' : Tendsto (fun r : ℝ => Real.exp (-r) * r ^ b *
        (∫ x in (0 : ℝ)..1, Real.exp (r * x) * x ^ (a - 1) * (1 - x) ^ (b - 1)))
        atTop (𝓝 (Real.Gamma b)) := by
    simpa only [one_mul, Real.Gamma_eq_integral hb] using hden
  have hratio := hnum.div hden' (Real.Gamma_pos_of_pos hb).ne'
  have hscaled := hratio.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have heq : (fun sigma : ℝ => ∫ x, f (2 * sigma * (1 - x)) ∂wrightMeasureSel sigma a b)
      =ᶠ[atTop] (fun sigma : ℝ =>
        (Real.exp (-(2 * sigma)) * (2 * sigma) ^ b *
          (∫ x in (0 : ℝ)..1, f (2 * sigma * (1 - x)) * Real.exp (2 * sigma * x) *
            x ^ (a - 1) * (1 - x) ^ (b - 1))) /
        (Real.exp (-(2 * sigma)) * (2 * sigma) ^ b *
          (∫ x in (0 : ℝ)..1, Real.exp (2 * sigma * x) *
            x ^ (a - 1) * (1 - x) ^ (b - 1)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with sigma hs
    rw [integral_wrightMeasureSel_eq_wrightDensitySel sigma ha hb
      (fun x : ℝ => f (2 * sigma * (1 - x)))
      (f.continuous.comp (show Continuous (fun x : ℝ => 2 * sigma * (1 - x)) by fun_prop))]
    simp only [wrightDensitySel, wrightDensity, mul_assoc]
    have hK : Real.exp (-(2 * sigma)) * (2 * sigma) ^ b ≠ 0 := by positivity
    simpa only [mul_assoc] using (mul_div_mul_left
      (∫ x in (0 : ℝ)..1, f (2 * sigma * (1 - x)) * Real.exp (2 * sigma * x) *
        x ^ (a - 1) * (1 - x) ^ (b - 1))
      (∫ x in (0 : ℝ)..1, Real.exp (2 * sigma * x) * x ^ (a - 1) * (1 - x) ^ (b - 1)) hK).symm
  rw [hGamma b hb f]
  exact Tendsto.congr' heq.symm
    (by simpa only [Function.comp_def, Pi.div_apply, id_eq] using hscaled)

theorem integral_rescaled_wrightMeasureSel_tendsto_gamma_atBot
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ →ᵇ ℝ) :
    Filter.Tendsto
      (fun sigma : ℝ => ∫ x, f ((-2 * sigma) * x) ∂wrightMeasureSel sigma a b)
      Filter.atBot (nhds (∫ y, f y ∂ProbabilityTheory.gammaMeasure a 1)) := by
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
  have heq (sigma : ℝ) :
      (∫ x, f ((-2 * sigma) * x) ∂wrightMeasureSel sigma a b) =
        ∫ y, f (2 * (-sigma) * (1 - y)) ∂wrightMeasureSel (-sigma) b a := by
    rw [← href sigma, integral_map_equiv E]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change f ((-2 * sigma) * x) = f (2 * (-sigma) * (1 - (1 - x)))
      congr 1
      ring
  have hl := (integral_rescaled_wrightMeasureSel_tendsto_gamma_atTop hb ha f).comp
    tendsto_neg_atBot_atTop
  exact Tendsto.congr' (Eventually.of_forall fun sigma => (heq sigma).symm)
    (by simpa only [Function.comp_def] using hl)

theorem rescaled_wrightMeasureSel_moment_limits
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Filter.Tendsto
        (fun sigma : ℝ => ∫ x, (2 * sigma * (1 - x)) ^ n ∂wrightMeasureSel sigma a b)
        Filter.atTop (nhds (Real.Gamma (b + (n : ℝ)) / Real.Gamma b)) ∧
      Filter.Tendsto
        (fun sigma : ℝ => ∫ x, ((-2 * sigma) * x) ^ n ∂wrightMeasureSel sigma a b)
        Filter.atBot (nhds (Real.Gamma (a + (n : ℝ)) / Real.Gamma a)) := by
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
  have hMoment (bb : ℝ) (hbb : 0 < bb) :
      (∫ y in Ioi (0 : ℝ), y ^ n * Real.exp (-y) * y ^ (bb - 1)) =
        Real.Gamma (bb + (n : ℝ)) := by
    rw [Real.Gamma_eq_integral (by positivity : 0 < bb + (n : ℝ))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hp : y ^ n * y ^ (bb - 1) = y ^ (bb + (n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy]
      congr 1
      ring
    calc
      _ = Real.exp (-y) * (y ^ n * y ^ (bb - 1)) := by ring
      _ = _ := by rw [hp]
  have hpositive (aa bb : ℝ) (haa : 0 < aa) (hbb : 0 < bb) :
      Tendsto (fun sigma : ℝ =>
        ∫ x, (2 * sigma * (1 - x)) ^ n ∂wrightMeasureSel sigma aa bb) atTop
        (𝓝 (Real.Gamma (bb + (n : ℝ)) / Real.Gamma bb)) := by
    have hnum := hTotal aa bb haa hbb (fun y : ℝ => y ^ n) (by fun_prop) n 1
      zero_le_one (fun y hy => by rw [abs_of_nonneg (pow_nonneg hy n), one_mul])
    have hden := hTotal aa bb haa hbb (fun _ : ℝ => (1 : ℝ)) continuous_const 0 1
      zero_le_one (fun _ _ => by norm_num)
    have hden' : Tendsto (fun r : ℝ => Real.exp (-r) * r ^ bb *
        (∫ x in (0 : ℝ)..1, Real.exp (r * x) * x ^ (aa - 1) * (1 - x) ^ (bb - 1)))
        atTop (𝓝 (Real.Gamma bb)) := by
      simpa only [one_mul, Real.Gamma_eq_integral hbb] using hden
    have hratio := hnum.div hden' (Real.Gamma_pos_of_pos hbb).ne'
    rw [hMoment bb hbb] at hratio
    have hscaled := hratio.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    have heq : (fun sigma : ℝ =>
          ∫ x, (2 * sigma * (1 - x)) ^ n ∂wrightMeasureSel sigma aa bb)
        =ᶠ[atTop] (fun sigma : ℝ =>
          (Real.exp (-(2 * sigma)) * (2 * sigma) ^ bb *
            (∫ x in (0 : ℝ)..1, (2 * sigma * (1 - x)) ^ n * Real.exp (2 * sigma * x) *
              x ^ (aa - 1) * (1 - x) ^ (bb - 1))) /
          (Real.exp (-(2 * sigma)) * (2 * sigma) ^ bb *
            (∫ x in (0 : ℝ)..1, Real.exp (2 * sigma * x) *
              x ^ (aa - 1) * (1 - x) ^ (bb - 1)))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with sigma hs
      rw [integral_wrightMeasureSel_eq_wrightDensitySel sigma haa hbb
        (fun x : ℝ => (2 * sigma * (1 - x)) ^ n) (by fun_prop)]
      simp only [wrightDensitySel, wrightDensity, mul_assoc]
      have hK : Real.exp (-(2 * sigma)) * (2 * sigma) ^ bb ≠ 0 := by positivity
      simpa only [mul_assoc] using (mul_div_mul_left
        (∫ x in (0 : ℝ)..1, (2 * sigma * (1 - x)) ^ n * Real.exp (2 * sigma * x) *
          x ^ (aa - 1) * (1 - x) ^ (bb - 1))
        (∫ x in (0 : ℝ)..1, Real.exp (2 * sigma * x) *
          x ^ (aa - 1) * (1 - x) ^ (bb - 1)) hK).symm
    exact Tendsto.congr' heq.symm
      (by simpa only [Function.comp_def, Pi.div_apply, id_eq] using hscaled)
  refine ⟨hpositive a b ha hb, ?_⟩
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
  have heq (sigma : ℝ) :
      (∫ x, ((-2 * sigma) * x) ^ n ∂wrightMeasureSel sigma a b) =
        ∫ y, (2 * (-sigma) * (1 - y)) ^ n ∂wrightMeasureSel (-sigma) b a := by
    rw [← href sigma, integral_map_equiv E]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ((-2 * sigma) * x) ^ n = (2 * (-sigma) * (1 - (1 - x))) ^ n
      congr 1
      ring
  have hl := (hpositive b a hb ha).comp tendsto_neg_atBot_atTop
  exact Tendsto.congr' (Eventually.of_forall fun sigma => (heq sigma).symm)
    (by simpa only [Function.comp_def] using hl)

end Rhone.Diffusion
