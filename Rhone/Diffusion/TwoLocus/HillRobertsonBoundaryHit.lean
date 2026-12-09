/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.HillRobertsonFixationPath
public import Rhone.Diffusion.WrightFisher.AbsorptionPolynomial
public import Rhone.Diffusion.ChainPathLimit
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Finite focal absorption time in the Hill–Robertson diffusion

Source: durrett2008, §8.3, Theorem 8.14. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Rhone.Probability
open scoped NNReal

/-- Source: durrett2008, §8.3, Theorem 8.14. -/
theorem IsHillRobertsonDiffusionLaw.boundary_hit_ae
    {σ p q : ℝ} (hσ : 0 ≤ σ) {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    ∀ᵐ w ∂P, ∃ t, (w t).1 = 0 ∨ (w t).1 = 1 := by
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ × ℝ)
  let proj : E → C(ℝ≥0, ℝ) := fun w => (⟨Prod.fst, continuous_fst⟩ : C(ℝ × ℝ, ℝ)).comp w
  let A : Set E := proj ⁻¹' (⋃ n : ℕ, wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0))ᶜ
  have hA : MeasurableSet A :=
    ((MeasurableSet.iUnion fun n : ℕ => (isClosed_wfHitsBy 0 (n : ℝ≥0)).measurableSet.union
      (isClosed_wfHitsBy 1 (n : ℝ≥0)).measurableSet).compl).preimage
      ((⟨Prod.fst, continuous_fst⟩ : C(ℝ × ℝ, ℝ)).continuous_postcomp.measurable)
  have hno (w : E) (hw : w ∈ A) (t : ℝ≥0) : (w t).1 ≠ 0 ∧ (w t).1 ≠ 1 := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨fun he => hw (mem_iUnion.mpr ⟨n, Or.inl ⟨t, hn, he⟩⟩),
      fun he => hw (mem_iUnion.mpr ⟨n, Or.inr ⟨t, hn, he⟩⟩)⟩
  let κ := Real.exp (-σ)
  have hκ : 0 < κ := Real.exp_pos _
  let F (n : ℕ) (x y : ℝ) := (wfAbsorptionPolynomial n).eval x * Real.exp (-(σ * y))
  let V (n : ℕ) (x : ℝ) := (wfInteriorPolynomial (n + 1)).eval (clampUnit x)
  let G (n : ℕ) (x y : ℝ) := Real.exp (-(σ * clampUnit y)) *
    (V n x + σ ^ 2 * clampUnit y * (1 - clampUnit y) / 2 *
      (wfAbsorptionPolynomial n).eval (clampUnit x))
  have hPoly (n : ℕ) : ContDiff ℝ 2 (fun x : ℝ => (wfAbsorptionPolynomial n).eval x) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (wfAbsorptionPolynomial n) 2
  have hGen (n : ℕ) (x y : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      hillRobertsonGenerator σ (F n) x y = -(G n x y) := by
    rw [show F n = (fun x y => (wfAbsorptionPolynomial n).eval x * Real.exp (-(σ * y))) from rfl,
      hillRobertsonGenerator_exp_tilt σ x y (hPoly n),
      wfGenerator_wfAbsorptionPolynomial]
    simp only [G, V, clampUnit_of_mem hx, clampUnit_of_mem hy]
    ring
  have hE (y : ℝ) : Real.exp (-(σ * clampUnit y)) ∈ Icc κ 1 := by
    constructor
    · have hmul : σ * clampUnit y ≤ σ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (clampUnit_mem y).2 hσ
      exact Real.exp_le_exp.mpr (neg_le_neg hmul)
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hσ (clampUnit_mem y).1))
  have hV (n : ℕ) (x : ℝ) : V n x ∈ Icc 0 1 :=
    wfInteriorPolynomial_bounds (n + 1) (by omega) (clampUnit_mem x)
  have hG (n : ℕ) (x y : ℝ) : κ * V n x ≤ G n x y := by
    have hnon := mul_nonneg (mul_nonneg (sq_nonneg σ) (clampUnit_mem y).1)
      (sub_nonneg.mpr (clampUnit_mem y).2)
    have hcomp : 0 ≤ σ ^ 2 * clampUnit y * (1 - clampUnit y) / 2 *
        (wfAbsorptionPolynomial n).eval (clampUnit x) :=
      mul_nonneg (div_nonneg hnon (by norm_num)) (wfAbsorptionPolynomial_bounds n (clampUnit_mem x)).1
    exact (mul_le_mul_of_nonneg_right (hE y).1 (hV n x).1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcomp) (Real.exp_pos _).le)
  have hGc (n : ℕ) : Continuous (fun z : ℝ × ℝ => G n z.1 z.2) := by
    have hx := continuous_clampUnit.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have hy := continuous_clampUnit.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    have hVc := (wfInteriorPolynomial (n + 1)).continuous.comp hx
    have hAc := (wfAbsorptionPolynomial n).continuous.comp hx
    have hσc : Continuous (fun _ : ℝ × ℝ => σ) := continuous_const
    exact (Real.continuous_exp.comp (hσc.mul hy).neg).mul
      (hVc.add (((((hσc.pow 2).mul hy).mul (continuous_const.sub hy)).div_const 2).mul hAc))
  have hGbound (n : ℕ) (x y : ℝ) : ‖G n x y‖ ≤ 1 + σ ^ 2 := by
    have hy := clampUnit_mem y
    have hn := wfAbsorptionPolynomial_bounds n (clampUnit_mem x)
    have hq1 : clampUnit y * (1 - clampUnit y) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr hy.2)).trans (by linarith [hy.1])
    have hprod : σ ^ 2 * clampUnit y * (1 - clampUnit y) / 2 ≤ σ ^ 2 / 2 := by
      calc
        _ = σ ^ 2 / 2 * (clampUnit y * (1 - clampUnit y)) := by ring
        _ ≤ _ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1
            (div_nonneg (sq_nonneg σ) (by norm_num : (0 : ℝ) ≤ 2))
    have hb0 : 0 ≤ σ ^ 2 * clampUnit y * (1 - clampUnit y) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg σ) hy.1) (sub_nonneg.mpr hy.2)) (by norm_num)
    have hsub := mul_le_mul hprod hn.2 hn.1 (div_nonneg (sq_nonneg σ) (by norm_num))
    have hsum : 0 ≤ V n x + σ ^ 2 * clampUnit y * (1 - clampUnit y) / 2 *
        (wfAbsorptionPolynomial n).eval (clampUnit x) := add_nonneg (hV n x).1 (mul_nonneg hb0 hn.1)
    rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hκ.le (hV n x).1).trans (hG n x y))]
    calc
      _ ≤ 1 * (V n x + σ ^ 2 * clampUnit y * (1 - clampUnit y) / 2 *
          (wfAbsorptionPolynomial n).eval (clampUnit x)) :=
        mul_le_mul_of_nonneg_right (hE y).2 hsum
      _ ≤ _ := by nlinarith only [(hV n x).2, hsub]
  have hfinite (T : ℝ≥0) : (T : ℝ) * P.real A ≤ 2 / κ := by
    let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
    have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top.ne)
    let U (z : E × ℝ) := z.1 z.2.toNNReal
    have hUc : Continuous U := continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    let X (n : ℕ) (z : E × ℝ) := V n (U z).1
    let Y (n : ℕ) (z : E × ℝ) := G n (U z).1 (U z).2
    have hXc (n : ℕ) : Continuous (X n) := (wfInteriorPolynomial (n + 1)).continuous.comp
      (continuous_clampUnit.comp (continuous_fst.comp hUc))
    have hYi (n : ℕ) : Integrable (Y n) (P.prod ν) :=
      (integrable_const (1 + σ ^ 2)).mono' ((hGc n).comp hUc).aestronglyMeasurable
        (ae_of_all _ fun z => hGbound n (U z).1 (U z).2)
    have hXi (n : ℕ) : Integrable (X n) (P.prod ν) :=
      (integrable_const (1 : ℝ)).mono' (hXc n).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [show X n z = V n (U z).1 from rfl, Real.norm_eq_abs, abs_of_nonneg (hV n _).1]
          exact (hV n _).2)
    have hYinteg (n : ℕ) : (∫ z, Y n z ∂P.prod ν) ≤ 2 := by
      let Z (t : ℝ≥0) (w : E) := F n (w t).1 (w t).2
      have hF : ContDiff ℝ 2 (fun z : ℝ × ℝ => F n z.1 z.2) := by
        have he : ContDiff ℝ 2 (fun z : ℝ × ℝ => Real.exp (-(σ * z.2))) := by fun_prop
        exact ((hPoly n).comp contDiff_fst).mul he
      have hZ (t : ℝ≥0) : ∀ᵐ w ∂P, Z t w ∈ Icc 0 2 := by
        filter_upwards [hP.mem] with w hw
        obtain ⟨hx, hxy, hy⟩ := hw t
        have hz := wfAbsorptionPolynomial_bounds n ⟨hx, hxy.trans hy⟩
        have hy0 := hx.trans hxy
        have he := Real.exp_pos (-(σ * (w t).2))
        have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hσ hy0))
        exact ⟨mul_nonneg hz.1 he.le, by
          simpa only [mul_one] using mul_le_mul hz.2 he1 he.le (by norm_num : (0 : ℝ) ≤ 2)⟩
      have hZi (t : ℝ≥0) : Integrable (Z t) P :=
        (integrable_const (2 : ℝ)).mono' (hF.continuous.comp (continuous_eval_const t)).aestronglyMeasurable
          ((hZ t).mono fun w hw => by simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2)
      let J (w : E) := ∫ u, Y n (w, u) ∂ν
      have hJi : Integrable J P := (hYi n).integral_prod_left
      have heq : ∀ᵐ w ∂P,
          (∫ u in (0 : ℝ)..(T : ℝ), hillRobertsonGenerator σ (F n)
            (w u.toNNReal).1 (w u.toNNReal).2) = -J w := by
        filter_upwards [hP.mem] with w hw
        have hpoint (u : ℝ) : hillRobertsonGenerator σ (F n)
            (w u.toNNReal).1 (w u.toNNReal).2 = -(Y n (w, u)) := by
          obtain ⟨hx, hxy, hy⟩ := hw u.toNNReal
          exact hGen n _ _ ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
        simp only [hpoint, intervalIntegral.integral_neg, J, ν]
        rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ T from T.2)]
      have hm : (∫ w, Z T w - Z 0 w - (-J w) ∂P) = 0 := by
        calc
          _ = ∫ w, F n (w T).1 (w T).2 - F n (w 0).1 (w 0).2 -
              (∫ u in (0 : ℝ)..(T : ℝ), hillRobertsonGenerator σ (F n)
                (w u.toNNReal).1 (w u.toNNReal).2) ∂P := by
            apply integral_congr_ae
            filter_upwards [heq] with w hw
            rw [hw]
          _ = 0 := hP.dynkin (F n) hF T
      have hsplit := integral_sub (f := fun w => Z T w - Z 0 w) (g := fun w => -J w)
        ((hZi T).sub (hZi 0)) hJi.neg
      rw [hsplit, integral_sub (hZi T) (hZi 0), integral_neg] at hm
      rw [integral_prod _ (hYi n)]
      have hlo : 0 ≤ ∫ w, Z T w ∂P := integral_nonneg_of_ae ((hZ T).mono fun _ hw => hw.1)
      have hhi : (∫ w, Z 0 w ∂P) ≤ 2 := by
        simpa using integral_mono_ae (hZi 0) (integrable_const (2 : ℝ)) ((hZ 0).mono fun _ hw => hw.2)
      change (∫ w, J w ∂P) ≤ _
      linarith only [hm, hlo, hhi]
    have hXbound (n : ℕ) : (∫ z, X n z ∂P.prod ν) ≤ 2 / κ := by
      have hc := integral_mono ((hXi n).const_mul κ) (hYi n) (fun z => hG n (U z).1 (U z).2)
      rw [integral_const_mul] at hc
      exact (le_div_iff₀ hκ).2 (by linarith [hYinteg n])
    let I (z : E × ℝ) := (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (clampUnit (U z).1)
    have hIc : Measurable I := (measurable_const.indicator measurableSet_Ioo).comp
      (continuous_clampUnit.comp (continuous_fst.comp hUc)).measurable
    have hlim := tendsto_integral_of_dominated_convergence (fun _ : E × ℝ => (1 : ℝ))
      (fun n => (hXc n).aestronglyMeasurable) (integrable_const (μ := P.prod ν) (1 : ℝ))
      (fun n => ae_of_all _ fun z => by
        rw [show X n z = V n (U z).1 from rfl, Real.norm_eq_abs, abs_of_nonneg (hV n _).1]
        exact (hV n _).2)
      (ae_of_all _ fun z => tendsto_wfInteriorPolynomial_eval (clampUnit_mem (U z).1))
    have hIbound : (∫ z, I z ∂P.prod ν) ≤ 2 / κ :=
      le_of_tendsto hlim (Eventually.of_forall hXbound)
    let L (z : E × ℝ) := (A.indicator (fun _ => (1 : ℝ))) z.1
    have hLi : Integrable L (P.prod ν) :=
      (integrable_const (1 : ℝ)).indicator (hA.preimage measurable_fst)
    have hIi : Integrable I (P.prod ν) := (integrable_const (1 : ℝ)).mono' hIc.aestronglyMeasurable
      (ae_of_all _ fun z => by by_cases hz : clampUnit (U z).1 ∈ Ioo 0 1 <;> simp [I, hz])
    have hp (w : E) (hw : ∀ t, 0 ≤ (w t).1 ∧ (w t).1 ≤ (w t).2 ∧ (w t).2 ≤ 1) (u : ℝ) :
        L (w, u) ≤ I (w, u) := by
      by_cases hwA : w ∈ A
      · obtain ⟨hx, hxy, hy⟩ := hw u.toNNReal
        have hunit : (w u.toNNReal).1 ∈ Icc 0 1 := ⟨hx, hxy.trans hy⟩
        have hne := hno w hwA u.toNNReal
        have hint : (w u.toNNReal).1 ∈ Ioo 0 1 :=
          ⟨lt_of_le_of_ne hx hne.1.symm, lt_of_le_of_ne hunit.2 hne.2⟩
        simp only [L, I, U, clampUnit_of_mem hunit, indicator_of_mem hwA, indicator_of_mem hint, le_refl]
      · simp only [L, indicator_of_notMem hwA]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    have hLc : Measurable L := (measurable_const.indicator hA).comp measurable_fst
    have hlo := integral_mono_ae hLi hIi ((Measure.ae_prod_iff_ae_ae (measurableSet_le hLc hIc)).2
      (hP.mem.mono fun w hw => ae_of_all _ fun u => hp w hw u))
    have hmass : (∫ z, L z ∂P.prod ν) = (T : ℝ) * P.real A := by
      rw [integral_prod _ hLi]
      simp only [L, integral_const, smul_eq_mul]
      have hv : ν.real univ = (T : ℝ) := by
        simp [ν, Measure.real, Real.volume_Ioc]
      rw [hv, integral_const_mul, integral_indicator hA]
      simp [Measure.real]
    rw [hmass] at hlo
    exact hlo.trans hIbound
  have hnull : P A = 0 := (measureReal_eq_zero_iff (measure_ne_top P A)).mp (by
    by_contra h
    have hpos : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    let T : ℝ≥0 := ⟨(2 / κ + 1) / P.real A, by positivity⟩
    have h := hfinite T
    change (2 / κ + 1) / P.real A * P.real A ≤ 2 / κ at h
    rw [div_mul_cancel₀ _ hpos.ne'] at h
    linarith)
  have ha : ∀ᵐ w ∂P, w ∉ A := by simpa [ae_iff] using hnull
  filter_upwards [ha] with w hw
  change proj w ∉ (⋃ n : ℕ, wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0))ᶜ at hw
  obtain ⟨n, hn⟩ := mem_iUnion.mp (not_not.mp hw)
  rcases hn with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact ⟨t, Or.inl ht⟩
  · exact ⟨t, Or.inr ht⟩

end Rhone.Diffusion
