/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure
public import Rhone.Diffusion.KimuraScaleGeometry
public import Rhone.Diffusion.WrightFisher.FiniteAbsorption
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Finite selected Wright–Fisher boundary absorption -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

theorem interiorOccupation_bound_of_harmonic_scale
    {b : ℝ → ℝ} (hb : Continuous b) {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv H z)
    (hgen : ∀ z, wfDriftGenerator b H z = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsMartingaleSolution (wfDriftGenerator b) polynomialFunctions (Icc 0 1) x P →
      ∀ T : ℝ≥0, (∫ w, wfInteriorOccupation T w ∂P) ≤ K := by
  have hh := hH
  obtain ⟨m, M, hm, hM, hg⟩ := normalizedScale_geometry hH H0 H1 hpos
  let h := H
  let c := m ^ 2 / M ^ 2
  have hc : 0 < c := div_pos (pow_pos hm _) (pow_pos hM _)
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hd₁ : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).1 hh |>.2.2
  have hd₂ : Differentiable ℝ (deriv h) := hd₁.differentiable (by norm_num)
  have hunit : ∀ z ∈ Icc (0 : ℝ) 1, h z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    rcases hg z hz with ⟨_, _, hlo, _, hclo, _⟩
    have ha := mul_nonneg hm.le hz.1
    have hb := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
    constructor
    · dsimp [h]
      linarith only [hlo, ha]
    · dsimp [h]
      linarith only [hclo, hb]
  have hstrict : ∀ z ∈ Ioo (0 : ℝ) 1, h z ∈ Ioo (0 : ℝ) 1 := by
    intro z hz
    rcases hg z ⟨hz.1.le, hz.2.le⟩ with ⟨_, _, hlo, _, hclo, _⟩
    have ha := mul_pos hm hz.1
    have hb := mul_pos hm (sub_pos.mpr hz.2)
    constructor
    · dsimp [h]
      linarith only [hlo, ha]
    · dsimp [h]
      linarith only [hclo, hb]
  have hchain : ∀ (p : ℝ[X]) (z : ℝ),
      wfDriftGenerator b (fun y => p.eval (h y)) z =
        z * (1 - z) / 2 * deriv h z ^ 2 * p.derivative.derivative.eval (h z) := by
    intro p z
    have h₁ : deriv (fun y => p.eval (h y)) =
        fun y => p.derivative.eval (h y) * deriv h y := by
      funext y
      exact ((p.hasDerivAt (h y)).comp y (hd y).hasDerivAt).deriv
    have h₂ : deriv (deriv (fun y => p.eval (h y))) z =
        (p.derivative.derivative.eval (h z) * deriv h z) * deriv h z +
          p.derivative.eval (h z) * deriv (deriv h) z := by
      rw [h₁]
      exact (((p.derivative.hasDerivAt (h z)).comp z (hd z).hasDerivAt).mul
        (hd₂ z).hasDerivAt).deriv
    have hz : z * (1 - z) / 2 * deriv (deriv h) z +
        b z * deriv h z = 0 := by
      simpa only [h, wfDriftGenerator, wfGenerator] using hgen z
    rw [wfDriftGenerator, wfGenerator, h₂, h₁]
    calc
      _ = z * (1 - z) / 2 * deriv h z ^ 2 * p.derivative.derivative.eval (h z) +
          p.derivative.eval (h z) * (z * (1 - z) / 2 * deriv (deriv h) z +
            b z * deriv h z) := by ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  have hineq : ∀ n z, z ∈ Icc (0 : ℝ) 1 →
      c * (wfInteriorPolynomial (n + 1)).eval (h z) ≤
        -wfDriftGenerator b
          (fun y => (wfAbsorptionPolynomial n).eval (h y)) z := by
    intro n z hz
    rw [hchain]
    by_cases hz0 : z = 0
    · subst z
      simp [h, H0, wfInteriorPolynomial]
    by_cases hz1 : z = 1
    · subst z
      simp [h, H1, wfInteriorPolynomial]
    have hzi : z ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩
    have hhi := hstrict z hzi
    rcases hg z hz with ⟨hdlo, _, _, hhiM, _, hchiM⟩
    have hprod : 0 < h z * (1 - h z) := mul_pos hhi.1 (sub_pos.mpr hhi.2)
    have hzprod : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
    have hupper : h z * (1 - h z) ≤ M ^ 2 * (z * (1 - z)) := by
      calc
        _ ≤ (M * z) * (M * (1 - z)) :=
          mul_le_mul hhiM hchiM (sub_nonneg.mpr (hunit z hz).2)
            (mul_nonneg hM.le hz.1)
        _ = _ := by ring
    have hsq : m ^ 2 ≤ deriv h z ^ 2 := by
      exact pow_le_pow_left₀ hm.le hdlo 2
    have hcoef : c * (h z * (1 - h z)) ≤ z * (1 - z) * deriv h z ^ 2 := by
      calc
        _ ≤ c * (M ^ 2 * (z * (1 - z))) :=
          mul_le_mul_of_nonneg_left hupper hc.le
        _ = m ^ 2 * (z * (1 - z)) := by
          dsimp [c]
          field_simp
        _ ≤ deriv h z ^ 2 * (z * (1 - z)) :=
          mul_le_mul_of_nonneg_right hsq hzprod
        _ = _ := by ring
    let D := -(wfAbsorptionPolynomial n).derivative.derivative.eval (h z) / 2
    have he : h z * (1 - h z) * D = (wfInteriorPolynomial (n + 1)).eval (h z) := by
      have he := wfGenerator_wfAbsorptionPolynomial n (h z)
      rw [wfGenerator_eval] at he
      dsimp [D]
      linarith only [he]
    have hD : 0 ≤ D := nonneg_of_mul_nonneg_right
      (he.symm ▸ (wfInteriorPolynomial_bounds (n + 1) (by omega) (hunit z hz)).1) hprod
    have hp := mul_le_mul_of_nonneg_right hcoef hD
    calc
      _ = c * (h z * (1 - h z) * D) := by rw [he]
      _ ≤ (z * (1 - z) * deriv h z ^ 2) * D := by simpa only [mul_assoc] using hp
      _ = _ := by dsimp [D]; ring
  refine ⟨2 / c, div_pos (by norm_num) hc, ?_⟩
  intro x P hP T
  have := hP.isProbabilityMeasure
  let E := C(ℝ≥0, ℝ)
  let F (n : ℕ) (w : E) := (wfAbsorptionPolynomial n).eval (h (w T))
  let G (n : ℕ) (w : E) (u : ℝ) :=
    (wfInteriorPolynomial (n + 1)).eval (h (w u.toNNReal))
  let O (n : ℕ) (w : E) := ∫ u in (0 : ℝ)..(T : ℝ), G n w u
  let A (n : ℕ) (z : ℝ) := -wfDriftGenerator b
    (fun y => (wfAbsorptionPolynomial n).eval (h y)) z
  let J (n : ℕ) (w : E) := ∫ u in (0 : ℝ)..(T : ℝ), A n (w u.toNNReal)
  have hGc : ∀ n, Continuous (G n).uncurry := fun n =>
    ((wfInteriorPolynomial (n + 1)).continuous.comp hh.continuous).comp
      (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hOc : ∀ n, Continuous (O n) := fun n =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hGc n) _ _
  have hGtime : ∀ n w, Continuous (G n w) := fun n w =>
    (hGc n).comp (continuous_const.prodMk continuous_id)
  have hAc : ∀ n, Continuous (A n) := by
    intro n
    have he : A n = fun z => -(z * (1 - z) / 2 * deriv h z ^ 2 *
        (wfAbsorptionPolynomial n).derivative.derivative.eval (h z)) := by
      funext z
      exact congrArg Neg.neg (hchain _ z)
    rw [he]
    exact ((continuous_id.mul (continuous_const.sub continuous_id)).div_const 2 |>.mul
      (hd₁.continuous.pow 2) |>.mul
      ((wfAbsorptionPolynomial n).derivative.derivative.continuous.comp hh.continuous)).neg
  have hJc : ∀ n, Continuous (J n) := fun n =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : E) (u : ℝ) => A n (w u.toNNReal))
      ((hAc n).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  have hJi : ∀ n, Integrable (J n) P := by
    intro n
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hAc n).continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.mono' (integrable_const (B * |(T : ℝ) - 0|))
      (hJc n).aestronglyMeasurable ?_
    filter_upwards [hP.mem] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hB _ (hw _)
  have hOb : ∀ n, ∀ᵐ w ∂P, ‖O n w‖ ≤ (T : ℝ) := by
    intro n
    filter_upwards [hP.mem] with w hw
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := G n w) (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ))
      (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..(T : ℝ), G n w u‖ ≤ (T : ℝ)
      calc
        _ ≤ 1 * |(T : ℝ) - 0| := hb
        _ = (T : ℝ) := by
          rw [one_mul, sub_zero]
          exact abs_of_nonneg (show (0 : ℝ) ≤ (T : ℝ) from T.2)
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hunit _ (hw _))).2
      · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hunit _ (hw _))).1
  have hOi : ∀ n, Integrable (O n) P := fun n =>
    Integrable.mono' (integrable_const (T : ℝ)) (hOc n).aestronglyMeasurable (hOb n)
  have hFi : ∀ n, Integrable (F n) P := by
    intro n
    refine Integrable.mono' (integrable_const (2 : ℝ))
      (((wfAbsorptionPolynomial n).continuous.comp hh.continuous).comp
        (continuous_eval_const T)).aestronglyMeasurable ?_
    filter_upwards [hP.mem] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (wfAbsorptionPolynomial_bounds n (hunit _ (hw T))).2
    · exact (wfAbsorptionPolynomial_bounds n (hunit _ (hw T))).1
  have hstarti : ∀ n, Integrable
      (fun w : E => (wfAbsorptionPolynomial n).eval (h (w 0))) P := by
    intro n
    apply (integrable_const ((wfAbsorptionPolynomial n).eval (h x))).congr
    filter_upwards [hP.start] with w hw
    rw [hw]
  have hEn : ∀ n, (∫ w, O n w ∂P) ≤ 2 / c := by
    intro n
    have hf : ContDiff ℝ 2 (fun y => (wfAbsorptionPolynomial n).eval (h y)) := by
      have hp : ContDiff ℝ 2 (fun z => (wfAbsorptionPolynomial n).eval z) := by
        simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (wfAbsorptionPolynomial n) 2
      exact hp.comp hh
    have hm := hP.wfDrift_martingale_contDiff hb hf 0 T zero_le 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    have hneg : ∀ w : E, -(∫ u in (0 : ℝ)..(T : ℝ),
        wfDriftGenerator b
          (fun y => (wfAbsorptionPolynomial n).eval (h y)) (w u.toNNReal)) = J n w := by
      intro w
      exact (intervalIntegral.integral_neg (f := fun u =>
        wfDriftGenerator b
          (fun y => (wfAbsorptionPolynomial n).eval (h y)) (w u.toNNReal))).symm
    simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      sub_eq_add_neg, hneg] at hm
    have he := integral_add ((hFi n).sub (hstarti n)) (hJi n)
    have hs := integral_sub (hFi n) (hstarti n)
    simp only [Pi.sub_apply] at he hs
    change (∫ w, F n w - (wfAbsorptionPolynomial n).eval (h (w 0)) + J n w ∂P) = 0 at hm
    rw [he, hs] at hm
    have hx : (∫ w : E, (wfAbsorptionPolynomial n).eval (h (w 0)) ∂P) =
        (wfAbsorptionPolynomial n).eval (h x) := by
      calc
        _ = ∫ _w : E, (wfAbsorptionPolynomial n).eval (h x) ∂P :=
          integral_congr_ae (hP.start.mono fun w hw =>
            congrArg (fun y => (wfAbsorptionPolynomial n).eval (h y)) hw)
        _ = (wfAbsorptionPolynomial n).eval (h x) := by
          simpa only [probReal_univ, one_smul] using
            (integral_const (μ := P) ((wfAbsorptionPolynomial n).eval (h x)))
    rw [hx] at hm
    have hn : 0 ≤ ∫ w, F n w ∂P := integral_nonneg_of_ae
      (hP.mem.mono fun w hw => (wfAbsorptionPolynomial_bounds n (hunit _ (hw T))).1)
    have hxbound := (wfAbsorptionPolynomial_bounds n (hunit _ hP.start_mem)).2
    have hpoint : ∀ᵐ w ∂P, c * O n w ≤ J n w := by
      filter_upwards [hP.mem] with w hw
      have hi : IntervalIntegrable (fun u => c * G n w u) volume 0 (T : ℝ) :=
        (hGtime n w).intervalIntegrable _ _ |>.const_mul c
      have hj : IntervalIntegrable (fun u => A n (w u.toNNReal)) volume 0 (T : ℝ) :=
        ((hAc n).comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
      have hp := intervalIntegral.integral_mono_on T.2 hi hj
        (fun u _ => hineq n _ (hw _))
      rw [intervalIntegral.integral_const_mul] at hp
      exact hp
    have hcmp := integral_mono_ae ((hOi n).const_mul c) (hJi n) hpoint
    rw [integral_const_mul] at hcmp
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hm, hn, hxbound, hcmp]
  have hconv : ∀ᵐ w ∂P, Tendsto (fun n => O n w) atTop
      (𝓝 (wfInteriorOccupation T w)) := by
    filter_upwards [hP.mem] with w hw
    have hind : ∀ u : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))
        (h (w u.toNNReal)) =
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal) := by
      intro u
      by_cases hz0 : w u.toNNReal = 0
      · simp [hz0, h, H0]
      by_cases hz1 : w u.toNNReal = 1
      · simp [hz1, h, H1]
      have hzi : w u.toNNReal ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (hw _).1 (Ne.symm hz0), lt_of_le_of_ne (hw _).2 hz1⟩
      simp only [indicator_of_mem hzi, indicator_of_mem (hstrict _ hzi)]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (1 : ℝ))
    · exact Eventually.of_forall fun n => (hGtime n w).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hunit _ (hw _))).2
        · exact (wfInteriorPolynomial_bounds (n + 1) (by omega) (hunit _ (hw _))).1
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun u _ => by
        change Tendsto (fun n => (wfInteriorPolynomial (n + 1)).eval (h (w u.toNNReal)))
          atTop (𝓝 ((Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => 1) (w u.toNNReal)))
        rw [← hind u]
        exact tendsto_wfInteriorPolynomial_eval (hunit _ (hw u.toNNReal))
  have hlim := tendsto_integral_of_dominated_convergence
    (fun _ : E => (T : ℝ)) (fun n => (hOc n).aestronglyMeasurable)
    (integrable_const _) hOb hconv
  exact le_of_tendsto hlim (Eventually.of_forall hEn)

theorem selected_interiorOccupation_bound (sigma : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ} {P : Measure C(ℝ≥0, ℝ)},
      IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P →
      ∀ T : ℝ≥0, (∫ w, wfInteriorOccupation T w ∂P) ≤ K := by
  obtain ⟨hf, m, _, hm, _, hg⟩ := kimuraFixationFn_geometry sigma
  obtain ⟨K, hK, hbound⟩ := interiorOccupation_bound_of_harmonic_scale
    (b := fun z => sigma * z * (1 - z)) (by fun_prop) hf
    (kimuraFixationFn_zero sigma) (kimuraFixationFn_one sigma)
    (fun z hz => hm.trans_le (hg z hz).1)
    (fun z => by simpa only [wfDriftGenerator, wfGeneratorSel, mul_assoc] using
      wfGeneratorSel_kimuraFixationFn sigma z)
  exact ⟨K, hK, fun hP => hbound hP.toGenicDrift⟩

theorem boundary_hit_ae_of_interiorOccupation_le
    {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1)
    {K : ℝ} (hK : ∀ T : ℝ≥0, (∫ w, wfInteriorOccupation T w ∂P) ≤ K) :
    ∀ᵐ w ∂P, ∃ t : ℝ≥0, w t = 0 ∨ w t = 1 := by
  classical
  let E := C(ℝ≥0, ℝ)
  let A : Set E := (⋃ n : ℕ,
    wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0))ᶜ
  have hAm : MeasurableSet A :=
    (MeasurableSet.iUnion fun n : ℕ =>
      (isClosed_wfHitsBy 0 (n : ℝ≥0)).measurableSet.union
        (isClosed_wfHitsBy 1 (n : ℝ≥0)).measurableSet).compl
  have hno : ∀ w ∈ A, ∀ t : ℝ≥0, w t ≠ 0 ∧ w t ≠ 1 := by
    intro w hw t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hnot : w ∉ wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0) := by
      intro hh
      exact hw (mem_iUnion.mpr ⟨n, hh⟩)
    exact ⟨fun h => hnot (Or.inl ⟨t, hn, h⟩),
      fun h => hnot (Or.inr ⟨t, hn, h⟩)⟩
  have hnonneg : ∀ T w, 0 ≤ wfInteriorOccupation T w := by
    intro T w
    exact intervalIntegral.integral_nonneg_of_forall T.2 fun u =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hi : ∀ T, Integrable (wfInteriorOccupation T) P := by
    intro T
    have hc : Continuous (fun p : E × ℝ => p.1 p.2.toNNReal) :=
      continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    have hm : StronglyMeasurable (fun p : E × ℝ =>
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (p.1 p.2.toNNReal)) :=
      ((measurable_const.indicator measurableSet_Ioo).comp hc.measurable).stronglyMeasurable
    have hmi := hm.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
    have hmeas : AEStronglyMeasurable (wfInteriorOccupation T) P := by
      change AEStronglyMeasurable (fun w : E => ∫ u in (0 : ℝ)..(T : ℝ),
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) P
      have heq : (fun w : E => ∫ u in (0 : ℝ)..(T : ℝ),
          (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) =
          (fun w : E => ∫ u in Ioc (0 : ℝ) (T : ℝ),
          (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)) := by
        funext w
        exact intervalIntegral.integral_of_le T.2
      rw [heq]
      exact hmi.aestronglyMeasurable
    refine Integrable.mono' (integrable_const (T : ℝ)) hmeas (ae_of_all _ fun w => ?_)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ => (Ioo (0 : ℝ) 1).indicator
        (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal))
      (a := (0 : ℝ)) (b := (T : ℝ)) (C := (1 : ℝ)) (fun u _ => ?_)
    · change ‖∫ u in (0 : ℝ)..(T : ℝ),
        (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) (w u.toNNReal)‖ ≤ (T : ℝ)
      calc
        _ ≤ 1 * |(T : ℝ) - 0| := hb
        _ = (T : ℝ) := by
          rw [one_mul, sub_zero]
          exact abs_of_nonneg (show (0 : ℝ) ≤ (T : ℝ) from T.2)
    · by_cases hu : w u.toNNReal ∈ Ioo (0 : ℝ) 1 <;> simp [hu]
  have hbound : ∀ n : ℕ, (n : ℝ) * P.real A ≤ K := by
    intro n
    have hind : Integrable (A.indicator (fun _ : E => (n : ℝ))) P :=
      (integrable_const _).indicator hAm
    have hle : ∀ᵐ w ∂P, A.indicator (fun _ : E => (n : ℝ)) w ≤
        wfInteriorOccupation (n : ℝ≥0) w := by
      filter_upwards [hmem] with w hw
      by_cases hwa : w ∈ A
      · have he : wfInteriorOccupation (n : ℝ≥0) w = (n : ℝ) := by
          unfold wfInteriorOccupation
          have hh : ∀ u : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))
              (w u.toNNReal) = 1 := by
            intro u
            have hunit := hw u.toNNReal
            have hn := hno w hwa u.toNNReal
            exact indicator_of_mem (show w u.toNNReal ∈ Ioo (0 : ℝ) 1 from
              ⟨lt_of_le_of_ne hunit.1 (Ne.symm hn.1),
                lt_of_le_of_ne hunit.2 hn.2⟩) _
          simp_rw [hh]
          simp
        simp only [indicator_of_mem hwa]
        exact le_of_eq he.symm
      · simpa only [indicator_of_notMem hwa] using hnonneg (n : ℝ≥0) w
    have hh := (integral_mono_ae hind (hi (n : ℝ≥0)) hle).trans
      (hK (n : ℝ≥0))
    simpa only [integral_indicator_const _ hAm, smul_eq_mul, mul_comm] using hh
  have hzero : P.real A = 0 := by
    by_contra hh
    have hp : 0 < P.real A := lt_of_le_of_ne (measureReal_nonneg) (Ne.symm hh)
    obtain ⟨n, hn⟩ := exists_nat_gt (K / P.real A)
    have hg : K < (n : ℝ) * P.real A := (div_lt_iff₀ hp).mp hn
    exact (not_lt_of_ge (hbound n)) hg
  have hz : P A = 0 := (measureReal_eq_zero_iff).mp hzero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with w hw
  by_contra hn
  apply hw
  change w ∉ ⋃ n : ℕ, wfHitsBy 0 (n : ℝ≥0) ∪ wfHitsBy 1 (n : ℝ≥0)
  intro hu
  obtain ⟨n, hnn⟩ := mem_iUnion.mp hu
  rcases hnn with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact hn ⟨t, Or.inl ht⟩
  · exact hn ⟨t, Or.inr ht⟩

theorem IsWrightFisherSelectionMutationDiffusionLaw.boundary_hit_ae
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P) :
    ∀ᵐ w ∂P, ∃ t : ℝ≥0, w t = 0 ∨ w t = 1 := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨K, _, hK⟩ := selected_interiorOccupation_bound sigma
  exact boundary_hit_ae_of_interiorOccupation_le hP.mem (hK hP)

end Rhone.Diffusion
