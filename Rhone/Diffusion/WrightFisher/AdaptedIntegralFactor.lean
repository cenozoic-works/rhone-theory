/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.GroundStateDynkin
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Integration by parts against adapted finite-variation factors -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Set Filter Function

theorem integral_martingale_mul_integral_factor
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s t : ℝ} (hst : s ≤ t)
    {Y a A : Ω → ℝ → ℝ} (hY : Continuous (uncurry Y)) (ha : Continuous (uncurry a))
    (hAs : Continuous (fun w => A w s))
    (hA : ∀ w u, HasDerivAt (A w) (a w u) u)
    {C D E : ℝ} (hD : 0 ≤ D)
    (hYb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖Y w u‖ ≤ C)
    (hab : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖a w u‖ ≤ D)
    (hAb : ∀ᵐ w ∂P, ‖A w s‖ ≤ E)
    (hStart : (∫ w, A w s * (Y w t - Y w s) ∂P) = 0)
    (hDuring : ∀ u ∈ Icc s t, (∫ w, a w u * (Y w t - Y w u) ∂P) = 0) :
    (∫ w, (A w t * Y w t - A w s * Y w s -
      ∫ u in s..t, a w u * Y w u) ∂P) = 0 := by
  let H (w : Ω) (u : ℝ) := a w u * (Y w t - Y w u)
  have hYt : Continuous (fun w => Y w t) := hY.comp (continuous_id.prodMk continuous_const)
  have hYs : Continuous (fun w => Y w s) := hY.comp (continuous_id.prodMk continuous_const)
  have hH : Continuous (uncurry H) :=
    ha.mul ((hYt.comp continuous_fst).sub hY)
  have hHb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖H w u‖ ≤ D * (C + C) := by
    filter_upwards [hYb, hab] with w hw hv u hu
    change ‖a w u * (Y w t - Y w u)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hv u hu)
      ((norm_sub_le _ _).trans (add_le_add (hw t ⟨hst, le_rfl⟩) (hw u hu)))
      (norm_nonneg _) hD
  have hI (w : Ω) : ∫ u in s..t, a w u = A w t - A w s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hA w u)
      ((ha.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hpoint (w : Ω) :
      A w t * Y w t - A w s * Y w s - (∫ u in s..t, a w u * Y w u) =
        A w s * (Y w t - Y w s) + ∫ u in s..t, H w u := by
    have hw : Continuous (fun u => Y w u) :=
      hY.comp (continuous_const.prodMk continuous_id)
    have haw : Continuous (fun u => a w u) := ha.comp (continuous_const.prodMk continuous_id)
    have he (u : ℝ) : H w u = a w u * Y w t - a w u * Y w u := by
      simp only [H, mul_sub]
    simp_rw [he]
    rw [intervalIntegral.integral_sub (f := fun u => a w u * Y w t)
      (g := fun u => a w u * Y w u)
      ((haw.mul continuous_const).intervalIntegrable s t) ((haw.mul hw).intervalIntegrable s t),
      intervalIntegral.integral_mul_const, hI w]
    ring
  simp_rw [hpoint]
  have hStartInt : Integrable (fun w => A w s * (Y w t - Y w s)) P := by
    apply Integrable.of_bound (hAs.mul (hYt.sub hYs)).aestronglyMeasurable (E * (C + C))
    filter_upwards [hAb, hYb] with w hb hw
    change ‖A w s * (Y w t - Y w s)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hb
      ((norm_sub_le _ _).trans (add_le_add (hw t ⟨hst, le_rfl⟩) (hw s ⟨le_rfl, hst⟩)))
      (norm_nonneg _) ((norm_nonneg _).trans hb)
  have hEndInt : Integrable (fun w => ∫ u in s..t, H w u) P := by
    have hCont :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := H) hH s t
    apply Integrable.of_bound hCont.aestronglyMeasurable (D * (C + C) * |t - s|)
    filter_upwards [hHb] with w hb
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hst]
    exact fun u hu => hb u ⟨hu.1.le, hu.2⟩
  rw [integral_add hStartInt hEndInt, hStart, zero_add]
  simp_rw [intervalIntegral.integral_of_le hst]
  have h_prod :
      Integrable (uncurry H) (P.prod (volume.restrict (Ioc s t))) := by
    apply Integrable.of_bound hH.aestronglyMeasurable (D * (C + C))
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun z => ‖uncurry H z‖ ≤ D * (C + C))
      (measurableSet_le hH.measurable.norm measurable_const)).2
    filter_upwards [hHb] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hw u ⟨hu.1.le, hu.2⟩
  rw [integral_integral_swap h_prod]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hDuring u ⟨hu.1.le, hu.2⟩

theorem integral_dynkin_mul_integral_factor
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s t : ℝ} (hst : s ≤ t)
    {Y L a A : Ω → ℝ → ℝ}
    (hY : Continuous (uncurry Y)) (hL : Continuous (uncurry L)) (ha : Continuous (uncurry a))
    (hAs : Continuous (fun w => A w s))
    (hA : ∀ w u, HasDerivAt (A w) (a w u) u)
    {C K D E : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hYb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖Y w u‖ ≤ C)
    (hLb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖L w u‖ ≤ K)
    (hab : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖a w u‖ ≤ D)
    (hAb : ∀ᵐ w ∂P, ‖A w s‖ ≤ E)
    (hStart : (∫ w, A w s * (Y w t - Y w s - ∫ u in s..t, L w u) ∂P) = 0)
    (hDuring : ∀ u ∈ Icc s t,
      (∫ w, a w u * (Y w t - Y w u - ∫ v in u..t, L w v) ∂P) = 0) :
    (∫ w, (A w t * Y w t - A w s * Y w s -
      ∫ u in s..t, a w u * Y w u + A w u * L w u) ∂P) = 0 := by
  let J (w : Ω) (u : ℝ) := ∫ v in s..u, L w v
  let M (w : Ω) (u : ℝ) := Y w u - J w u
  have hLc (w : Ω) : Continuous (L w) := hL.comp (continuous_const.prodMk continuous_id)
  have hJ : Continuous (uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := s)
      (f := fun (wu : Ω × ℝ) v => L wu.1 v)
      (hL.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd
  have hM : Continuous (uncurry M) := hY.sub hJ
  have hdiff (w : Ω) (u : ℝ) :
      M w t - M w u = Y w t - Y w u - ∫ v in u..t, L w v := by
    have hi : IntervalIntegrable (L w) volume s u := (hLc w).intervalIntegrable s u
    have hj : IntervalIntegrable (L w) volume u t := (hLc w).intervalIntegrable u t
    have he : J w u + (∫ v in u..t, L w v) = J w t :=
      intervalIntegral.integral_add_adjacent_intervals hi hj
    dsimp only [M]
    linarith only [he]
  have hMb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖M w u‖ ≤ C + K * (t - s) := by
    filter_upwards [hYb, hLb] with w hy hl u hu
    have hj : ‖J w u‖ ≤ K * |u - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le hu.1]
      exact fun v hv => hl v ⟨hv.1.le, hv.2.trans hu.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hj
    exact (norm_sub_le _ _).trans (add_le_add (hy u hu) (hj.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s) hK)))
  have hCore := integral_martingale_mul_integral_factor hst hM ha hAs hA hD hMb hab hAb
    (by simpa only [hdiff] using hStart) (fun u hu => by simpa only [hdiff] using hDuring u hu)
  have hpoint (w : Ω) :
      A w t * M w t - A w s * M w s - (∫ u in s..t, a w u * M w u) =
        A w t * Y w t - A w s * Y w s -
          ∫ u in s..t, a w u * Y w u + A w u * L w u := by
    have hAc : Continuous (A w) := continuous_iff_continuousAt.2
      fun u => (hA w u).continuousAt
    have hJc : Continuous (J w) := hJ.comp (continuous_const.prodMk continuous_id)
    have hac : Continuous (a w) := ha.comp (continuous_const.prodMk continuous_id)
    have hYc : Continuous (Y w) := hY.comp (continuous_const.prodMk continuous_id)
    have hJs : J w s = 0 := intervalIntegral.integral_same
    have hJd (u : ℝ) : HasDerivAt (J w) (L w u) u :=
      ((hLc w).integral_hasStrictDerivAt s u).hasDerivAt
    have hProd : (∫ u in s..t, a w u * J w u + A w u * L w u) = A w t * J w t := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => A w u * J w u)
        (f' := fun u => a w u * J w u + A w u * L w u)
        (fun u _ => (hA w u).mul (hJd u))
        (((hac.mul hJc).add (hAc.mul (hLc w))).intervalIntegrable s t)
      rwa [hJs, mul_zero, sub_zero] at he
    have hIY : IntervalIntegrable (fun u => a w u * Y w u) volume s t :=
      (hac.mul hYc).intervalIntegrable _ _
    have hIJ : IntervalIntegrable (fun u => a w u * J w u) volume s t :=
      (hac.mul hJc).intervalIntegrable _ _
    have hIL : IntervalIntegrable (fun u => A w u * L w u) volume s t :=
      (hAc.mul (hLc w)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hIJ hIL] at hProd
    simp only [M, hJs, sub_zero, mul_sub]
    rw [intervalIntegral.integral_sub hIY hIJ, intervalIntegral.integral_add hIY hIL, ← hProd]
    ring
  simpa only [hpoint] using hCore

end Rhone.Probability
