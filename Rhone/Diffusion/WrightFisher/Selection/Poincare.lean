/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.WrightFisher.BetaPoincare

/-!
# Polynomial Poincare inequality under selected Wright tilting -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set

theorem wrightMeasureSel_polynomial_poincare
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (a + b) * Real.exp (-2 * |sigma|) *
      (∫ x, (p.eval x - ∫ y, p.eval y ∂wrightMeasureSel sigma a b) ^ 2
        ∂wrightMeasureSel sigma a b) ≤
      ∫ x, x * (1 - x) * (p.derivative.eval x) ^ 2 ∂wrightMeasureSel sigma a b := by
  have hBprob := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hSprob := isProbabilityMeasure_wrightMeasureSel sigma ha hb
  have hi (mu : Measure ℝ) (hprob : IsProbabilityMeasure mu)
      (hmem : mu (Icc (0 : ℝ) 1)ᶜ = 0) (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable f mu := by
    have := hprob
    have hr : mu.restrict (Icc (0 : ℝ) 1) = mu :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hmem)
    rw [← hr]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  have hiB := hi _ hBprob (betaMeasure_Icc_compl a b)
  have hiS := hi _ hSprob (wrightMeasureSel_Icc_compl sigma a b)
  have := hBprob
  have := hSprob
  let w : ℝ → ℝ := fun x => Real.exp (2 * sigma * x)
  have hwc : Continuous w := by dsimp [w]; fun_prop
  let Z : ℝ := ∫ x, w x ∂ProbabilityTheory.betaMeasure a b
  have hZ : 0 < Z := integral_exp_pos (hiB w hwc)
  have hTilt (f : ℝ → ℝ) :
      Z * (∫ x, f x ∂wrightMeasureSel sigma a b) =
        ∫ x, w x * f x ∂ProbabilityTheory.betaMeasure a b := by
    rw [wrightMeasureSel, integral_tilted]
    change Z * (∫ x, (w x / Z) * f x ∂ProbabilityTheory.betaMeasure a b) = _
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div]
    field_simp [hZ.ne']
  let L : ℝ := Real.exp (sigma - |sigma|)
  let U : ℝ := Real.exp (sigma + |sigma|)
  let K : ℝ := Real.exp (-2 * |sigma|)
  have hLp : 0 < L := Real.exp_pos _
  have hKp : 0 < K := Real.exp_pos _
  have hKU : K * U = L := by
    dsimp [K, U, L]
    rw [← Real.exp_add]
    congr 1
    ring
  have hbounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : L ≤ w x ∧ w x ≤ U := by
    have hh : sigma - |sigma| ≤ 2 * sigma * x ∧
        2 * sigma * x ≤ sigma + |sigma| := by
      by_cases hs : 0 ≤ sigma
      · rw [abs_of_nonneg hs]
        constructor
        · nlinarith [mul_nonneg hs hx.1]
        · nlinarith [mul_le_mul_of_nonneg_left hx.2 hs]
      · have hs' : sigma < 0 := lt_of_not_ge hs
        rw [abs_of_neg hs']
        constructor
        · nlinarith [mul_le_mul_of_nonpos_left hx.2 hs'.le]
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs'.le hx.1]
    exact ⟨Real.exp_le_exp.mpr hh.1, Real.exp_le_exp.mpr hh.2⟩
  let mB : ℝ := ∫ x, p.eval x ∂ProbabilityTheory.betaMeasure a b
  let mS : ℝ := ∫ x, p.eval x ∂wrightMeasureSel sigma a b
  let VB : ℝ := ∫ x, (p.eval x - mB) ^ 2 ∂ProbabilityTheory.betaMeasure a b
  let VS : ℝ := ∫ x, (p.eval x - mS) ^ 2 ∂wrightMeasureSel sigma a b
  let D : ℝ → ℝ := fun x => x * (1 - x) * (p.derivative.eval x) ^ 2
  have hDc : Continuous D := by dsimp [D]; fun_prop
  have hDn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ D x :=
    mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hvar (c : ℝ) : (∫ x, (p.eval x - c) ^ 2 ∂wrightMeasureSel sigma a b) =
      (∫ x, (p.eval x) ^ 2 ∂wrightMeasureSel sigma a b) - 2 * c * mS + c ^ 2 := by
    have he (x : ℝ) : (p.eval x - c) ^ 2 = (p.eval x) ^ 2 - 2 * c * p.eval x + c ^ 2 :=
      by ring
    simp_rw [he]
    rw [integral_add (f := fun x => (p.eval x) ^ 2 - 2 * c * p.eval x)
      (g := fun _ => c ^ 2)
      ((hiS _ (p.continuous.pow 2)).sub ((hiS _ p.continuous).const_mul _))
      (integrable_const _),
      integral_sub (f := fun x => (p.eval x) ^ 2) (g := fun x => 2 * c * p.eval x)
        (hiS _ (p.continuous.pow 2)) ((hiS _ p.continuous).const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mS]
  have hmin : VS ≤ ∫ x, (p.eval x - mB) ^ 2 ∂wrightMeasureSel sigma a b := by
    have hvm := hvar mS
    change VS = _ at hvm
    rw [hvar]
    nlinarith [sq_nonneg (mS - mB)]
  have hupper : Z * VS ≤ U * VB := by
    calc Z * VS ≤ Z * (∫ x, (p.eval x - mB) ^ 2 ∂wrightMeasureSel sigma a b) :=
        mul_le_mul_of_nonneg_left hmin hZ.le
      _ = ∫ x, w x * (p.eval x - mB) ^ 2 ∂ProbabilityTheory.betaMeasure a b := hTilt _
      _ ≤ ∫ x, U * (p.eval x - mB) ^ 2 ∂ProbabilityTheory.betaMeasure a b := by
        apply integral_mono_ae (hiB _ (hwc.mul ((p.continuous.sub continuous_const).pow 2)))
          (hiB _ (continuous_const.mul ((p.continuous.sub continuous_const).pow 2)))
        filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with x hx
        exact mul_le_mul_of_nonneg_right (hbounds x hx).2 (sq_nonneg _)
      _ = U * VB := integral_const_mul _ _
  have hlower : L * (∫ x, D x ∂ProbabilityTheory.betaMeasure a b) ≤
      Z * (∫ x, D x ∂wrightMeasureSel sigma a b) := by
    rw [hTilt, ← integral_const_mul]
    apply integral_mono_ae (hiB _ (continuous_const.mul hDc)) (hiB _ (hwc.mul hDc))
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with x hx
    exact mul_le_mul_of_nonneg_right (hbounds x hx).1 (hDn x hx)
  have hP := beta_polynomial_poincare ha hb p
  change (a + b) * VB ≤ ∫ x, D x ∂ProbabilityTheory.betaMeasure a b at hP
  have hweighted : Z * ((a + b) * K * VS) ≤
      Z * (∫ x, D x ∂wrightMeasureSel sigma a b) := by
    calc Z * ((a + b) * K * VS) = (a + b) * K * (Z * VS) := by ring
      _ ≤ (a + b) * K * (U * VB) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = L * ((a + b) * VB) := by rw [← hKU]; ring
      _ ≤ L * (∫ x, D x ∂ProbabilityTheory.betaMeasure a b) :=
        mul_le_mul_of_nonneg_left hP hLp.le
      _ ≤ _ := hlower
  exact (mul_le_mul_iff_right₀ hZ).mp hweighted

theorem wrightFisherSelectionMutation_polynomial_generator_gap
    (sigma : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    (a + b) / 2 * Real.exp (-2 * |sigma|) *
      (∫ x, (p.eval x - ∫ y, p.eval y ∂wrightMeasureSel sigma a b) ^ 2
        ∂wrightMeasureSel sigma a b) ≤
      -(∫ x, p.eval x * wfSelectionMutationGenerator sigma a b
        (fun z => p.eval z) x ∂wrightMeasureSel sigma a b) := by
  have hP := wrightMeasureSel_polynomial_poincare sigma ha hb p
  have hD := integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet sigma ha hb p p
  simp only [pow_two, mul_assoc] at hP hD ⊢
  nlinarith

end Rhone.Diffusion
