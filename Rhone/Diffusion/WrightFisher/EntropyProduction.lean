/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.Dirichlet
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # The selected Wright–Fisher entropy-production form at positive polynomial densities -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Polynomial
open scoped Polynomial

private noncomputable def polynomialPrimitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun n a => monomial (n + 1) (a / (n + 1 : ℕ))

private theorem polynomialPrimitive_derivative (p : ℝ[X]) :
    (polynomialPrimitive p).derivative = p := by
  calc
    (polynomialPrimitive p).derivative = p.sum (fun n a => monomial n a) := by
      unfold polynomialPrimitive Polynomial.sum
      rw [Polynomial.derivative_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Polynomial.derivative_monomial_succ, Nat.cast_add, Nat.cast_one,
        div_mul_cancel₀ _ (by positivity)]
    _ = p := Polynomial.sum_monomial_eq p

private theorem exists_polynomial_primitive_approx_unit
    {f g : ℝ → ℝ} (hder : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (g x) x)
    (q : ℝ[X]) {ε : ℝ} (hε : 0 ≤ ε)
    (hdy : ∀ x ∈ Icc (0 : ℝ) 1, ‖q.eval x - g x‖ ≤ ε) :
    ∃ p : ℝ[X], p.derivative = q ∧ ∀ x ∈ Icc (0 : ℝ) 1, ‖p.eval x - f x‖ ≤ ε := by
  let S := Icc (0 : ℝ) 1
  let P := polynomialPrimitive q
  let p := P + Polynomial.C (f 0 - P.eval 0)
  have hpder : p.derivative = q := by
    simp [p, P, polynomialPrimitive_derivative]
  have hp0 : p.eval 0 - f 0 = 0 := by simp [p]
  refine ⟨p, hpder, fun x hx => ?_⟩
  have hdiff (y : ℝ) (hy : y ∈ S) :
      HasDerivWithinAt (fun y => p.eval y - f y) (q.eval y - g y) S y := by
    rw [← hpder]
    exact ((p.hasDerivAt y).fun_sub (hder y hy)).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hdy
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) hx
  change ‖(p.eval x - f x) - (p.eval 0 - f 0)‖ ≤ ε * ‖x - 0‖ at hmv
  rw [hp0, sub_zero] at hmv
  have hxnorm : ‖x - 0‖ ≤ (1 : ℝ) := by
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  exact hmv.trans (mul_le_of_le_one_right hε hxnorm)

theorem exists_polynomial_C1_approx_unit
    {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hder : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (g x) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1,
      ‖p.eval x - f x‖ ≤ ε ∧ ‖p.derivative.eval x - g x‖ ≤ ε := by
  let S := Icc (0 : ℝ) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let G : C(S, ℝ) := ⟨fun x => g x, continuousOn_iff_continuous_domRestrict.mp hg⟩
  have hclosure : G ∈ closure (_root_.polynomialFunctions S : Set C(S, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, _root_.polynomialFunctions.topologicalClosure]
    simp
  obtain ⟨qG, hqG, hdist⟩ := Metric.mem_closure_iff.mp hclosure ε hε
  rw [polynomialFunctions_coe] at hqG
  obtain ⟨q, rfl⟩ := hqG
  have hdy (x : ℝ) (hx : x ∈ S) : ‖q.eval x - g x‖ ≤ ε := by
    have hnorm : ‖Polynomial.toContinuousMapOnAlgHom S q - G‖ < ε := by
      simpa only [dist_comm, dist_eq_norm] using hdist
    exact (ContinuousMap.norm_coe_le_norm
      (Polynomial.toContinuousMapOnAlgHom S q - G) ⟨x, hx⟩).trans hnorm.le
  obtain ⟨p, hp, hpx⟩ := exists_polynomial_primitive_approx_unit hder q hε.le hdy
  exact ⟨p, fun x hx => ⟨hpx x hx, hp ▸ hdy x hx⟩⟩

private theorem exists_polynomial_C2_approx_unit
    {f g h : ℝ → ℝ} (hh : ContinuousOn h (Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (h x) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1,
      ‖p.eval x - f x‖ ≤ ε ∧ ‖p.derivative.eval x - g x‖ ≤ ε ∧
        ‖p.derivative.derivative.eval x - h x‖ ≤ ε := by
  obtain ⟨q, hq⟩ := exists_polynomial_C1_approx_unit hh hg hε
  obtain ⟨p, hp, hpx⟩ := exists_polynomial_primitive_approx_unit hf q hε.le
    (fun x hx => (hq x hx).1)
  exact ⟨p, fun x hx => ⟨hpx x hx, hp ▸ hq x hx⟩⟩

private theorem norm_integral_sub_mul_le_on_unit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    {f g w : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    {δ M : ℝ} (hδ : 0 ≤ δ)
    (hfg : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x - g x‖ ≤ δ)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖w x‖ ≤ M) :
    ‖(∫ x, f x * w x ∂μ) - ∫ x, g x * w x ∂μ‖ ≤ δ * M := by
  have hres : μ.restrict (Icc (0 : ℝ) 1) = μ := Measure.restrict_eq_self_of_ae_mem hs
  rw [← integral_sub (hres ▸ (hf.mul hw).integrableOn_compact isCompact_Icc)
    (hres ▸ (hg.mul hw).integrableOn_compact isCompact_Icc)]
  have hb : ∀ᵐ x ∂μ, ‖f x * w x - g x * w x‖ ≤ δ * M := by
    filter_upwards [hs] with x hx
    rw [← sub_mul, norm_mul]
    exact mul_le_mul (hfg x hx) (hM x hx) (norm_nonneg _) hδ
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hb

theorem integral_mul_selected_generator_polynomial_dirichlet
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p : ℝ[X]) {f f' : ℝ → ℝ} (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x) :
    (∫ x, f x * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2) =
      -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * f' x * p.derivative.eval x
        ∂wrightMeasureSel sigma theta1 theta2 := by
  let μ := wrightMeasureSel sigma theta1 theta2
  let : IsProbabilityMeasure μ := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hs : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  let W : ℝ → ℝ := fun x => x * (1 - x) * p.derivative.eval x
  let G : ℝ → ℝ := wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z)
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hW : Continuous W := by unfold W; fun_prop
  have hG : Continuous G := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW.continuousOn (s := Icc (0 : ℝ) 1))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hMN : 0 < M + N + 1 := by linarith
  have hidentity :
      (∫ x, f x * G x ∂μ) = -(1 / 2 : ℝ) * ∫ x, f' x * W x ∂μ := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (M + N + 1)
    have hδ : 0 < δ := div_pos hε hMN
    obtain ⟨q, hq⟩ := exists_polynomial_C1_approx_unit hf' hf hδ
    have hleft := norm_integral_sub_mul_le_on_unit μ hs hfc q.continuous.continuousOn
      hG.continuousOn hδ.le (fun x hx => by rw [norm_sub_rev]; exact (hq x hx).1) hM
    have hright := norm_integral_sub_mul_le_on_unit μ hs hf' q.derivative.continuous.continuousOn
      hW.continuousOn hδ.le (fun x hx => by rw [norm_sub_rev]; exact (hq x hx).2) hN
    have hqidentity : (∫ x, q.eval x * G x ∂μ) =
        -(1 / 2 : ℝ) * ∫ x, q.derivative.eval x * W x ∂μ := by
      rw [integral_wfSelectionMutationGenerator_wrightMeasureSel_dirichlet sigma h1 h2 q p]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [W]
      ring
    have hsplit : (∫ x, f x * G x ∂μ) - (-(1 / 2 : ℝ) * ∫ x, f' x * W x ∂μ) =
        ((∫ x, f x * G x ∂μ) - ∫ x, q.eval x * G x ∂μ) +
          (1 / 2 : ℝ) * ((∫ x, f' x * W x ∂μ) - ∫ x, q.derivative.eval x * W x ∂μ) := by
      rw [hqidentity]
      ring
    rw [hsplit]
    have hsum : δ * M + (1 / 2 : ℝ) * (δ * N) ≤ ε := by
      have hprod : δ * (M + N + 1) = ε := div_mul_cancel₀ _ hMN.ne'
      nlinarith [mul_nonneg hδ.le hN0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (add_le_add hleft (mul_le_mul_of_nonneg_left hright (by norm_num))).trans
      (by simpa only [zero_add] using hsum)
  change (∫ x, f x * G x ∂μ) =
    -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * f' x * p.derivative.eval x ∂μ
  rw [hidentity]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp only [W]
  ring

theorem integral_log_mul_selected_generator
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p : ℝ[X]) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p.eval x) :
    (∫ x, Real.log (p.eval x) * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2) =
      -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * p.derivative.eval x ^ 2 / p.eval x
        ∂wrightMeasureSel sigma theta1 theta2 := by
  have hder (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => Real.log (p.eval z)) (p.derivative.eval x / p.eval x) x :=
    (p.hasDerivAt x).log (hpos x hx).ne'
  have hD : ContinuousOn (fun x => p.derivative.eval x / p.eval x) (Icc (0 : ℝ) 1) :=
    p.derivative.continuous.continuousOn.div p.continuous.continuousOn (fun x hx => (hpos x hx).ne')
  rw [integral_mul_selected_generator_polynomial_dirichlet sigma h1 h2 p hD hder]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem integral_log_mul_selected_generator_nonpos
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    (p : ℝ[X]) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < p.eval x) :
    (∫ x, Real.log (p.eval x) * wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x ∂wrightMeasureSel sigma theta1 theta2) ≤ 0 := by
  rw [integral_log_mul_selected_generator sigma h1 h2 p hpos]
  apply mul_nonpos_of_nonpos_of_nonneg (by norm_num)
  apply integral_nonneg_of_ae
  have hs : ∀ᵐ x ∂wrightMeasureSel sigma theta1 theta2, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  filter_upwards [hs] with x hx
  exact div_nonneg (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    (sq_nonneg _)) (hpos x hx).le

theorem integral_mul_selected_generator_contDiff_dirichlet
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {f f' g : ℝ → ℝ} (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x) (hg : ContDiff ℝ 2 g) :
    (∫ x, f x * wfSelectionMutationGenerator sigma theta1 theta2 g x
      ∂wrightMeasureSel sigma theta1 theta2) =
      -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * f' x * deriv g x
        ∂wrightMeasureSel sigma theta1 theta2 := by
  let μ := wrightMeasureSel sigma theta1 theta2
  let : IsProbabilityMeasure μ := isProbabilityMeasure_wrightMeasureSel sigma h1 h2
  have hs : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.2 (wrightMeasureSel_Icc_compl sigma theta1 theta2)
  let a (x : ℝ) := x * (1 - x) / 2
  let b (x : ℝ) := sigma * x * (1 - x) + (theta1 * (1 - x) - theta2 * x) / 2
  let W (x : ℝ) := x * (1 - x) * f' x
  let G (g : ℝ → ℝ) := wfSelectionMutationGenerator sigma theta1 theta2 g
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hW : ContinuousOn W (Icc (0 : ℝ) 1) := by
    exact (show Continuous (fun x : ℝ => x * (1 - x)) by fun_prop).continuousOn.mul hf'
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgd' : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hgd'' : Continuous (deriv (deriv g)) := hgd'.continuous_deriv_one
  have hG : Continuous (G g) := (ha.mul hgd'').add (hb.mul hgd'.continuous)
  have hGp (p : ℝ[X]) : Continuous (G (fun x => p.eval x)) := by
    change Continuous (fun x => wfSelectionMutationGenerator sigma theta1 theta2
      (fun z => p.eval z) x)
    simp only [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    fun_prop
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ha.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  have hAB : 0 ≤ A + B := add_nonneg ((norm_nonneg _).trans (hA 0 (by simp)))
    ((norm_nonneg _).trans (hB 0 (by simp)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp))
  let K := (A + B) * M + N + 1
  have hK : 0 < K := by
    dsimp only [K]
    linarith [mul_nonneg hAB hM0]
  have hidentity : (∫ x, G g x * f x ∂μ) =
      -(1 / 2 : ℝ) * ∫ x, deriv g x * W x ∂μ := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / K
    have hδ : 0 < δ := div_pos hε hK
    obtain ⟨p, hp⟩ := exists_polynomial_C2_approx_unit hgd''.continuousOn
      (fun x _ => (hgd x).hasDerivAt)
      (fun x _ => (hg.differentiable_deriv_two x).hasDerivAt) hδ
    have hdiff (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        ‖G g x - G (fun z => p.eval z) x‖ ≤ δ * (A + B) := by
      change ‖a x * deriv (deriv g) x + b x * deriv g x -
        wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) x‖ ≤ _
      rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
      change ‖a x * deriv (deriv g) x + b x * deriv g x -
        (a x * p.derivative.derivative.eval x + b x * p.derivative.eval x)‖ ≤ _
      rw [show a x * deriv (deriv g) x + b x * deriv g x -
          (a x * p.derivative.derivative.eval x + b x * p.derivative.eval x) =
          a x * (deriv (deriv g) x - p.derivative.derivative.eval x) +
          b x * (deriv g x - p.derivative.eval x) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_add]
      apply add_le_add
      · rw [mul_comm δ A, norm_sub_rev]
        exact mul_le_mul (hA x hx) (hp x hx).2.2 (norm_nonneg _) ((norm_nonneg _).trans (hA x hx))
      · rw [mul_comm δ B, norm_sub_rev]
        exact mul_le_mul (hB x hx) (hp x hx).2.1 (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))
    have hleft := norm_integral_sub_mul_le_on_unit μ hs hG.continuousOn
      (hGp p).continuousOn hfc (mul_nonneg hδ.le hAB) hdiff hM
    have hright := norm_integral_sub_mul_le_on_unit μ hs hgd'.continuous.continuousOn
      p.derivative.continuous.continuousOn hW hδ.le
      (fun x hx => by rw [norm_sub_rev]; exact (hp x hx).2.1) hN
    have hpidentity : (∫ x, G (fun z => p.eval z) x * f x ∂μ) =
        -(1 / 2 : ℝ) * ∫ x, p.derivative.eval x * W x ∂μ := by
      calc
        (∫ x, G (fun z => p.eval z) x * f x ∂μ) =
            ∫ x, f x * G (fun z => p.eval z) x ∂μ := by simp only [mul_comm]
        _ = _ := by
          rw [integral_mul_selected_generator_polynomial_dirichlet sigma h1 h2 p hf' hf]
          congr 1
          apply integral_congr_ae
          filter_upwards [] with x
          dsimp only [W]
          ring
    have hsplit : (∫ x, G g x * f x ∂μ) - (-(1 / 2 : ℝ) * ∫ x, deriv g x * W x ∂μ) =
        ((∫ x, G g x * f x ∂μ) - ∫ x, G (fun z => p.eval z) x * f x ∂μ) +
          (1 / 2 : ℝ) * ((∫ x, deriv g x * W x ∂μ) -
            ∫ x, p.derivative.eval x * W x ∂μ) := by
      rw [hpidentity]
      ring
    rw [hsplit]
    have hsum : δ * (A + B) * M + (1 / 2 : ℝ) * (δ * N) ≤ ε := by
      have hprod : δ * K = ε := div_mul_cancel₀ _ hK.ne'
      calc
        δ * (A + B) * M + (1 / 2 : ℝ) * (δ * N) ≤ δ * K := by
          dsimp only [K]
          nlinarith [mul_nonneg hδ.le hN0]
        _ = ε := hprod
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (add_le_add hleft (mul_le_mul_of_nonneg_left hright (by norm_num))).trans
      (by simpa only [zero_add] using hsum)
  calc
    (∫ x, f x * G g x ∂μ) = ∫ x, G g x * f x ∂μ := by simp only [mul_comm]
    _ = _ := hidentity
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [W]
      ring

theorem integral_log_mul_selected_generator_contDiff
    (sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) :
    (∫ x, Real.log (g x) * wfSelectionMutationGenerator sigma theta1 theta2 g x
      ∂wrightMeasureSel sigma theta1 theta2) =
      -(1 / 2 : ℝ) * ∫ x, x * (1 - x) * deriv g x ^ 2 / g x
        ∂wrightMeasureSel sigma theta1 theta2 := by
  have hder (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => Real.log (g z)) (deriv g x / g x) x :=
    ((hg.differentiable (by norm_num) x).hasDerivAt).log (hpos x hx).ne'
  have hD : ContinuousOn (fun x => deriv g x / g x) (Icc (0 : ℝ) 1) :=
    (hg.continuous_deriv (by norm_num)).continuousOn.div hg.continuous.continuousOn
      (fun x hx => (hpos x hx).ne')
  rw [integral_mul_selected_generator_contDiff_dirichlet sigma h1 h2 hD hder hg]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem exists_polynomial_approx_contDiff_two_on_unit
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1,
      ‖p.eval x - f x‖ ≤ ε ∧ ‖p.derivative.eval x - deriv f x‖ ≤ ε ∧
        ‖p.derivative.derivative.eval x - deriv (deriv f) x‖ ≤ ε := by
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  exact exists_polynomial_C2_approx_unit (continuous_deriv_deriv_of_contDiff_two hf).continuousOn
    (fun x _ => ((hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) x).hasDerivAt)
    (fun x _ => ((hf1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) x).hasDerivAt) hε

end Rhone.Diffusion
