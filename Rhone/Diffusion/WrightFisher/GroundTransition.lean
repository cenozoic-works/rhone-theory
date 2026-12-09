/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.GroundStateDynkin

/-! # Ground-state transform between Wright–Fisher selection parameters -/

@[expose] public section

namespace Rhone.Diffusion

open Set MeasureTheory
open scoped NNReal

noncomputable def wfGroundTransitionPotential (rho delta a b x : ℝ) : ℝ :=
  wfSelectionGroundPotential delta a b x + rho * delta * (x * (1 - x))

theorem wfGroundTransitionPotential_abs_le
    (rho delta : ℝ) {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ Icc (0 : ℝ) 1) :
    |wfGroundTransitionPotential rho delta a b x| ≤
      delta ^ 2 / 8 + |delta| * max a b / 2 + |rho * delta| / 4 := by
  have hq : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hq' : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  unfold wfGroundTransitionPotential
  refine (abs_add_le _ _).trans (add_le_add (wfSelectionGroundPotential_abs_le delta ha hb hx) ?_)
  rw [abs_mul, abs_of_nonneg hq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hq') (abs_nonneg _)

theorem wfSelectionMutationGenerator_groundTransition_mul
    (rho delta a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    wfSelectionMutationGenerator rho a b (fun y => Real.exp (delta * y) * f y) x =
      Real.exp (delta * x) * (wfSelectionMutationGenerator (rho + delta) a b f x +
        wfGroundTransitionPotential rho delta a b x * f x) := by
  let g (y : ℝ) := Real.exp (delta * y) * f y
  have hdiff (s : ℝ) (k : ℝ → ℝ) : wfSelectionMutationGenerator s a b k x =
      wfSelectionMutationGenerator 0 a b k x + s * (x * (1 - x)) * deriv k x := by
    unfold wfSelectionMutationGenerator wfGenerator
    ring
  change wfSelectionMutationGenerator rho a b g x = _
  rw [hdiff rho g, wfSelectionMutationGenerator_groundState_mul delta a b hf,
    hdiff delta f, hdiff (rho + delta) f]
  have hgd : deriv g x = delta * Real.exp (delta * x) * f x +
      Real.exp (delta * x) * deriv f x := by
    have h1 : HasDerivAt (fun y => Real.exp (delta * y)) (delta * Real.exp (delta * x)) x := by
      simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id x).const_mul delta).exp
    exact (h1.mul ((hf.differentiable (by norm_num)) x).hasDerivAt).deriv
  rw [hgd]
  unfold wfGroundTransitionPotential
  ring

noncomputable def wfGroundTransitionWeight
    (rho delta a b : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (delta * (w t - w 0) -
    ∫ u in (0 : ℝ)..(t : ℝ), wfGroundTransitionPotential rho delta a b (w u.toNNReal))

theorem wfGroundTransitionWeight_zero_source (delta a b : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    wfGroundTransitionWeight 0 delta a b t w = wfSelectionGroundWeight delta a b t w := by
  simp [wfGroundTransitionWeight, wfGroundTransitionPotential, wfSelectionGroundWeight]

theorem wfGroundTransitionWeight_reverse (sigma a b : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    wfGroundTransitionWeight sigma (-sigma) a b t w =
      (wfSelectionGroundWeight sigma a b t w)⁻¹ := by
  have hv (x : ℝ) : wfGroundTransitionPotential sigma (-sigma) a b x =
      -wfSelectionGroundPotential sigma a b x := by
    unfold wfGroundTransitionPotential wfSelectionGroundPotential
    ring
  simp only [wfGroundTransitionWeight, wfSelectionGroundWeight, hv, intervalIntegral.integral_neg,
    ← Real.exp_neg]
  congr 1
  ring

theorem continuous_wfGroundTransitionWeight
    (rho sigma theta1 theta2 : ℝ) (t : ℝ≥0) :
    Continuous (wfGroundTransitionWeight rho sigma theta1 theta2 t) := by
  have hV : Continuous (wfGroundTransitionPotential rho sigma theta1 theta2) := by
    unfold wfGroundTransitionPotential wfSelectionGroundPotential
    fun_prop
  have hI : Continuous (fun w : C(ℝ≥0, ℝ) =>
      ∫ u in (0 : ℝ)..(t : ℝ), wfGroundTransitionPotential rho sigma theta1 theta2
        (w u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : C(ℝ≥0, ℝ)) (u : ℝ) => wfGroundTransitionPotential rho sigma theta1 theta2
        (w u.toNNReal))
      (hV.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  unfold wfGroundTransitionWeight
  exact Real.continuous_exp.comp ((continuous_const.mul
    ((continuous_eval_const t).sub (continuous_eval_const 0))).sub hI)

theorem wfGroundTransitionWeight_bounds
    (rho sigma : ℝ) {theta1 theta2 : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2) (t : ℝ≥0)
    {w : C(ℝ≥0, ℝ)} (hw : ∀ s, w s ∈ Set.Icc (0 : ℝ) 1) :
    let radius := |sigma| +
      (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 + |rho * sigma| / 4) * (t : ℝ)
    Real.exp (-radius) ≤ wfGroundTransitionWeight rho sigma theta1 theta2 t w ∧
      wfGroundTransitionWeight rho sigma theta1 theta2 t w ≤ Real.exp radius := by
  intro radius
  have hstate : |w t - w 0| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hw t).1, (hw 0).2], by linarith [(hw t).2, (hw 0).1]⟩
  have hdelta : |sigma * (w t - w 0)| ≤ |sigma| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hstate
  have hInt :
      |∫ u in (0 : ℝ)..(t : ℝ), wfGroundTransitionPotential rho sigma theta1 theta2
        (w u.toNNReal)| ≤
      (sigma ^ 2 / 8 + |sigma| * max theta1 theta2 / 2 + |rho * sigma| / 4) * (t : ℝ) := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t : ℝ))
        (f := fun u => wfGroundTransitionPotential rho sigma theta1 theta2 (w u.toNNReal))
        (fun u _ => by
          rw [Real.norm_eq_abs]
          exact wfGroundTransitionPotential_abs_le rho sigma h1 h2 (hw u.toNNReal)))
  unfold wfGroundTransitionWeight
  rw [Real.exp_le_exp, Real.exp_le_exp]
  exact abs_le.mp ((abs_sub _ _).trans (add_le_add hdelta hInt))

end Rhone.Diffusion
