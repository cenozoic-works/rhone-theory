/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.WrightFisher.StationaryPathLaw
public import Rhone.Diffusion.WrightFisher.CoherentWindowLaw
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial eigenfunction regression for the full diffusion past -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationWindowLaw.polynomial_eigenfunction_regression
    {sigma theta1 theta2 lam : ℝ} {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    {T : ℝ≥0} (hP : IsWrightFisherSelectionMutationWindowLaw sigma theta1 theta2 T mu0 P)
    (p : ℝ[X])
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      wfSelectionMutationGenerator sigma theta1 theta2 (fun y => p.eval y) x =
        -lam * p.eval x)
    (s t : ℝ≥0) (hst : s ≤ t) (htT : t ≤ T)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, p.eval (w t) * h (fun j => w (r j)) ∂P) =
      Real.exp (-lam * ((t : ℝ) - s)) *
        (∫ w, p.eval (w s) * h (fun j => w (r j)) ∂P) := by
  classical
  let E := C(ℝ≥0, ℝ)
  let H : E → ℝ := fun w => h (fun j => w (r j))
  let Y : ℝ → E → ℝ := fun u w => p.eval (w u.toNNReal) * H w
  let m : ℝ → ℝ := fun u => ∫ w, Y u w ∂P
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hHb (w : E) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
  have hYjoint : Continuous (Function.uncurry Y) := by
    dsimp only [Function.uncurry, Y]
    exact (p.continuous.comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).mul
      (hHc.comp continuous_snd)
  have hYc (u : ℝ) : Continuous (Y u) := by
    change Continuous (fun w : E => p.eval (w u.toNNReal) * H w)
    exact (p.continuous.comp (continuous_eval_const u.toNNReal)).mul hHc
  have hYtime (w : E) : Continuous (fun u => Y u w) := by
    change Continuous (fun u : ℝ => p.eval (w u.toNNReal) * H w)
    exact (p.continuous.comp (w.continuous.comp continuous_real_toNNReal)).mul continuous_const
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  have hYbound (u : ℝ) : ∀ᵐ w ∂P, ‖Y u w‖ ≤ |B| * ‖h‖ := by
    filter_upwards [hP.2.2.1] with w hw
    dsimp only [Y]
    rw [norm_mul]
    exact mul_le_mul ((hB _ (hw _)).trans (le_abs_self B)) (hHb w)
      (norm_nonneg _) (abs_nonneg B)
  have hYint (u : ℝ) : Integrable (Y u) P :=
    Integrable.of_bound (hYc u).aestronglyMeasurable (|B| * ‖h‖) (hYbound u)
  have hmc : Continuous m := continuous_of_dominated
    (fun u => (hYc u).aestronglyMeasurable) hYbound
    (integrable_const (|B| * ‖h‖)) (Eventually.of_forall hYtime)
  have hmEq (u : ℝ) (hu : (s : ℝ) ≤ u) (huT : u ≤ (T : ℝ)) :
      m u = m s + ∫ v in (s : ℝ)..u, -lam * m v := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu
    let F : ℝ → E → ℝ := fun v w => -lam * Y v w
    have hFc : Continuous (Function.uncurry F) := continuous_const.mul hYjoint
    have hFbound (v : ℝ) : ∀ᵐ w ∂P, ‖F v w‖ ≤ |lam| * (|B| * ‖h‖) := by
      filter_upwards [hYbound v] with w hw
      simpa only [F, norm_mul, Real.norm_eq_abs, abs_neg] using
        mul_le_mul_of_nonneg_left hw (abs_nonneg lam)
    have hprod : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc (s : ℝ) u)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) u)) := by
        rw [uIoc_of_le hu]
        infer_instance
      apply Integrable.of_bound hFc.aestronglyMeasurable (|lam| * (|B| * ‖h‖))
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hFc.norm continuous_const).measurableSet).2
        (Eventually.of_forall hFbound)
    have hswap : (∫ v in (s : ℝ)..u, -lam * m v) =
        ∫ w, (∫ v in (s : ℝ)..u, F v w) ∂P := by
      have he (v : ℝ) : -lam * m v = ∫ w, F v w ∂P :=
        (integral_const_mul (-lam) (Y v)).symm
      simp_rw [he]
      exact intervalIntegral_integral_swap hprod
    have hFint : Integrable (fun w => ∫ v in (s : ℝ)..u, F v w) P := by
      simp_rw [intervalIntegral.integral_of_le hu]
      simpa only [uIoc_of_le hu, Function.uncurry] using hprod.integral_prod_right
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
      exact hu
    have hmp := hP.2.2.2 (fun z => p.eval z) ⟨p, rfl⟩ s u.toNNReal hsu
      (Real.toNNReal_le_iff_le_coe.mpr huT) k r hr h
    have hmp' : (∫ w, Y u w - Y s w - (∫ v in (s : ℝ)..u, F v w) ∂P) = 0 := by
      apply (integral_congr_ae ?_).trans hmp
      filter_upwards [hP.2.2.1] with w hw
      simp only [Real.coe_toNNReal _ hu0, Y, H, Real.toNNReal_coe]
      simp only [sub_mul]
      rw [← intervalIntegral.integral_mul_const]
      congr 1
      apply intervalIntegral.integral_congr
      intro v hv
      simp only [F, Y, hp _ (hw _)]
      ring
    have hs1 := integral_sub ((hYint u).sub (hYint s)) hFint
    have hs2 := integral_sub (hYint u) (hYint s)
    change (∫ w, Y u w - Y s w - (∫ v in (s : ℝ)..u, F v w) ∂P) =
      (∫ w, Y u w - Y s w ∂P) -
        ∫ w, (∫ v in (s : ℝ)..u, F v w) ∂P at hs1
    change (∫ w, Y u w - Y s w ∂P) = m u - m s at hs2
    rw [hs1, hs2] at hmp'
    change m u - m s - ∫ w, (∫ v in (s : ℝ)..u, F v w) ∂P = 0 at hmp'
    rw [← hswap] at hmp'
    linarith
  have hderiv (u : ℝ) (hu : (s : ℝ) ≤ u) (huT : u < (T : ℝ)) :
      HasDerivWithinAt m (-lam * m u) (Ici u) u := by
    have hc : Continuous (fun z => -lam * m z) := continuous_const.mul hmc
    have hd := (hc.integral_hasStrictDerivAt (s : ℝ) u).hasDerivAt.const_add (m s)
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huT)]
        with z hz hzT
      exact hmEq z (hu.trans hz) hzT.le
    · exact hmEq u hu huT.le
  let v : ℝ → ℝ := fun u => Real.exp (-lam * (u - s)) * m s
  have hvc : Continuous v := by dsimp only [v]; fun_prop
  have hvderiv (u : ℝ) : HasDerivAt v (-lam * v u) u := by
    have hd := (((hasDerivAt_id u).sub_const (s : ℝ)).const_mul (-lam)).exp
    have hd := hd.mul_const (m s)
    convert hd using 1 <;> dsimp only [v, id_eq]
    ring_nf
  have hvstart : v s = m s := by simp [v]
  have hdif (u : ℝ) (hu : u ∈ Ico (s : ℝ) t) :
      HasDerivWithinAt (fun z => m z - v z) (-lam * (m u - v u)) (Ici u) u := by
    convert (hderiv u hu.1 (hu.2.trans_le htT)).sub (hvderiv u).hasDerivWithinAt using 1
    ring_nf
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun z => m z - v z) (K := |lam|)
    (hmc.sub hvc).continuousOn hdif (by rw [hvstart, sub_self])
    (fun u _ => by rw [norm_mul, Real.norm_eq_abs, abs_neg])
    (t : ℝ) ⟨by exact_mod_cast hst, le_rfl⟩
  have hmt : m t = v t := sub_eq_zero.mp hzero
  simpa only [m, Y, H, v, Real.toNNReal_coe] using hmt

theorem IsWrightFisherSelectionMutationInitialLaw.polynomial_eigenfunction_regression
    {sigma theta1 theta2 lam : ℝ} {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw sigma theta1 theta2 mu0 P)
    (p : ℝ[X])
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      wfSelectionMutationGenerator sigma theta1 theta2 (fun y => p.eval y) x =
        -lam * p.eval x)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, p.eval (w t) * h (fun j => w (r j)) ∂P) =
      Real.exp (-lam * ((t : ℝ) - s)) *
        (∫ w, p.eval (w s) * h (fun j => w (r j)) ∂P) :=
  (hP.windowLaw t).polynomial_eigenfunction_regression p hp s t hst le_rfl k r hr h

end Rhone.Diffusion
