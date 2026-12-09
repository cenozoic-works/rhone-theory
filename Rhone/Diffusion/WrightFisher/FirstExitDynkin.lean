/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.ContinuousCylinderFirstExit
public import Rhone.Diffusion.WrightFisher.PolynomialCoreClosure

/-!
# Actual scalar bounded first-exit Dynkin identity -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem IsWrightFisherSelectionMutationDiffusionLaw.integral_bounded_firstExit_dynkin
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hx : x ∈ Set.Ioo l u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) :
    let tauT : C(ℝ≥0, ℝ) → ℝ≥0 := fun w =>
      (min (wfFirstBoundaryTime
        (⟨fun t : ℝ≥0 => (w t - l) / (u - l), by fun_prop⟩ : C(ℝ≥0, ℝ)))
        (T : ℝ≥0∞)).toNNReal
    Integrable (fun w => f (w (tauT w))) P ∧
      Integrable (fun w => ∫ t in (0 : ℝ)..(tauT w : ℝ),
        wfSelectionMutationGenerator sigma theta1 theta2 f (w t.toNNReal)) P ∧
      (∫ w, f (w (tauT w)) ∂P) = f x +
        ∫ w, (∫ t in (0 : ℝ)..(tauT w : ℝ),
          wfSelectionMutationGenerator sigma theta1 theta2 f (w t.toNNReal)) ∂P := by
  intro tauT
  let E := C(ℝ≥0, ℝ)
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let G : ℝ → ℝ := wfSelectionMutationGenerator sigma theta1 theta2 f
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1+1) f from hf) |>.2.2
  have hf1c := hf1.continuous
  have hf2c := continuous_deriv_deriv_of_contDiff_two hf
  have hGc : Continuous G := by
    change Continuous (fun z => z*(1-z)/2 * deriv (deriv f) z +
      (sigma*z*(1-z)+(theta1*(1-z)-theta2*z)/2)*deriv f z)
    fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hGc.continuousOn (s := Icc (0:ℝ) 1))
  let J : E → ℝ≥0 → ℝ := fun w t => ∫ v in (0:ℝ)..(t:ℝ), G (w v.toNNReal)
  have hJc : Continuous (Function.uncurry J) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : E × ℝ≥0 => fun v : ℝ => G (p.1 v.toNNReal))
    · exact hGc.comp (continuous_eval.comp
        (continuous_fst.fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    · fun_prop
  have hJb (w : E) (hw : ∀ v, w v ∈ Icc (0:ℝ) 1)
      (t : ℝ≥0) (ht : t ≤ T) : |J w t| ≤ |D| *(T:ℝ) := by
    calc
      _ ≤ |D| *|(t:ℝ)-0| := by
        simpa only [J, Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun v : ℝ => G (w v.toNNReal)) (a := (0:ℝ)) (b := (t:ℝ))
            (C := |D|) (fun v _ => (hD _ (hw _)).trans (le_abs_self D)))
      _ ≤ |D| *(T:ℝ) := by
        rw [sub_zero, abs_of_nonneg t.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg D)
  let S : E → ℝ≥0 → ℝ := fun w t => f (w t)-f x-J w t
  have hSc : Continuous (Function.uncurry S) :=
    ((hf.continuous.comp continuous_eval).sub continuous_const).sub hJc
  have hxunit : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1.le, hx.2.le.trans hu⟩
  have hSb : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ T → |S w t| ≤ 2*|B|+|D| *(T:ℝ) := by
    filter_upwards [hP.mem] with w hw t ht
    have h1 : |f (w t)| ≤ |B| := by
      simpa only [Real.norm_eq_abs] using (hB _ (hw t)).trans (le_abs_self B)
    have h0 : |f x| ≤ |B| := by
      simpa only [Real.norm_eq_abs] using (hB x hxunit).trans (le_abs_self B)
    calc
      _ ≤ |B|+|B|+|D| *(T:ℝ) :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h0)) (hJb w hw t ht))
      _ = _ := by ring
  have hS0 : ∀ᵐ w ∂P, S w 0 = 0 := by
    filter_upwards [hP.start] with w hw
    change w 0 = x at hw
    simp [S, J, hw]
  have hInside : ∀ᵐ w ∂P, w 0 ∈ Icc l u := by
    filter_upwards [hP.start] with w hw
    rw [hw]
    exact ⟨hx.1.le, hx.2.le⟩
  have hSm : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∀ k : ℕ, ∀ r : Fin k → ℝ≥0, (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (S w t-S w s)*h (fun j => w (r j)) ∂P) = 0 := by
    intro s t hst _ k r hr h
    have hh := hP.martingale_contDiff hf s t hst k r hr h
    apply Eq.trans _ hh
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    have htc : Continuous (fun v : ℝ => G (w v.toNNReal)) :=
      hGc.comp (w.continuous.comp continuous_real_toNNReal)
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (htc.intervalIntegrable (0:ℝ) (s:ℝ)) (htc.intervalIntegrable (s:ℝ) (t:ℝ))
    have hsplit : J w t-J w s = ∫ v in (s:ℝ)..(t:ℝ), G (w v.toNNReal) := by
      dsimp only [J]
      linarith
    dsimp only [S]
    change (f (w t)-f x-J w t-(f (w s)-f x-J w s))*h (fun j => w (r j)) = _
    have heq : f (w t)-f x-J w t-(f (w s)-f x-J w s) =
        f (w t)-f (w s)-(J w t-J w s) := by ring
    rw [heq, hsplit]
  have hstop := cylinder_martingale_integral_bounded_firstExit hP.isProbabilityMeasure S hSc
    l u (hx.1.trans hx.2) T 0 (2*|B|+|D| *(T:ℝ)) hInside hSb hS0 hSm
  change Integrable (fun w : E => S w (tauT w)) P ∧
    (∫ w : E, S w (tauT w) ∂P) = 0 at hstop
  let affine : C(ℝ, ℝ) := ⟨fun z => (z-l)/(u-l), by fun_prop⟩
  let theta : E → ℝ≥0∞ := fun w => wfFirstBoundaryTime (affine.comp w)
  have htheta : Measurable theta := measurable_wfFirstBoundaryTime.comp
    (ContinuousMap.continuous_postcomp affine).measurable
  have hcap (w : E) : tauT w = (min (theta w) (T:ℝ≥0∞)).toNNReal := rfl
  have htm : Measurable tauT := (htheta.min measurable_const).ennreal_toNNReal
  have htLe (w : E) : tauT w ≤ T := by
    apply ENNReal.coe_le_coe.mp
    have hnf : min (theta w) (T:ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
    rw [hcap, ENNReal.coe_toNNReal hnf]
    exact min_le_right _ _
  have hFi : Integrable (fun w : E => f (w (tauT w))) P := by
    refine Integrable.of_bound
      ((hf.continuous.comp continuous_eval).measurable.comp
        (measurable_id.prodMk htm)).aestronglyMeasurable |B| ?_
    filter_upwards [hP.mem] with w hw
    exact (hB _ (hw _)).trans (le_abs_self B)
  have hJi : Integrable (fun w : E => J w (tauT w)) P := by
    refine Integrable.of_bound
      (hJc.measurable.comp (measurable_id.prodMk htm)).aestronglyMeasurable (|D| *(T:ℝ)) ?_
    filter_upwards [hP.mem] with w hw
    simpa only [Real.norm_eq_abs] using hJb w hw _ (htLe w)
  refine ⟨hFi, hJi, ?_⟩
  have he := hstop.2
  change (∫ w : E, f (w (tauT w))-f x-J w (tauT w) ∂P) = 0 at he
  rw [integral_sub (f := fun w : E => f (w (tauT w))-f x)
    (g := fun w : E => J w (tauT w)) (hFi.sub (integrable_const (f x))) hJi,
    integral_sub (f := fun w : E => f (w (tauT w)))
      (g := fun _ : E => f x) hFi (integrable_const (f x))] at he
  simp only [integral_const, probReal_univ, one_smul] at he
  change (∫ w : E, f (w (tauT w)) ∂P) = f x+∫ w : E, J w (tauT w) ∂P
  linarith

end Rhone.Diffusion
