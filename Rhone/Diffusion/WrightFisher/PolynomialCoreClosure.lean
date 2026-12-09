/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Rhone.Diffusion.GeneratorC2
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Polynomial core closure for Wright–Fisher cylinder martingales -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

theorem wfDrift_martingale_contDiff_of_polynomial
    {b : ℝ → ℝ} (hb : Continuous b) {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hstate : ∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ Icc (0 : ℝ) 1)
    (hmart : ∀ f ∈ polynomialFunctions, ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) → ∀ (h : (Fin k → ℝ) →ᵇ ℝ),
      (∫ w, (f (w t) - f (w s) - ∫ u in (s : ℝ)..t,
        wfDriftGenerator b f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t,
        wfDriftGenerator b f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂P) = 0 := by
  classical
  let E := C(ℝ≥0, ℝ)
  let A := wfDriftGenerator b
  let H : E → ℝ := fun w => h (fun j => w (r j))
  let defect (g : ℝ → ℝ) (w : E) :=
    (g (w t) - g (w s) - ∫ u in (s : ℝ)..t, A g (w u.toNNReal)) * H w
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hfc : Continuous f := hf.continuous
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  have hf1c : Continuous (deriv f) := hf1.continuous
  have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hf2c := continuous_deriv_deriv_of_contDiff_two hf
  have hAc : Continuous (A f) := by
    change Continuous (fun z => z * (1 - z) / 2 * deriv (deriv f) z + b z * deriv f z)
    fun_prop
  have hdefI : ∀ g : ℝ → ℝ, Continuous g → Continuous (A g) → Integrable (defect g) P := by
    intro g hgc hAg
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc.continuousOn
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hAg.continuousOn
    have hgi : ∀ v : ℝ≥0, Integrable (fun w : E => g (w v)) P := by
      intro v
      apply Integrable.mono' (integrable_const |B|)
        (hgc.comp (continuous_eval_const v)).aestronglyMeasurable
      filter_upwards [hstate] with w hw
      exact (hB (w v) (hw v)).trans (le_abs_self B)
    have hJc : Continuous (fun w : E => ∫ u in (s : ℝ)..t, A g (w u.toNNReal)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => A g (w u.toNNReal))
        (hAg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, A g (w u.toNNReal)) P := by
      apply Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable
      filter_upwards [hstate] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHc.aestronglyMeasurable (ae_of_all _ hHb)
  have herror : ∀ (δ : ℝ), 0 ≤ δ → ∀ (v v' : ℝ → ℝ),
      (∀ z, HasDerivAt v (v' z) z) → Continuous v' → v 0 = 0 →
      (∀ z ∈ Icc (0 : ℝ) 1, |v' z| ≤ δ) → ∀ z ∈ Icc (0 : ℝ) 1, |v z| ≤ δ := by
    intro δ hδ v v' hd hc hz hb z hzi
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := z) (fun u _ => hd u) (hc.intervalIntegrable _ _)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := z) (f := v') (C := δ) (fun u hu =>
        hb u ⟨(uIoc_of_le hzi.1 ▸ hu).1.le, (uIoc_of_le hzi.1 ▸ hu).2.trans hzi.2⟩)
    rw [he, hz, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hzi.1] at hn
    exact hn.trans (mul_le_of_le_one_right hδ hzi.2)
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ[X],
      (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε) := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
      (deriv (deriv f)) hf2c.continuousOn ε hε
    let p : ℝ[X] := C (f 0) + C (deriv f 0) * X +
      ∑ j ∈ Finset.range (q.natDegree + 1),
        C (q.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * X ^ (j + 2)
    have hp2 : p.derivative.derivative = q := by
      dsimp [p]
      simp only [derivative_add, derivative_C, derivative_C_mul_X,
        zero_add, derivative_sum, derivative_C_mul_X_pow]
      conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
      apply Finset.sum_congr rfl
      intro j hj
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_ofNat]
      congr 2
      field_simp
      simp [Nat.cast_add]
    have hp0 : p.eval 0 = f 0 := by simp [p, eval_finsetSum, pow_succ]
    have hp1 : p.derivative.eval 0 = deriv f 0 := by
      simp [p, eval_finsetSum, pow_succ]
    have hb2 : ∀ z ∈ Icc (0 : ℝ) 1,
        |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε := by
      simpa only [hp2] using fun z hz => (hq z hz).le
    have hb1 : ∀ z ∈ Icc (0 : ℝ) 1,
        |p.derivative.eval z - deriv f z| ≤ ε := by
      apply herror ε hε.le (fun z => p.derivative.eval z - deriv f z)
        (fun z => p.derivative.derivative.eval z - deriv (deriv f) z)
      · intro z
        exact (p.derivative.hasDerivAt z).sub (hf1d z).hasDerivAt
      · exact p.derivative.derivative.continuous.sub hf2c
      · exact sub_eq_zero.mpr hp1
      · exact hb2
    refine ⟨p, ?_, hb1, hb2⟩
    apply herror ε hε.le (fun z => p.eval z - f z)
      (fun z => p.derivative.eval z - deriv f z)
    · intro z
      exact (p.hasDerivAt z).sub (hfd z).hasDerivAt
    · exact p.derivative.continuous.sub hf1c
    · exact sub_eq_zero.mpr hp0
    · exact hb1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn (s := Icc (0 : ℝ) 1))
  let L : ℝ := (2 + |(t : ℝ) - s| * (1 + |B|)) * ‖h‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmain : ∀ ε : ℝ, 0 < ε → |∫ w, defect f w ∂P| ≤ L * ε := by
    intro ε hε
    obtain ⟨p, hp0, hp1, hp2⟩ := happrox ε hε
    have hpAc : Continuous (A (fun z => p.eval z)) := by
      change Continuous (fun z => z * (1 - z) / 2 * deriv (deriv (fun y => p.eval y)) z +
        b z * deriv (fun y => p.eval y) z)
      have he : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := funext fun z => p.deriv
      rw [he]
      simp only [Polynomial.deriv]
      fun_prop
    have hzero : (∫ w, defect (fun z => p.eval z) w ∂P) = 0 :=
      hmart (fun z => p.eval z) ⟨p, rfl⟩ s t hst k r hr h
    have hAerr : ∀ z ∈ Icc (0 : ℝ) 1,
        |A (fun z => p.eval z) z - A f z| ≤ (1 + |B|) * ε := by
      intro z hz
      have he : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := funext fun z => p.deriv
      have hzprod : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
      have hzprod1 : z * (1 - z) / 2 ≤ 1 := by nlinarith [sq_nonneg z]
      have hb := (hB z hz).trans (le_abs_self B)
      change |z * (1 - z) / 2 * deriv (deriv (fun y => p.eval y)) z +
        b z * deriv (fun y => p.eval y) z -
        (z * (1 - z) / 2 * deriv (deriv f) z + b z * deriv f z)| ≤ _
      rw [he]
      simp only [Polynomial.deriv]
      have hi : z * (1 - z) / 2 * p.derivative.derivative.eval z + b z * p.derivative.eval z -
          (z * (1 - z) / 2 * deriv (deriv f) z + b z * deriv f z) =
          z * (1 - z) / 2 * (p.derivative.derivative.eval z - deriv (deriv f) z) +
          b z * (p.derivative.eval z - deriv f z) := by ring
      rw [hi]
      calc
        _ ≤ |z * (1 - z) / 2 * (p.derivative.derivative.eval z - deriv (deriv f) z)| +
            |b z * (p.derivative.eval z - deriv f z)| := abs_add_le _ _
        _ ≤ ε + |B| * ε := by
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hzprod (by norm_num))]
          exact add_le_add ((mul_le_mul_of_nonneg_left (hp2 z hz) (by positivity)).trans
            (mul_le_of_le_one_left hε.le hzprod1))
            (mul_le_mul hb (hp1 z hz) (abs_nonneg _) (abs_nonneg _))
        _ = (1 + |B|) * ε := by ring
    have hbound : ∀ᵐ w ∂P, ‖defect (fun z => p.eval z) w - defect f w‖ ≤ L * ε := by
      filter_upwards [hstate] with w hw
      have hj : |(∫ u in (s : ℝ)..t, A (fun z => p.eval z) (w u.toNNReal)) -
          ∫ u in (s : ℝ)..t, A f (w u.toNNReal)| ≤ (1 + |B|) * ε * |(t : ℝ) - s| := by
        rw [← intervalIntegral.integral_sub
          (f := fun u : ℝ => A (fun z => p.eval z) (w u.toNNReal))
          (g := fun u : ℝ => A f (w u.toNNReal))
          ((hpAc.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
          ((hAc.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)]
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun u : ℝ => A (fun z => p.eval z) (w u.toNNReal) - A f (w u.toNNReal))
            (a := (s : ℝ)) (b := (t : ℝ)) (C := (1 + |B|) * ε)
            (fun u _ => hAerr (w u.toNNReal) (hw u.toNNReal)))
      have he : defect (fun z => p.eval z) w - defect f w =
          ((p.eval (w t) - f (w t)) - (p.eval (w s) - f (w s)) -
            ((∫ u in (s : ℝ)..t, A (fun z => p.eval z) (w u.toNNReal)) -
              ∫ u in (s : ℝ)..t, A f (w u.toNNReal))) * H w := by dsimp [defect]; ring
      rw [he, norm_mul, Real.norm_eq_abs]
      have hd := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hp0 _ (hw t)) (hp0 _ (hw s)))) hj)
      calc
        _ ≤ (ε + ε + ((1 + |B|) * ε * |(t : ℝ) - s|)) * ‖h‖ :=
          mul_le_mul hd (hHb w) (norm_nonneg _) (by positivity)
        _ = L * ε := by dsimp [L]; ring
    have hh := norm_integral_le_of_norm_le_const hbound
    rw [integral_sub (hdefI _ p.continuous hpAc) (hdefI f hfc hAc), hzero, zero_sub,
      norm_neg, probReal_univ, mul_one] at hh
    exact hh
  change (∫ w, defect f w ∂P) = 0
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra hn
  have hp : 0 < |∫ w, defect f w ∂P| := lt_of_not_ge hn
  have he := hmain (|∫ w, defect f w ∂P| / (L + 1)) (div_pos hp (by positivity))
  have hlt : L * (|∫ w, defect f w ∂P| / (L + 1)) < |∫ w, defect f w ∂P| := by
    have heq := div_mul_cancel₀ (|∫ w, defect f w ∂P|) (by positivity : L + 1 ≠ 0)
    nlinarith
  exact (not_lt_of_ge he) hlt

theorem wfSelectionMutation_martingale_contDiff_of_polynomial
    {sigma theta1 theta2 : ℝ} {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hstate : ∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ Icc (0 : ℝ) 1)
    (hmart : ∀ f ∈ polynomialFunctions, ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) → ∀ (h : (Fin k → ℝ) →ᵇ ℝ),
      (∫ w, (f (w t) - f (w s) - ∫ u in (s : ℝ)..t,
        wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t,
        wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂P) = 0 :=
  wfDrift_martingale_contDiff_of_polynomial
    (b := fun z => sigma * z * (1 - z) + (theta1 * (1 - z) - theta2 * z) / 2)
    (by fun_prop) hstate hmart hf s t hst k r hr h

theorem IsMartingaleSolution.wfDrift_martingale_contDiff
    {b : ℝ → ℝ} (hb : Continuous b) {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsMartingaleSolution (wfDriftGenerator b) polynomialFunctions (Icc 0 1) x P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t, wfDriftGenerator b f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂P) = 0 := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  exact wfDrift_martingale_contDiff_of_polynomial hb hP.mem hP.martingale hf s t hst k r hr h

theorem IsWrightFisherSelectionMutationDiffusionLaw.martingale_contDiff
    {sigma theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma theta1 theta2 x P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ s) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t) - f (w s) -
      ∫ u in (s : ℝ)..t,
        wfSelectionMutationGenerator sigma theta1 theta2 f (w u.toNNReal)) *
      h (fun j => w (r j)) ∂P) = 0 := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  exact wfSelectionMutation_martingale_contDiff_of_polynomial hP.mem hP.martingale
    hf s t hst k r hr h

end Rhone.Diffusion
