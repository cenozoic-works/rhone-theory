/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.LinkedFixationGenerator
public import Rhone.Diffusion.WrightFisher.EntropyProduction

/-! # Uniqueness of the scalar linkage correction -/

@[expose] public section

namespace Rhone.Diffusion

open Set MeasureTheory

private theorem eqOn_zero_of_killedJacobi
    (ρ σ : ℝ) (hρ : 0 ≤ ρ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hODE : ∀ y ∈ Icc (0 : ℝ) 1,
      y * (1 - y) * deriv (deriv g) y + 2 * (1 - 2 * y) * deriv g y -
        (2 + ρ + (σ ^ 2 / 4) * (y * (1 - y))) * g y = 0) :
    EqOn g 0 (Icc (0 : ℝ) 1) := by
  let a (y : ℝ) := y * (1 - y)
  let V (y : ℝ) := 2 + ρ + (σ ^ 2 / 4) * a y
  let E (y : ℝ) := a y ^ 2 * (deriv g y ^ 2) + a y * V y * (g y ^ 2)
  let W (y : ℝ) := a y ^ 2 * g y * deriv g y
  have ha (y : ℝ) : HasDerivAt a (1 - 2 * y) y := by
    have h := (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
    change HasDerivAt a (1 * (1 - y) + y * (0 - 1)) y at h
    convert h using 1
    ring
  have hg1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) g from hg) |>.2.2
  have hgD (y : ℝ) : HasDerivAt g (deriv g y) y :=
    ((hg.differentiable (by norm_num)) y).hasDerivAt
  have hgD' (y : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) y) y :=
    ((hg1.differentiable (by norm_num)) y).hasDerivAt
  have hW (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : HasDerivAt W (E y) y := by
    have h := (((ha y).pow 2).mul (hgD y)).mul (hgD' y)
    change HasDerivAt W
      (((2 : ℝ) * a y ^ (2 - 1) * (1 - 2 * y) * g y +
        a y ^ 2 * deriv g y) * deriv g y + a y ^ 2 * g y * deriv (deriv g) y) y at h
    convert h using 1
    have ho := hODE y hy
    change a y * deriv (deriv g) y + 2 * (1 - 2 * y) * deriv g y - V y * g y = 0 at ho
    simp only [E, Nat.reduceSub, pow_one]
    linear_combination -a y * g y * ho
  have hCa : Continuous a := continuous_id.mul (continuous_const.sub continuous_id)
  have hCV : Continuous V := continuous_const.add (continuous_const.mul hCa)
  have hCE : Continuous E := ((hCa.pow 2).mul (hg1.continuous.pow 2)).add
    ((hCa.mul hCV).mul (hg.continuous.pow 2))
  have hInt : (∫ y in (0 : ℝ)..1, E y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hW y (by simpa only [uIcc_of_le zero_le_one] using hy))
      (hCE.intervalIntegrable 0 1)]
    simp [W, a]
  have hNoneg (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ E y := by
    have h₁ : 0 ≤ a y := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
    have h₂ : 0 < V y := twoLocusLinkedFixation_killing_pos ρ σ y hρ hy
    dsimp only [E]
    positivity
  have hIntZero : Ioo (0 : ℝ) 1 ⊆ {y | g y = 0} := by
    intro y hy
    change g y = 0
    by_contra hn
    have ha' : 0 < a y := mul_pos hy.1 (sub_pos.mpr hy.2)
    have hV' : 0 < V y := twoLocusLinkedFixation_killing_pos ρ σ y hρ (Ioo_subset_Icc_self hy)
    have hp : 0 < E y := by
      dsimp only [E]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_pos (mul_pos ha' hV') (sq_pos_of_ne_zero hn))
    have hpos := intervalIntegral.integral_pos zero_lt_one hCE.continuousOn
      (fun z hz => hNoneg z (Ioc_subset_Icc_self hz)) ⟨y, Ioo_subset_Icc_self hy, hp⟩
    exact hpos.ne' hInt
  have h := closure_minimal hIntZero (isClosed_eq hg.continuous continuous_const)
  rwa [closure_Ioo zero_ne_one] at h

private theorem twoLocusLinkedFixationOperator_sub (ρ σ : ℝ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y : ℝ) :
    twoLocusLinkedFixationOperator ρ σ (f - g) y =
      twoLocusLinkedFixationOperator ρ σ f y - twoLocusLinkedFixationOperator ρ σ g y := by
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  have hg1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) g from hg) |>.2.2
  have hD : deriv (f - g) = deriv f - deriv g := by
    ext x
    exact deriv_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)
  have hD' := deriv_sub (hf1.differentiable (by norm_num) y) (hg1.differentiable (by norm_num) y)
  simp only [twoLocusLinkedFixationOperator, hD, hD', Pi.sub_apply]
  ring

theorem twoLocusLinkedFixation_eqOn_of_ode (ρ σ : ℝ) (hρ : 0 ≤ ρ)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (h₁ : ∀ y ∈ Icc (0 : ℝ) 1, twoLocusLinkedFixationOperator ρ σ f₁ y + σ = 0)
    (h₂ : ∀ y ∈ Icc (0 : ℝ) 1, twoLocusLinkedFixationOperator ρ σ f₂ y + σ = 0) :
    EqOn f₁ f₂ (Icc (0 : ℝ) 1) := by
  let d := f₁ - f₂
  let A (y : ℝ) := Real.exp ((σ / 2) * y)
  let g (y : ℝ) := A y * d y
  have hg : ContDiff ℝ 2 g :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul (hf₁.sub hf₂)
  have hG : (fun z => Real.exp (-(σ / 2) * z) * g z) = d := by
    funext z
    change Real.exp (-(σ / 2) * z) * (Real.exp ((σ / 2) * z) * d z) = d z
    rw [← mul_assoc, ← Real.exp_add, show -(σ / 2) * z + (σ / 2) * z = 0 by ring,
      Real.exp_zero, one_mul]
  have hh (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      y * (1 - y) * deriv (deriv g) y + 2 * (1 - 2 * y) * deriv g y -
        (2 + ρ + (σ ^ 2 / 4) * (y * (1 - y))) * g y = 0 := by
    have h := twoLocusLinkedFixationOperator_exp_mul ρ σ hg y
    dsimp only at h
    rw [hG, show d = f₁ - f₂ from rfl, twoLocusLinkedFixationOperator_sub ρ σ hf₁ hf₂ y] at h
    have hz : twoLocusLinkedFixationOperator ρ σ f₁ y -
        twoLocusLinkedFixationOperator ρ σ f₂ y = 0 := by linarith [h₁ y hy, h₂ y hy]
    rw [hz] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_ne_zero _)
  intro y hy
  have H := eqOn_zero_of_killedJacobi ρ σ hρ hg hh hy
  change A y * (f₁ y - f₂ y) = 0 at H
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (Real.exp_ne_zero _))

end Rhone.Diffusion
