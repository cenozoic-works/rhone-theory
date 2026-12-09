/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.KimuraScaleGeometry
public import Rhone.Diffusion.WrightFisher.Selection.Mutation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Kimura Green potential for polynomial forcing -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory

set_option maxHeartbeats 800000 in
theorem kimuraGreen_polynomial_forcing (sigma : ℝ) (p : Polynomial ℝ) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    let u : ℝ → ℝ := fun x =>
      2 * (1 - h x) *
        (∫ y in (0 : ℝ)..x, (h y) ^ 2 * p.eval y / deriv h y) +
      2 * h x *
        (∫ y in x..(1 : ℝ), h y * (1 - h y) * p.eval y / deriv h y)
    ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      ∀ x : ℝ, wfSelectionMutationGenerator sigma 0 0 u x =
        -(h x * x * (1 - x) * p.eval x) := by
  classical
  let h : ℝ → ℝ := kimuraFixationFn sigma
  have hC2 : ContDiff ℝ 2 h := (kimuraFixationFn_geometry sigma).1
  have hjet : (∀ z : ℝ, 0 < deriv h z) ∧
      ∀ z : ℝ, deriv (deriv h) z = -(2 * sigma) * deriv h z := by
    by_cases hs : sigma = 0
    · subst sigma
      simp only [h, kimuraFixationFn_zero_left]
      norm_num
    · have hd (z : ℝ) : HasDerivAt h
          (2 * sigma * Real.exp (-(2 * sigma * z)) /
            (1 - Real.exp (-(2 * sigma)))) z := by
        change HasDerivAt (kimuraFixationFn sigma) _ z
        rw [kimuraFixationFn_of_ne hs]
        unfold kimuraFixation
        have hl : HasDerivAt (fun y : ℝ => -(2 * sigma * y)) (-(2 * sigma)) z := by
          simpa using ((hasDerivAt_id z).const_mul (2 * sigma)).fun_neg
        convert ((hl.exp).const_sub 1).div_const
          (1 - Real.exp (-(2 * sigma))) using 1
        ring
      have hdf : deriv h = fun z => 2 * sigma * Real.exp (-(2 * sigma * z)) /
          (1 - Real.exp (-(2 * sigma))) := funext fun z => (hd z).deriv
      refine ⟨?_, ?_⟩
      · intro z
        rw [(hd z).deriv]
        rcases lt_or_gt_of_ne hs with hsneg | hspos
        · apply div_pos_of_neg_of_neg
          · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hsneg)
              (Real.exp_pos _)
          · have he : 1 < Real.exp (-(2 * sigma)) := Real.one_lt_exp_iff.mpr (by linarith)
            linarith
        · apply div_pos
          · positivity
          · have he : Real.exp (-(2 * sigma)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            linarith
      · intro z
        have hl : HasDerivAt (fun y : ℝ => -(2 * sigma * y)) (-(2 * sigma)) z := by
          simpa using ((hasDerivAt_id z).const_mul (2 * sigma)).fun_neg
        have hh := ((hl.exp.const_mul (2 * sigma)).div_const
          (1 - Real.exp (-(2 * sigma)))).deriv
        rw [hdf]
        rw [hh]
        ring
  have hn (z : ℝ) : deriv h z ≠ 0 := (hjet.1 z).ne'
  have hC1 : ContDiff ℝ 1 h := hC2.of_le (by norm_num)
  have hprime : ContDiff ℝ 1 (deriv h) := hC2.deriv' (n := 1)
  have hp : ContDiff ℝ 1 (fun z : ℝ => p.eval z) := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
  let f : ℝ → ℝ := fun y => (h y) ^ 2 * p.eval y / deriv h y
  let g : ℝ → ℝ := fun y => h y * (1 - h y) * p.eval y / deriv h y
  have hf : ContDiff ℝ 1 f := ((hC1.pow 2).mul hp).div hprime hn
  have hg : ContDiff ℝ 1 g := ((hC1.mul (contDiff_const.sub hC1)).mul hp).div hprime hn
  have hsmooth (v : ℝ → ℝ) (hv : ContDiff ℝ 1 v) (a : ℝ) :
      ContDiff ℝ 2 (fun x => ∫ y in a..x, v y) := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hv.continuous.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt,
      ?_, ?_⟩
    · norm_num
    · have hd : deriv (fun x => ∫ y in a..x, v y) = v :=
        funext fun x => (hv.continuous.integral_hasStrictDerivAt a x).hasDerivAt.deriv
      rw [hd]
      exact hv
  let I : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  let J : ℝ → ℝ := fun x => ∫ y in x..(1 : ℝ), g y
  have hI : ContDiff ℝ 2 I := hsmooth f hf 0
  have hJfun : J = fun x => -(∫ y in (1 : ℝ)..x, g y) := by
    funext x
    exact intervalIntegral.integral_symm (μ := volume) (f := g) (a := 1) (b := x)
  have hJ : ContDiff ℝ 2 J := by
    rw [hJfun]
    exact (hsmooth g hg 1).neg
  have hId (x : ℝ) : HasDerivAt I (f x) x :=
    (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hJd (x : ℝ) : HasDerivAt J (-g x) x := by
    rw [hJfun]
    exact (hg.continuous.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
  let u : ℝ → ℝ := fun x => 2 * (1 - h x) * I x + 2 * h x * J x
  have hu : ContDiff ℝ 2 u :=
    ((contDiff_const.mul (contDiff_const.sub hC2)).mul hI).add
      ((contDiff_const.mul hC2).mul hJ)
  have hud (x : ℝ) : HasDerivAt u (2 * deriv h x * (J x - I x)) x := by
    have hh := (hC2.differentiable (by norm_num) x).hasDerivAt
    have he := (((hh.const_sub 1).const_mul 2).mul (hId x)).add
      ((hh.const_mul 2).mul (hJd x))
    convert he using 1
    simp only [f, g]
    field_simp [hn x]
    ring
  have hudfun : deriv u = fun x => 2 * deriv h x * (J x - I x) :=
    funext fun x => (hud x).deriv
  have hudd (x : ℝ) : HasDerivAt (deriv u)
      (2 * deriv (deriv h) x * (J x - I x) - 2 * h x * p.eval x) x := by
    have hh := (hprime.differentiable (by norm_num) x).hasDerivAt
    rw [hudfun]
    convert ((hh.const_mul 2).mul ((hJd x).sub (hId x))) using 1
    simp only [f, g, Pi.sub_apply]
    field_simp [hn x]
    ring
  change ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧ _
  refine ⟨hu, ?_, ?_, ?_⟩
  · simp [u, I, J, h, kimuraFixationFn_zero]
  · simp [u, I, J, h, kimuraFixationFn_one]
  · intro x
    rw [wfSelectionMutationGenerator, wfGenerator, (hud x).deriv, (hudd x).deriv, hjet.2 x]
    ring

end Rhone.Diffusion
