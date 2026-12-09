/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.KimuraBoundaryProblem
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact

/-!
# Natural-scale geometry of the Kimura fixation function -/

@[expose] public section

namespace Rhone.Diffusion

open Set

theorem normalizedScale_geometry {H : ℝ → ℝ} (hc : ContDiff ℝ 2 H)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv H z) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ z ∈ Icc (0 : ℝ) 1,
      m ≤ deriv H z ∧ deriv H z ≤ M ∧ m * z ≤ H z ∧ H z ≤ M * z ∧
      m * (1 - z) ≤ 1 - H z ∧ 1 - H z ≤ M * (1 - z) := by
  have hdc : Continuous (deriv H) :=
    (hc.deriv' (n := 1)).continuous
  obtain ⟨m, hmpos, hm⟩ := isCompact_Icc.exists_forall_le' hdc.continuousOn
    hpos
  obtain ⟨zM, hzM, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by simp⟩) hdc.continuousOn
  let M := deriv H zM
  have hMpos : 0 < M := hpos zM hzM
  have hM : ∀ z ∈ Icc (0 : ℝ) 1, deriv H z ≤ M := hmax
  have hdiff := hc.differentiable (by norm_num)
  have hlow := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    hc.continuous.continuousOn hdiff.differentiableOn
    (fun z hz => hm z (interior_subset hz))
  have hupp := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    hc.continuous.continuousOn hdiff.differentiableOn
    (fun z hz => hM z (interior_subset hz))
  refine ⟨m, M, hmpos, hMpos, ?_⟩
  intro z hz
  refine ⟨hm z hz, hM z hz, ?_, ?_, ?_, ?_⟩
  · simpa only [H0, sub_zero] using
      hlow 0 (by simp) z hz hz.1
  · simpa only [H0, sub_zero] using
      hupp 0 (by simp) z hz hz.1
  · simpa only [H1] using
      hlow z hz 1 (by simp) hz.2
  · simpa only [H1] using
      hupp z hz 1 (by simp) hz.2

/-- Source: durrett2008, “Example 7.12”; durrett2008, eq. (7.20)–(7.21), p. 265. -/
theorem kimuraFixationFn_geometry (sigma : ℝ) :
    ContDiff ℝ 2 (kimuraFixationFn sigma) ∧
      ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ z ∈ Icc (0 : ℝ) 1,
        m ≤ deriv (kimuraFixationFn sigma) z ∧
        deriv (kimuraFixationFn sigma) z ≤ M ∧
        m * z ≤ kimuraFixationFn sigma z ∧
        kimuraFixationFn sigma z ≤ M * z ∧
        m * (1 - z) ≤ 1 - kimuraFixationFn sigma z ∧
        1 - kimuraFixationFn sigma z ≤ M * (1 - z) := by
  have hc : ContDiff ℝ 2 (kimuraFixationFn sigma) := by
    by_cases hs : sigma = 0
    · subst sigma
      rw [kimuraFixationFn_zero_left]
      exact contDiff_id
    · rw [kimuraFixationFn_of_ne hs]
      unfold kimuraFixation
      fun_prop
  have hpos : ∀ z : ℝ, 0 < deriv (kimuraFixationFn sigma) z := by
    intro z
    by_cases hs : sigma = 0
    · subst sigma
      rw [kimuraFixationFn_zero_left]
      norm_num
    · rw [kimuraFixationFn_of_ne hs]
      have hd : HasDerivAt (kimuraFixation sigma)
          (2 * sigma * Real.exp (-(2 * sigma * z)) /
            (1 - Real.exp (-(2 * sigma)))) z := by
        unfold kimuraFixation
        have hl : HasDerivAt (fun y : ℝ => -(2 * sigma * y)) (-(2 * sigma)) z := by
          simpa using ((hasDerivAt_id z).const_mul (2 * sigma)).fun_neg
        convert ((hl.exp).const_sub 1).div_const
          (1 - Real.exp (-(2 * sigma))) using 1
        ring
      rw [hd.deriv]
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
  exact ⟨hc, normalizedScale_geometry hc (kimuraFixationFn_zero _) (kimuraFixationFn_one _)
    (fun z _ => hpos z)⟩

end Rhone.Diffusion
