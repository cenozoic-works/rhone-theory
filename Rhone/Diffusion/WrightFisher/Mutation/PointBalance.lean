/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.StationaryPathLaw

/-! # Mutation–selection balance in the Wright–Fisher diffusion is not a point mass -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory Rhone.Probability
open scoped NNReal

theorem wfSelectionMutation_no_stationary_point {s a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw s a b (Measure.dirac x) P) :
    ¬ ∀ t : ℝ≥0, P.map (fun w => w t) = Measure.dirac x := by
  intro hconst
  have hm (n : ℕ) (t : ℝ) : wfHistMoment P ∅ (fun _ => 0) n t = x ^ n := by
    simp only [wfHistMoment, Finset.prod_empty, mul_one]
    have he := integral_map (μ := P) (f := fun z : ℝ => clampUnit z ^ n)
      (ContinuousMap.measurable_eval t.toNNReal).aemeasurable
      (continuous_clampUnit.pow n).aestronglyMeasurable
    rw [← he, hconst, integral_dirac, clampUnit_of_mem hx]
  have eq1 := wfHistMoment_integral_eq_initialLaw hP ∅ (fun _ => 0)
    (u0 := 0) (by simp) 1 (t := 1) (by norm_num)
  have eq2 := wfHistMoment_integral_eq_initialLaw hP ∅ (fun _ => 0)
    (u0 := 0) (by simp) 2 (t := 1) (by norm_num)
  norm_num [hm, wfMomentRate, intervalIntegral.integral_const] at eq1 eq2
  have hxv : x * (1 - x) = 0 := by linear_combination eq2 - 2 * x * eq1
  rcases mul_eq_zero.mp hxv with hx0 | hx1
  · rw [hx0] at eq1
    linarith
  · have he : x = 1 := by linarith
    rw [he] at eq1
    linarith

end Rhone.Diffusion
