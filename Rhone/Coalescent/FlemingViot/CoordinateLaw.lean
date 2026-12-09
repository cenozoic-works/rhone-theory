/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.Semigroup
public import Rhone.Probability.Kernel.KernelFiniteTimeLaw

/-! # Neutral Λ-Fleming–Viot sampling duality for the coordinate process -/

@[expose] public section

open MeasureTheory ProbabilityTheory Rhone.Probability
open scoped NNReal ENNReal

namespace Rhone.Coalescent

local notation "I" => Set.Icc (0 : ℝ) 1

local instance : Nonempty I := ⟨⟨0, by norm_num⟩⟩

variable {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)

noncomputable def lambdaFVCoordinateLaw (x : I) : Measure (ℝ≥0 → I) :=
  (existsUnique_kernelCoordinateLaw (lambdaFVIntervalTransition hΛ)
    (lambdaFVIntervalTransition_add hΛ) x).exists.choose

theorem lambdaFVCoordinateLaw_projective (x : I) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 => I) (lambdaFVCoordinateLaw hΛ x)
      (kernelFiniteTimeLaw (lambdaFVIntervalTransition hΛ) x) :=
  (existsUnique_kernelCoordinateLaw (lambdaFVIntervalTransition hΛ)
    (lambdaFVIntervalTransition_add hΛ) x).exists.choose_spec

theorem lambdaFVCoordinateLaw_eval (x : I) (t : ℝ≥0) :
    (lambdaFVCoordinateLaw hΛ x).map (fun ω => ω t) = lambdaFVIntervalTransition hΛ t x :=
  kernelCoordinateLaw_map_eval (lambdaFVIntervalTransition hΛ) x
    (lambdaFVCoordinateLaw_projective hΛ x) t

instance (x : I) : IsProbabilityMeasure (lambdaFVCoordinateLaw hΛ x) := by
  have h := Measure.isProbabilityMeasure_map_iff (μ := lambdaFVCoordinateLaw hΛ x)
    (measurable_pi_apply (0 : ℝ≥0)).aemeasurable
  rw [lambdaFVCoordinateLaw_eval hΛ x 0] at h
  exact h.mp inferInstance

theorem lambdaFVCoordinateLaw_initial (x : I) :
    (lambdaFVCoordinateLaw hΛ x).map (fun ω => ω 0) = Measure.dirac x := by
  rw [lambdaFVCoordinateLaw_eval, lambdaFVIntervalTransition_zero, Kernel.id_apply]

/-- Source: bertoin_le_gall2003, §5.2, Thm 3, eq. (18), pp. 280–282. -/
theorem lambdaFVCoordinateLaw_momentDuality (x : I) (n : ℕ) (t : ℝ≥0) :
    (∫ ω, (ω t : ℝ) ^ n ∂(lambdaFVCoordinateLaw hΛ x)) = lambdaFVMoment Λ t x n := by
  have hm := integral_map (μ := lambdaFVCoordinateLaw hΛ x)
    (φ := fun ω : ℝ≥0 → I => ω t) (f := fun y : I => (y : ℝ) ^ n)
    (measurable_pi_apply t).aemeasurable
    ((continuous_subtype_val.pow n).measurable.aestronglyMeasurable)
  rw [lambdaFVCoordinateLaw_eval] at hm
  exact hm.symm.trans (integral_lambdaFVIntervalTransition_pow hΛ t x n)

theorem lambdaFVCoordinateLaw_commonClock (x : I) (n : ℕ) (R : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    (∫ ω, (ω (R t) : ℝ) ^ n ∂(lambdaFVCoordinateLaw hΛ x)) = lambdaFVMoment Λ (R t) x n :=
  lambdaFVCoordinateLaw_momentDuality hΛ x n (R t)

end Rhone.Coalescent
