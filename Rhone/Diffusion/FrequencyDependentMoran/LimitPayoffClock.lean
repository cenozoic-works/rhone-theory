/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffPathLimit
public import Rhone.Diffusion.FrequencyDependentMoran.ReplicatorClock

/-! # The limiting Moran trajectory in population-mean payoff coordinates -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability
open scoped NNReal

noncomputable def moranMeanPayoff (a b c d x : ℝ) : ℝ :=
  x * (a*x + b*(1-x)) + (1-x) * (c*x + d*(1-x))

noncomputable def moranRelativePayoffDrift (w a b c d x : ℝ) : ℝ :=
  x * (a*x + b*(1-x) - moranMeanPayoff a b c d x) /
    ((1-w)/w + moranMeanPayoff a b c d x)

/-- Source: traulsen2005, eq. (10), p. 2. -/
theorem moran_relative_payoff_identity {w : ℝ} (hw : 0 < w) (a b c d x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    moranAdjustedDrift w a b c d x = moranRelativePayoffDrift w a b c d x ∧
    w / moranMeanFitness w a b c d x = 1 / ((1-w)/w + moranMeanPayoff a b c d x) := by
  have hden : (1-w)/w + moranMeanPayoff a b c d x = moranMeanFitness w a b c d x / w := by
    unfold moranMeanPayoff moranMeanFitness
    field_simp [hw.ne']
    ring
  have hnum : x * (a*x + b*(1-x) - moranMeanPayoff a b c d x) =
      moranReplicatorField a b c d x := by
    unfold moranMeanPayoff moranReplicatorField
    ring
  simp only [moranAdjustedDrift, clampUnit_of_mem hx, moranRelativePayoffDrift, hden, hnum,
    div_div_eq_mul_div, one_mul, mul_comm w, and_self]

/-- Source: traulsen2005, eq. (8)–(11), pp. 2–3. -/
theorem moran_limit_relative_payoff_standard_clock
    {w a b c d : ℝ} (h : moranPayoffAdmissible w a b c d)
    (i : ∀ N : ℕ, Fin (N + 1)) {x₀ : ℝ}
    (hi : Tendsto (fun N => moranFrequency N (i N)) atTop (𝓝 x₀)) :
    ∃ γ : C(ℝ≥0, ℝ), ∃ α : ℝ≥0 ≃o ℝ≥0, ∃ z : C(ℝ≥0, ℝ),
      Tendsto (fun N => moranPayoffPathLaw w a b c d h N (i N)) atTop
        (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) ∧
      (∀ t, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = x₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        moranRelativePayoffDrift w a b c d (γ u.toNNReal)) ∧
      α 0 = 0 ∧ (∀ t : ℝ≥0, (α t : ℝ) = ∫ u in (0 : ℝ)..(t : ℝ),
        1 / ((1-w)/w + moranMeanPayoff a b c d (γ u.toNNReal))) ∧
      (∀ t, z t = γ (α.symm t)) ∧ (∀ t, z t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, z t = x₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        moranReplicatorField a b c d (z u.toNNReal)) := by
  obtain ⟨γ, hmem, hode, _, hpath⟩ := moranPayoffPathLaw_tendsto_adjustedODE h i hi
  have hstart : γ 0 = x₀ := by simpa using hode 0
  obtain ⟨α, hzero, hrate, z, hcomp, hzmem, hzode⟩ :=
    moranAdjustedODE_exists_standardClock h γ hmem (fun t => by rw [hstart]; exact hode t)
  have identities (t : ℝ≥0) := moran_relative_payoff_identity h.1 a b c d (γ t) (hmem t)
  refine ⟨γ, α, z, hpath, hmem, ?_, hzero, ?_, hcomp, hzmem, ?_⟩
  · intro t
    rw [hode t]
    congr 1
    exact intervalIntegral.integral_congr fun u _ => (identities u.toNNReal).1
  · intro t
    rw [hrate t]
    exact intervalIntegral.integral_congr fun u _ => (identities u.toNNReal).2
  · intro t
    simpa only [hstart] using hzode t

end Rhone.Diffusion
