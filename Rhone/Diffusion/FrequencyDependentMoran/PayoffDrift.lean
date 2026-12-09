/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffModel
public import Rhone.Probability.ContinuousPathMoments
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Payoff Moran drift and the standard replicator field -/

@[expose] public section

namespace Rhone.Diffusion

open Probability
open scoped NNReal

/-- Source: traulsen2005, “eq. (10) and following payoff definitions”; traulsen2005, p. 2. -/
noncomputable def moranReplicatorField (a b c d z : ℝ) : ℝ :=
  z * (1 - z) * ((a * z + b * (1 - z)) -
    (c * z + d * (1 - z)))

/-- Source: traulsen2005, “eqs. (3)–(4) and population-mean paragraph”; traulsen2005, pp. 1–2. -/
noncomputable def moranMeanFitness (w a b c d z : ℝ) : ℝ :=
  z * (1 - w + w * (a * z + b * (1 - z))) +
    (1 - z) * (1 - w + w * (c * z + d * (1 - z)))

/-- Source: traulsen2005, “eq. (10)”; traulsen2005, p. 2. -/
noncomputable def moranAdjustedDrift (w a b c d z : ℝ) : ℝ :=
  w * moranReplicatorField a b c d (clampUnit z) /
    moranMeanFitness w a b c d (clampUnit z)

theorem moranAdjustedDrift_regular
    {w a b c d : ℝ} (h : moranPayoffAdmissible w a b c d) :
    Continuous (moranAdjustedDrift w a b c d) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (moranAdjustedDrift w a b c d)
        (Set.Icc (0 : ℝ) 1) := by
  have hFpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < moranMeanFitness w a b c d y := by
    intro y hy
    have hid : moranMeanFitness w a b c d y =
        (1 - w + w * a) * y ^ 2 +
        ((1 - w + w * b) + (1 - w + w * c)) * (y * (1 - y)) +
        (1 - w + w * d) * (1 - y) ^ 2 := by unfold moranMeanFitness; ring
    rw [hid]
    have hcross := mul_nonneg (add_nonneg h.2.2.2.1 h.2.2.2.2)
      (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
    by_cases hz : y = 0
    · simpa [hz] using h.2.2.1
    · have hp := mul_pos h.2.1 (sq_pos_of_ne_zero hz)
      have hn := mul_nonneg h.2.2.1.le (sq_nonneg (1 - y))
      linarith
  have hR : ContDiff ℝ 1 (moranReplicatorField a b c d) := by
    unfold moranReplicatorField
    fun_prop
  have hF : ContDiff ℝ 1 (moranMeanFitness w a b c d) := by
    unfold moranMeanFitness
    fun_prop
  have hc : Continuous (moranAdjustedDrift w a b c d) := by
    unfold moranAdjustedDrift
    exact (continuous_const.mul (hR.continuous.comp continuous_clampUnit)).div
      (hF.continuous.comp continuous_clampUnit) (fun y => (hFpos _ (clampUnit_mem y)).ne')
  let raw : ℝ → ℝ := fun y =>
    w * moranReplicatorField a b c d y / moranMeanFitness w a b c d y
  have hraw : ContDiffOn ℝ 1 raw (Set.Icc (0 : ℝ) 1) :=
    (contDiff_const.mul hR).contDiffOn.div hF.contDiffOn (fun y hy => (hFpos y hy).ne')
  obtain ⟨K, hK⟩ := hraw.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 1) isCompact_Icc
  refine ⟨hc, K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have heq : ∀ u ∈ Set.Icc (0 : ℝ) 1, moranAdjustedDrift w a b c d u = raw u := by
    intro u hu
    simp only [moranAdjustedDrift, clampUnit_of_mem hu, raw]
  rw [heq y hy, heq z hz]
  exact hK.dist_le_mul y hy z hz

end Rhone.Diffusion
