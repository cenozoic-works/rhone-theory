/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.HillRobertsonBoundaryAbsorption
public import Rhone.MarkovChain.Diploid.WeakSelectionFixation

/-! # Diploid fixation probabilities converge to the complete-linkage diffusion

The sampling and diffusion laws share the two selected types and their equal scaled
effect. The comparison is at the initial frequencies of the finite chain.
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MarkovChain MarkovChain.DiploidWeakSelectionFixation
open Rhone.Analysis.ExponentialChordBounds
open scoped NNReal

private theorem kimura_eq_diffusionScale {σ : ℝ} (hσ : 0 < σ) (q : ℝ) :
    kimuraFixationFn σ q = diffusionScale (2*σ) q := by
  rw [kimuraFixationFn_of_ne hσ.ne', kimuraFixation, diffusionScale]
  rw [show -(2*σ*q) = -(2*σ)*q by ring]

/-- Durrett's three-type fixation scale at the grid frequencies, including the
boundary with no selected copies. -/
theorem hillRobertsonFixation_diploid_grid {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (i : EqualEffectCount m) :
    hillRobertsonFixation σ ((i.2.val : ℝ)/m) ((i.1 : ℝ)/m) =
      diffusionScale (2*σ) ((i.1 : ℝ)/m) * equalEffectRatio i := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hillRobertsonFixation, kimura_eq_diffusionScale hσ]
  split_ifs with h
  · simp [h, diffusionScale]
  · rw [div_div_div_cancel_right₀ hm', equalEffectRatio, mul_comm]

private theorem diffusionScale_nonneg {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    0 ≤ diffusionScale b q := by
  dsimp [diffusionScale]
  exact div_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hq)))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)))

/-- The probability of the labelled diffusion fixation event equals the scale
used in the finite-census error estimate. -/
theorem diffusion_focal_real_eq_scale {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (i : EqualEffectCount m) {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ ((i.2.val : ℝ) / m) ((i.1 : ℝ) / m) P) :
    P.real {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ u : ℝ≥0, u ≤ t → (w u).1 ≠ 0} =
      diffusionScale (2 * σ) ((i.1 : ℝ) / m) * equalEffectRatio i := by
  rw [Measure.real, hP.first_one_before_zero_probability hσ.le,
    hillRobertsonFixation_diploid_grid hm hσ]
  exact ENNReal.toReal_ofReal (mul_nonneg
    (diffusionScale_nonneg (by positivity) (by positivity)) (equalEffectRatio_mem i).1)

/-- Quantitative error for the two fixation events at the same frequencies. -/
theorem diploid_diffusion_focal_error {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hσ8 : σ / (2 * N : ℕ) ≤ 1 / 8) (i : EqualEffectCount (2 * N)) {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ ((i.2.val : ℝ) / (2 * N : ℕ))
      ((i.1 : ℝ) / (2 * N : ℕ)) P) :
    let m := 2 * N
    let s := σ / (m : ℝ)
    let D := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
      (by positivity) (by positivity) (by norm_num)
    |((equalEffectCountChain D).pathLaw i).real {w | ∃ n, w n = equalEffectAllFocal m} -
      P.real {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ u : ℝ≥0, u ≤ t → (w u).1 ≠ 0}| ≤
        4 * σ ^ 2 / m := by
  intro m s D
  have hm : 0 < m := by dsimp [m]; omega
  rw [diffusion_focal_real_eq_scale hm hσ i hP]
  exact finite_focal_diffusion_error hN hσ hσ8 i

/-- Uniform convergence of the finite labelled fixation probability to the
diffusion fixation probability for any diffusion law started at the grid frequencies. -/
theorem uniform_diploid_diffusion_focal_fixation {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (i : EqualEffectCount (2 * N)) (P : Measure C(ℝ≥0, ℝ × ℝ)),
      let m := 2 * N
      let s := σ / (m : ℝ)
      let D := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
        (by positivity) (by positivity) (by norm_num)
      IsHillRobertsonDiffusionLaw σ ((i.2.val : ℝ) / m) ((i.1 : ℝ) / m) P →
        |((equalEffectCountChain D).pathLaw i).real {w | ∃ n, w n = equalEffectAllFocal m} -
          P.real {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ u : ℝ≥0, u ≤ t → (w u).1 ≠ 0}| < ε := by
  obtain ⟨N₀, h⟩ := uniform_focal_diffusion_limit hσ hε
  refine ⟨max 1 N₀, ?_⟩
  intro N hN i P m s D hP
  have h1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hm : 0 < m := by dsimp [m]; omega
  rw [diffusion_focal_real_eq_scale hm hσ i hP]
  exact h N ((le_max_right 1 N₀).trans hN) i

/-- The isolated diffusion law has the same target scale as the finite isolated
control, including the zero-count and all-focal starts. -/
theorem diffusion_isolated_real_eq_scale {σ q : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 q P) :
    P.real {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0} =
      diffusionScale (2 * σ) q := by
  rw [Measure.real, hP.first_one_before_zero_probability, kimura_eq_diffusionScale hσ]
  exact ENNReal.toReal_ofReal (diffusionScale_nonneg (by positivity) hq)

/-- Compare the isolated finite fixation event with the isolated diffusion
event at the same initial frequency. -/
theorem isolated_diploid_diffusion_focal_error {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hσ8 : σ / (2 * N : ℕ) ≤ 1 / 8) (k : Fin (2 * N + 1)) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 ((k : ℝ) / (2 * N : ℕ)) P) :
    let m := 2 * N
    let s := σ / (m : ℝ)
    let D := diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
      (by positivity) (by positivity) (by norm_num)
    |((equalEffectCountChain D).pathLaw ⟨k, Fin.last k.val⟩).real
        {w | ∃ n, w n = equalEffectAllFocal m} -
      P.real {w | ∃ t : ℝ≥0, w t = 1 ∧ ∀ u : ℝ≥0, u ≤ t → w u ≠ 0}| ≤
        4 * σ ^ 2 / m := by
  intro m s D
  rw [diffusion_isolated_real_eq_scale hσ (by positivity) hP]
  exact isolated_focal_diffusion_error hN hσ hσ8 k

end Rhone.Diffusion
