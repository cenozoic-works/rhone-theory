/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.DiploidClassicalPathLimit
public import Rhone.Diffusion.WrightFisher.Mutation.Relaxation

/-! # A mutation clock counterexample for the random-union diploid Wright–Fisher chain -/

@[expose] public section

namespace Rhone.Diffusion

open Filter MeasureTheory Topology MarkovChain Rhone.Probability
open scoped NNReal BoundedContinuousFunction

theorem diploidMutationClock_actualProbability :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      wfClassicalSMProb 0 4 4 (2 * N) x =
        x * (1 - (1 : ℝ) / N) + (1 - x) / N := by
  have hmul : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id
  filter_upwards [hmul.eventually
    (wfClassicalSMProb_eventually_eq 0 (theta1 := 4) (theta2 := 4) (by norm_num) (by norm_num)),
    eventually_ge_atTop 1] with N hN hpos x
  rw [hN x]
  push_cast
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
  ring

private noncomputable def mutationObservationAtOne : C(ℝ≥0, ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun w => clampUnit (w 1), continuous_clampUnit.comp (continuous_eval_const 1)⟩ 1
    (fun x y => by
      have hx := clampUnit_mem (x 1)
      have hy := clampUnit_mem (y 1)
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

/-- Source: lucon2009_selection, Definition 1.3, eq. (2), Lemma 1.1, pp. 1–2. -/
theorem diploidMutationClock_no_unadjusted_path_limit :
    ¬ ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw 0 2 2 0 P ∧
      ∀ F : C(ℝ≥0, ℝ) →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (rescaledPath ((2 * N : ℕ) : ℝ)
            (fun k => ((ω k : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)))
            ∂((wfClassicalSMChain 0 4 4 (2 * N)).pathLaw 0))
          atTop (𝓝 (∫ w, F w ∂P)) := by
  rintro ⟨P, hP, hconv⟩
  have hi : Tendsto (fun m : ℕ => (((0 : Fin (2 * m + 1)) : ℕ) : ℝ) /
      ((2 * m : ℕ) : ℝ)) atTop (𝓝 0) := by
    simp
  obtain ⟨Q, hQ, hactual⟩ :=
    wfClassicalSMChain_evenCopies_pathLaw_converges 0 (theta1 := 4) (theta2 := 4)
      (by norm_num) (by norm_num) (fun _ => 0) hi
  have hobs := tendsto_nhds_unique (hconv mutationObservationAtOne) (hactual mutationObservationAtOne)
  have hp : (∫ w, mutationObservationAtOne w ∂P) = 1 / 2 * (1 - Real.exp (-2)) := by
    calc
      _ = ∫ w, w 1 ∂P := integral_congr_ae (hP.mem.mono fun w hw => clampUnit_of_mem (hw 1))
      _ = _ := by
        rw [hP.mutation_mean (by norm_num) (by norm_num) (by simp) 1]
        norm_num
  have hq : (∫ w, mutationObservationAtOne w ∂Q) = 1 / 2 * (1 - Real.exp (-4)) := by
    calc
      _ = ∫ w, w 1 ∂Q := integral_congr_ae (hQ.mem.mono fun w hw => clampUnit_of_mem (hw 1))
      _ = _ := by
        rw [hQ.mutation_mean (by norm_num) (by norm_num) (by simp) 1]
        norm_num
  rw [hp, hq] at hobs
  have hexp := Real.exp_lt_exp.mpr (show (-4 : ℝ) < -2 by norm_num)
  linarith

end Rhone.Diffusion
