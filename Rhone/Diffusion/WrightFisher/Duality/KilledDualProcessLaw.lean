/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualPathLaw
public import Rhone.Diffusion.WrightFisher.Duality.KilledDualGlobalPath
public import Rhone.Diffusion.WrightFisher.Selection.KilledDual
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Exact process-law duality with cemetery payoff zero -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Rhone.MarkovChain Rhone.Probability
open External.RandomTrees.Skorokhod
open scoped NNReal

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ)

theorem wfKilledTrajectory_real_cylinder {r : ℕ} (v : Fin (r + 1) → ℝ≥0)
    (hv : Monotone v) (y : Fin (r + 1) → Option ℕ) :
    jumpClockMeasure.real {w | ∀ i, wfKilledTrajectory b a d hb ha hd n w (v i) = y i} =
      wfCemeteryTransition b a d hb ha hd (v 0) (some n) (y 0) *
      ∏ j : Fin r, wfCemeteryTransition b a d hb ha hd
        ((v j.succ : ℝ) - v j.castSucc) (y j.castSucc) (y j.succ) := by
  have hRaw := wfKilledRawObservation_real_cylinder b a d hb ha hd n
    (fun i => (v i : ℝ)) (v 0).property (fun _ _ h => hv h) y
  refine (congrArg ENNReal.toReal (measure_congr ?_)).trans hRaw
  filter_upwards [ae_wfDualClock_inputs, ae_wfKilledTrajectory_rawObservation b a d hb ha hd n]
    with w hw hObs
  exact propext ⟨fun h i => h i ▸ hObs (v i), fun h i =>
    wfKilledRawObservation_unique b a d hb ha hd n w hw.2 (hObs (v i)) (h i)⟩

theorem aemeasurable_wfKilledTrajectory_apply (t : ℝ≥0) :
    AEMeasurable (fun w => wfKilledTrajectory b a d hb ha hd n w t) jumpClockMeasure := by
  let T : ℝ := (t : ℝ) + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  let u : Set.Icc (0 : ℝ) T := ⟨t, t.property, by dsimp only [T]; linarith⟩
  let : MeasurableSpace (D T (Option ℕ)) := borel _
  let : BorelSpace (D T (Option ℕ)) := ⟨rfl⟩
  have hM := (measurable_skorokhod_eval_discrete u).comp_aemeasurable
    (aemeasurable_wfKilledCompactPath b a d hb ha hd n hT)
  exact hM.congr ((ae_wfKilledTrajectory_compact_restriction b a d hb ha hd n hT).mono
    fun _ h => (h u).symm)

theorem integral_wfKilledTrajectory_payoff (v : Option ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ m, |v m| ≤ B) (t : ℝ≥0) :
    (∫ w, v (wfKilledTrajectory b a d hb ha hd n w t) ∂jumpClockMeasure) =
      wfCemeteryTransition b a d hb ha hd t (some n) none * v none +
      wfUnboundedExpectation b a d hb ha hd (fun m => v (some m)) n t := by
  let f w := wfKilledTrajectory b a d hb ha hd n w t
  let P := jumpClockMeasure.map f
  have hf : AEMeasurable f jumpClockMeasure :=
    aemeasurable_wfKilledTrajectory_apply b a d hb ha hd n t
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
  have hm (m : Option ℕ) : P.real {m} = wfCemeteryTransition b a d hb ha hd t (some n) m := by
    rw [map_measureReal_apply_of_aemeasurable hf (measurableSet_singleton m)]
    have h := wfKilledTrajectory_real_cylinder b a d hb ha hd n (r := 0)
      (fun _ => t) monotone_const (fun _ => m)
    have hSet : {w | ∀ _ : Fin 1, f w = m} = f ⁻¹' {m} := by
      ext w
      exact ⟨fun h => h 0, fun h _ => h⟩
    change jumpClockMeasure.real {w | ∀ _ : Fin 1, f w = m} = _ at h
    simpa only [hSet, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h
  have hM : Measurable v := Measurable.of_discrete
  rw [← integral_map hf hM.aestronglyMeasurable]
  have hi : Integrable v P :=
    Integrable.of_bound hM.aestronglyMeasurable B (ae_of_all _ fun m => by
      rw [Real.norm_eq_abs]
      exact hv m)
  rw [integral_countable hi]
  simp_rw [hm, smul_eq_mul]
  exact (hasSum_wfCemeteryTransition_mul b a d hb ha hd v hB hv n t.property).tsum_eq

theorem wfSelected_histMoment_killedTrajectory
    {b a d x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a d x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (s : ℝ≥0) (hS : ∀ u ∈ S, u ≤ s) (n : ℕ) (t : ℝ≥0) :
    wfHistMoment P S e n ((s : ℝ) + t) =
      ∫ w, (wfKilledTrajectory b a d hb ha hd n w t).elim 0
        (fun m => wfHistMoment P S e m s) ∂jumpClockMeasure := by
  let _ := hP.isProbabilityMeasure
  let v (m : Option ℕ) := m.elim 0 (fun k => wfHistMoment P S e k s)
  have hv (m : Option ℕ) : |v m| ≤ 1 := by
    cases m with
    | none => norm_num [v]
    | some m => exact abs_wfHistMoment_le_one P S e m s
  change _ = ∫ w, v (wfKilledTrajectory b a d hb ha hd n w t) ∂jumpClockMeasure
  rw [integral_wfKilledTrajectory_payoff b a d hb ha hd n v zero_le_one hv]
  simp only [v, Option.elim_none, mul_zero, zero_add, Option.elim_some]
  exact wfSelected_histMoment_unboundedExpectation hb ha hd hP S e s hS n t.property

theorem integral_pow_eq_wfSelected_killedTrajectory
    {b a d x : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw (-b) a d x P)
    (n : ℕ) (t : ℝ≥0) :
    (∫ w, w t ^ n ∂P) =
      ∫ w, (wfKilledTrajectory b a d hb ha hd n w t).elim 0 (fun m => x ^ m)
        ∂jumpClockMeasure := by
  let _ := hP.isProbabilityMeasure
  have h := wfSelected_histMoment_killedTrajectory hb ha hd hP ∅ (fun _ => 0) 0
    (by simp) n t
  have hStart (m : ℕ) : wfHistMoment P ∅ (fun _ => 0) m 0 = x ^ m := by
    simp only [wfHistMoment, Finset.prod_empty, mul_one, Real.toNNReal_zero]
    exact integral_eq_const (hP.start.mono fun w hw => by
      rw [hw, clampUnit_of_mem hP.start_mem])
  have hEnd : wfHistMoment P ∅ (fun _ => 0) n (↑(0 : ℝ≥0) + ↑t) = ∫ w, w t ^ n ∂P := by
    simp only [NNReal.coe_zero, zero_add, wfHistMoment, Real.toNNReal_coe,
      Finset.prod_empty, mul_one]
    exact integral_congr_ae (hP.mem.mono fun w hw => by
      change clampUnit (w t) ^ n = w t ^ n
      rw [clampUnit_of_mem (hw t)])
  rw [← hEnd, h]
  apply integral_congr_ae
  exact ae_of_all _ fun w => congrArg (fun f =>
    (wfKilledTrajectory b a d hb ha hd n w t).elim 0 f) (funext hStart)

end Rhone.Diffusion
