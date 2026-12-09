/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CommonClockRestart
public import Rhone.Probability.FiniteLaws.ExponentialClockResidual
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Common-clock residual head after survival of the first holding interval -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Set

theorem map_jumpClockMeasure_residual_headTail {a : ℝ} (ha : 0 ≤ a) :
    (jumpClockMeasure.restrict {w | a < w.2 0}).map
      (fun w => ((w.1 0, w.2 0 - a), (fun j : ℕ => w.1 (j + 1), fun j : ℕ => w.2 (j + 1)))) =
      ENNReal.ofReal (Real.exp (-a)) •
        ((uniformClock.prod (expMeasure 1)).prod jumpClockMeasure) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Ω := (ℕ → ℝ) × (ℕ → ℝ)
  let headTail (w : Ω) :=
    ((w.1 0, w.2 0), (fun j : ℕ => w.1 (j + 1), fun j : ℕ => w.2 (j + 1)))
  let f (v : (ℝ × ℝ) × Ω) := ((v.1.1, v.1.2 - a), v.2)
  let Q := ((uniformClock.prod (expMeasure 1)).prod jumpClockMeasure)
  let A : Set ((ℝ × ℝ) × Ω) := ((univ : Set ℝ) ×ˢ Ioi a) ×ˢ univ
  have hA : MeasurableSet A := (MeasurableSet.univ.prod measurableSet_Ioi).prod MeasurableSet.univ
  have hMap : MeasurePreserving headTail jumpClockMeasure Q :=
    measurePreserving_jumpClockMeasure_headTail
  have hf0 : Measurable (fun e : ℝ => e - a) := measurable_id.sub_const a
  have hf : Measurable f := (measurable_id.prodMap hf0).prodMap measurable_id
  have hpre : headTail ⁻¹' A = {w | a < w.2 0} := by
    ext w
    simp [headTail, A]
  change (jumpClockMeasure.restrict {w | a < w.2 0}).map (f ∘ headTail) = _
  rw [← hpre, ← Measure.map_map hf hMap.measurable, ← Measure.restrict_map hMap.measurable hA,
    hMap.map_eq]
  dsimp only [A, Q]
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_univ]
  change Measure.map (Prod.map (Prod.map id (fun e : ℝ => e - a)) id)
    ((uniformClock.prod ((expMeasure 1).restrict (Ioi a))).prod jumpClockMeasure) = _
  rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hf0) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id hf0, Measure.map_id, Measure.map_id,
    map_expMeasure_restrict_Ioi_sub one_pos ha, Measure.prod_smul_right, Measure.prod_smul_left,
    one_mul]

theorem map_jumpClockMeasure_residual {a : ℝ} (ha : 0 ≤ a) :
    (jumpClockMeasure.restrict {w | a < w.2 0}).map
      (fun w => (w.1, fun j : ℕ => if j = 0 then w.2 0 - a else w.2 j)) =
      ENNReal.ofReal (Real.exp (-a)) • jumpClockMeasure := by
  let Ω := (ℕ → ℝ) × (ℕ → ℝ)
  let restore (p : (ℝ × ℝ) × Ω) : Ω :=
    (fun j => Nat.casesOn j p.1.1 p.2.1, fun j => Nat.casesOn j p.1.2 p.2.2)
  have hrestore : Measurable restore := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      cases j with
      | zero => exact measurable_fst.fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd.fst
    · apply Measurable.of_eval
      intro j
      cases j with
      | zero => exact measurable_fst.snd
      | succ j => exact (measurable_pi_apply j).comp measurable_snd.snd
  let f (w : Ω) :=
    ((w.1 0, w.2 0 - a), (fun j : ℕ => w.1 (j + 1), fun j : ℕ => w.2 (j + 1)))
  have hMap := measurePreserving_jumpClockMeasure_headTail
  have hf : Measurable f := by
    apply Measurable.prodMk
    · have hFirst : Measurable (fun w : Ω => w.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      exact ((measurable_pi_apply 0).comp measurable_fst).prodMk (hFirst.sub_const a)
    · exact hMap.measurable.snd
  have hcomp : (fun w : Ω => (w.1, fun j : ℕ => if j = 0 then w.2 0 - a else w.2 j)) =
      restore ∘ f := by
    funext w
    apply Prod.ext <;> funext j <;> cases j <;> simp [restore, f]
  rw [hcomp, ← Measure.map_map hrestore hf, map_jumpClockMeasure_residual_headTail ha,
    Measure.map_smul _ hrestore.aemeasurable, ← hMap.map_eq,
    Measure.map_map hrestore hMap.measurable]
  have hId : restore ∘ (fun w : Ω => ((w.1 0, w.2 0),
      (fun j : ℕ => w.1 (j + 1), fun j : ℕ => w.2 (j + 1)))) = id := by
    funext w
    apply Prod.ext <;> funext j <;> cases j <;> rfl
  rw [hId, Measure.map_id]

end Rhone.MarkovChain
