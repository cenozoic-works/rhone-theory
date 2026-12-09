/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.DiscreteTickReconstruction
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpClockEvaluation
public import Rhone.MarkovChain.JumpProcesses.MarkedDiscreteJumpLaw

/-! # Generation paths from the common geometric clock -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Filter

local notation "ClockInputs" => (ℕ → ℝ) × (ℕ → ℝ)

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem scaleJumpTicks_le_mul_iff {c : ℝ} (hc : 0 < c) (a : WithTop ℕ) (m : ℕ) :
    scaleJumpTicks c a ≤ (↑((m : ℝ) * c) : WithTop ℝ) ↔ a ≤ (m : WithTop ℕ) := by
  have h := scaleJumpTicks_le_iff hc (mul_nonneg (Nat.cast_nonneg m) hc.le) a
  simpa only [mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast] using h

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem scaleJumpTicks_eq_mul_iff {c : ℝ} (hc : 0 < c) (a : WithTop ℕ) (m : ℕ) :
    scaleJumpTicks c a = (↑((m : ℝ) * c) : WithTop ℝ) ↔ a = (↑m : WithTop ℕ) := by
  by_cases ha : a = ⊤
  · subst a
    change (⊤ : WithTop ℝ) = ↑((m : ℝ) * c) ↔ (⊤ : WithTop ℕ) = ↑m
    rw [← WithTop.coe_natCast (α := ℕ) m]
    simp only [WithTop.top_ne_coe]
  · lift a to ℕ using ha
    change (↑((a : ℝ) * c) : WithTop ℝ) = ↑((m : ℝ) * c) ↔
      (((a : ℕ) : WithTop ℕ)) = (((m : ℕ) : WithTop ℕ))
    rw [WithTop.coe_inj]
    constructor
    · intro he
      have h : a = m := by exact_mod_cast (mul_right_cancel₀ hc.ne' he)
      exact h ▸ rfl
    · intro h
      have h' : a = m := WithTop.coe_injective h
      exact h' ▸ rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem geometricTickHold_pos (p e : ℝ) : 0 < geometricTickHold p e := by
  unfold geometricTickHold
  split
  · exact WithTop.coe_lt_top 0
  · exact_mod_cast Nat.succ_pos (⌊e / -Real.log (1 - p)⌋₊)

namespace FinChain

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def commonClockGenerationPath {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) (w : ClockInputs) : ℕ → Fin (n + 1) :=
  tickPath (C.jumpTickHold w.1 w.2 x) (C.discreteGenerator.jumpChain.categoricalPath w.1 x)

private theorem measurableSet_tickArrival_le {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) (i t : ℕ) :
    MeasurableSet {w : ClockInputs |
      tickArrival (C.jumpTickHold w.1 w.2 x) i ≤ (t : WithTop ℕ)} := by
  have heq :
      {w : ClockInputs | tickArrival (C.jumpTickHold w.1 w.2 x) i ≤ (t : WithTop ℕ)} =
      {w : ClockInputs |
        clockArrival (C.scaledJumpHold 1 w.1 w.2 x) i ≤ (↑((t : ℝ) * 1) : WithTop ℝ)} := by
    ext w
    simp only [Set.mem_ofPred_eq, C.scaledJumpHold_eq_scaleJumpTicks,
      clockArrival_eq_scaleJumpTicks, scaleJumpTicks_le_mul_iff one_pos]
  rw [heq]
  exact measurableSet_le (measurable_clockArrival _ (C.measurable_scaledJumpHold 1 x) i)
    measurable_const

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem measurable_commonClockGenerationPath {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) : Measurable (C.commonClockGenerationPath x) := by
  apply Measurable.of_eval
  intro t
  apply measurable_to_countable'
  intro y
  let d (w : ClockInputs) := C.jumpTickHold w.1 w.2 x
  let v (w : ClockInputs) := C.discreteGenerator.jumpChain.categoricalPath w.1 x
  let A (i : ℕ) := {w : ClockInputs | tickArrival (d w) i ≤ (t : WithTop ℕ)}
  let B (i : ℕ) := {w : ClockInputs | v w i = y}
  have hA (i : ℕ) : MeasurableSet (A i) := C.measurableSet_tickArrival_le x i t
  have hB (i : ℕ) : MeasurableSet (B i) := by
    have hv : Measurable fun w : ClockInputs => v w i :=
      (measurable_pi_apply i).comp ((measurable_cdfSkeleton _ _).comp measurable_fst)
    exact hv (measurableSet_singleton y)
  have heq : {w : ClockInputs | C.commonClockGenerationPath x w t = y} =
      ⋃ i, (A i ∩ (A (i + 1))ᶜ) ∩ B i := by
    ext w
    let hpos (i : ℕ) : 0 < d w i := geometricTickHold_pos _ _
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, A, B]
    change v w (tickRank (d w) t) = y ↔ ∃ i,
      (tickArrival (d w) i ≤ (t : WithTop ℕ) ∧
        ¬ tickArrival (d w) (i + 1) ≤ (t : WithTop ℕ)) ∧ v w i = y
    simp only [not_le, ← tickRank_eq_iff hpos]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, hi, h⟩ => hi.symm ▸ h⟩
  change MeasurableSet {w : ClockInputs | C.commonClockGenerationPath x w t = y}
  rw [heq]
  exact MeasurableSet.iUnion fun i => ((hA i).inter (hA (i + 1)).compl).inter (hB i)

private theorem ae_distinct_finite_jumpTicks {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ i, C.jumpTickHold w.1 w.2 x i ≠ ⊤ →
      C.discreteGenerator.jumpChain.categoricalPath w.1 x i ≠
        C.discreteGenerator.jumpChain.categoricalPath w.1 x (i + 1) := by
  filter_upwards [C.discreteGenerator.jumpChain.ae_jumpClockMeasure_categoricalPath_step_pos x]
    with w hw i hi hs
  let a := C.discreteGenerator.jumpChain.categoricalPath w.1 x i
  have hrate : 1 - C.P a a ≠ 0 := by
    intro h
    exact hi (by simp [FinChain.jumpTickHold, geometricTickHold, a, h])
  have hp := hw i
  change 0 < C.discreteGenerator.jumpChain.P a
    (C.discreteGenerator.jumpChain.categoricalPath w.1 x (i + 1)) at hp
  rw [← hs, C.discreteGenerator_jumpChain_P, ite_eq_right hrate, ite_eq_left rfl] at hp
  exact (lt_irrefl 0) hp

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem map_jumpClockMeasure_commonClockGenerationPath {n : ℕ}
    (C : FinChain (Fin (n + 1))) (x : Fin (n + 1)) :
    jumpClockMeasure.map (C.commonClockGenerationPath x) = C.pathLaw x := by
  let μ := jumpClockMeasure
  let f := C.commonClockGenerationPath x
  have hf : Measurable f := C.measurable_commonClockGenerationPath x
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine measure_ext_of_cylinder fun N w => ?_
  let B : Set (ℕ → Fin (n + 1)) := {v | ∀ i ≤ N, v i = w i}
  have hB : MeasurableSet B := by
    have h : B = ⋂ i : {i : ℕ // i ≤ N}, {v | v i.val = w i.val} := by
      ext v
      simp [B]
    rw [h]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)
  obtain ⟨z, h, k, _, hEnd, hStep, hRun⟩ := exists_certified_runs w N
  let c : ℝ := 1
  have hc : 0 < c := one_pos
  let A : Set ClockInputs := {u |
    (∀ i ≤ k, C.discreteGenerator.jumpChain.categoricalPath u.1 x i = z i) ∧
      (∀ i < k, C.scaledJumpHold c u.1 u.2 x i =
        (↑(((h i + 1 : ℕ) : ℝ) * c) : WithTop ℝ)) ∧
      (↑((h k : ℝ) * c) : WithTop ℝ) < C.scaledJumpHold c u.1 u.2 x k}
  have hrect : f ⁻¹' B =ᵐ[μ] A := by
    filter_upwards [C.ae_distinct_finite_jumpTicks x] with u hu
    apply propext
    change (∀ t ≤ N, tickPath (C.jumpTickHold u.1 u.2 x)
      (C.discreteGenerator.jumpChain.categoricalPath u.1 x) t = w t) ↔ _
    have hpos (i : ℕ) : 0 < C.jumpTickHold u.1 u.2 x i := geometricTickHold_pos _ _
    refine (tickPath_prefix_iff_certified_runs hpos _ w z hu h hEnd hStep hRun).trans ?_
    simp only [A, Set.mem_ofPred_eq, C.scaledJumpHold_eq_scaleJumpTicks,
      scaleJumpTicks_eq_mul_iff hc, lt_iff_not_ge, scaleJumpTicks_le_mul_iff hc]
  change (μ.map f) B = C.pathLaw x B
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [measureReal_def, Measure.map_apply hf hB, ← measureReal_def, measureReal_congr hrect]
  have hpath := C.pathLaw_real_cylinder_certified_runs x w z h k hRun
  rw [hEnd] at hpath
  exact (C.jumpClockMeasure_discrete_marked_word x hc z k h hStep).trans hpath.symm

end FinChain
end Rhone.MarkovChain
