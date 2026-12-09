/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.RateLumpingCylinder
public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw

/-! # Exact compact finite-dimensional laws of the jump path -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_finiteJumpHoldPath_eval_eq_fdd {A B : Type*} [Fintype A] [DecidableEq A]
    [MetricSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [PartialOrder B]
    (R : RateChain A) (rank : A → B)
    (hQ : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (x : A) {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T A)] [BorelSpace (D T A)]
    {k : ℕ} (hk : Fintype.card A ≤ k + 1) {n : ℕ}
    (t : Fin n → Set.Icc (0 : ℝ) T) (ht : Monotone t) :
    (R.jumpHoldLaw x).map (fun p i => R.finiteJumpHoldPath (k := k) hT id p (t i)) =
      R.fdd x (fun i => (t i : ℝ)) := by
  classical
  let X := R.finiteJumpHoldPath (k := k) hT id
  let E (p : (ℕ → A) × (ℕ → ℝ)) (i : Fin n) := X p (t i)
  have hX : Measurable X := R.measurable_finiteJumpHoldPath hT id
  have hE : Measurable E :=
    Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hX
  have hId : R.Lumps id R := by
    intro i j
    simp [Finset.sum_filter]
  apply Measure.ext_of_singleton
  intro z
  change ((R.jumpHoldLaw x).map E) {z} = _
  rw [Measure.map_apply hE (measurableSet_singleton z), R.fdd_apply_singleton,
    ← ENNReal.ofReal_toReal (measure_ne_top (R.jumpHoldLaw x) (E ⁻¹' {z}))]
  congr 1
  have hset : E ⁻¹' {z} = {p | ∀ i, X p (t i) = z i} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff, E]
  rw [hset, ← measureReal_def]
  cases n with
  | zero => simp [fddMass]
  | succ n =>
    exact hId.jumpHoldLaw_real_finiteJumpHoldPath_cylinder_fddMass rank hQ x hT hk t ht z

end Rhone.MarkovChain.RateChain
