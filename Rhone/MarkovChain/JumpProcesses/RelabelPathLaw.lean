/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.Relabel
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldPath
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.MarkovChain.RateLumping

/-! # Path laws under bijective relabeling -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory External.RandomTrees.Skorokhod

private theorem relabel_fiber {A B : Type*} [Fintype B] [DecidableEq A]
    (e : B ≃ A) (t : A) : (Finset.univ.filter fun j : B => e j = t) = {e.symm t} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply t).symm),
    fun h => (congrArg e h).trans (e.apply_symm_apply t)⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem FinChain.relabel_lumps {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (C : FinChain A) (e : B ≃ A) : (C.relabel e).Lumps e C := by
  intro i t
  rw [relabel_fiber e t, Finset.sum_singleton]
  simp [FinChain.relabel]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem FinChain.map_relabel_pathLaw {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [DiscreteMeasurableSpace A]
    [DiscreteMeasurableSpace B] (C : FinChain A) (e : B ≃ A) (x : B) :
    ((C.relabel e).pathLaw x).map (fun w j => e (w j)) = C.pathLaw (e x) := by
  classical
  exact (C.relabel_lumps e).map_pathLaw x

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.map_relabel_integerGridPath {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    [MetricSpace A] [SecondCountableTopology A] [BorelSpace A]
    {T : ℝ} [MeasurableSpace (D T A)] [BorelSpace (D T A)]
    (C : FinChain A) (e : B ≃ A) (c : ℝ) (hT : 0 < T) (x : B) :
    ((C.relabel e).pathLaw x).map (fun w => integerGridPath c hT (fun j => e (w j))) =
      (C.pathLaw (e x)).map (integerGridPath c hT) := by
  have hE : Measurable (fun w : ℕ → B => fun j => e (w j)) :=
    Measurable.of_eval fun j => (Measurable.of_discrete (f := (e : B → A))).comp
      (measurable_pi_apply j)
  rw [← C.map_relabel_pathLaw e x, Measure.map_map (measurable_integerGridPath c hT) hE]
  rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.relabel_lumps {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (R : RateChain A) (e : B ≃ A) : (R.relabel e).Lumps e R := by
  intro i t
  rw [relabel_fiber e t, Finset.sum_singleton]
  simp [RateChain.relabel]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.map_relabel_jumpHoldLaw {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    (R : RateChain A) (e : B ≃ A) (x : B) :
    ((R.relabel e).jumpHoldLaw x).map (Prod.map (fun w j => e (w j)) id) =
      R.jumpHoldLaw (e x) :=
  (R.relabel_lumps e).map_jumpHoldLaw (fun _ _ h hEq => (h (e.injective hEq)).elim) x

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.finiteJumpHoldPath_relabel {A B S : Type*} [Fintype A] [Fintype B]
    [TopologicalSpace S] {k : ℕ} {T : ℝ} (R : RateChain A) (e : B ≃ A)
    (hT : 0 < T) (label : A → S) (p : (ℕ → B) × (ℕ → ℝ)) :
    (R.relabel e).finiteJumpHoldPath (k := k) hT (label ∘ e) p =
      R.finiteJumpHoldPath (k := k) hT label (Prod.map (fun w j => e (w j)) id p) := rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.map_relabel_finiteJumpHoldPath {A B S : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {k : ℕ} {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (R : RateChain A) (e : B ≃ A) (hT : 0 < T) (x : B) (label : A → S) :
    ((R.relabel e).jumpHoldLaw x).map ((R.relabel e).finiteJumpHoldPath (k := k) hT (label ∘ e)) =
      (R.jumpHoldLaw (e x)).map (R.finiteJumpHoldPath (k := k) hT label) := by
  have hE : Measurable (fun w : ℕ → B => fun j => e (w j)) :=
    Measurable.of_eval fun j => (Measurable.of_discrete (f := (e : B → A))).comp
      (measurable_pi_apply j)
  rw [← R.map_relabel_jumpHoldLaw e x,
    Measure.map_map (R.measurable_finiteJumpHoldPath hT label) (hE.prodMap measurable_id)]
  rfl

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem RateChain.map_relabel_finiteJumpClockPath {A S : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {n k : ℕ} {T : ℝ}
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (R : RateChain A) (e : Fin (n + 1) ≃ A)
    (hT : 0 < T) (x : A) (label : A → S) :
    jumpClockMeasure.map ((R.relabel e).finiteJumpClockPath (k := k) hT (e.symm x) (label ∘ e)) =
      (R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := k) hT label) := by
  rw [(R.relabel e).map_finiteJumpClockPath_eq_map_jumpHoldLaw hT (e.symm x) (label ∘ e),
    R.map_relabel_finiteJumpHoldPath e hT (e.symm x) label, e.apply_symm_apply]

end Rhone.MarkovChain
