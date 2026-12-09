/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteJumpPathLimit
public import Rhone.MarkovChain.JumpProcesses.MarkedJumpClockLaw

/-! # Finite paths of the rate-chain jump-and-hold law -/

@[expose] public section

namespace Rhone.MarkovChain

open External.RandomTrees.Skorokhod MeasureTheory

namespace RateChain

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def finiteJumpHoldPath {A S : Type*} [Fintype A] [TopologicalSpace S]
    {k : ℕ} {T : ℝ} (R : RateChain A) (hT : 0 < T) (label : A → S)
    (p : (ℕ → A) × (ℕ → ℝ)) : D T S :=
  finiteArrivalPath hT
    (fun i : Fin k => clockArrival (fun j => exponentialHold (R.rate (p.1 j)) (p.2 j)) (i.val + 1))
    (fun i : Fin (k + 1) => label (p.1 i.val))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_finiteJumpHoldPath {A S : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {k : ℕ} {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (R : RateChain A) (hT : 0 < T) (label : A → S) :
    Measurable (R.finiteJumpHoldPath (k := k) hT label) := by
  have hHold (j : ℕ) : Measurable (fun p : (ℕ → A) × (ℕ → ℝ) =>
      exponentialHold (R.rate (p.1 j)) (p.2 j)) := by
    have h : Measurable (fun q : A × ℝ => exponentialHold (R.rate q.1) q.2) :=
      measurable_from_prod_countable_right fun a => measurable_exponentialHold (R.rate a)
    have hPair : Measurable (fun p : (ℕ → A) × (ℕ → ℝ) => (p.1 j, p.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    exact h.comp hPair
  have hLabel : Measurable label := Measurable.of_discrete
  exact (measurable_finiteArrivalPath hT).comp
    ((Measurable.of_eval fun i : Fin k => measurable_clockArrival _ hHold (i.val + 1)).prodMk
      (Measurable.of_eval fun i : Fin (k + 1) =>
        hLabel.comp ((measurable_pi_apply i.val).comp measurable_fst)))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_finiteJumpClockPath_eq_map_jumpHoldLaw {n k : ℕ} {T : ℝ} {S : Type*}
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (R : RateChain (Fin (n + 1)))
    (hT : 0 < T) (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    jumpClockMeasure.map (R.finiteJumpClockPath (k := k) hT x label) =
      (R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := k) hT label) := by
  let f (w : (ℕ → ℝ) × (ℕ → ℝ)) := (R.jumpChain.categoricalPath w.1 x, w.2)
  have hf : Measurable f :=
    ((measurable_cdfSkeleton _ _).comp measurable_fst).prodMk measurable_snd
  change jumpClockMeasure.map (R.finiteJumpHoldPath (k := k) hT label ∘ f) = _
  rw [← Measure.map_map (R.measurable_finiteJumpHoldPath hT label) hf]
  rw [show jumpClockMeasure.map f = R.jumpHoldLaw x from R.map_jumpClockMeasure_jumpHoldLaw x]

end RateChain

end Rhone.MarkovChain
