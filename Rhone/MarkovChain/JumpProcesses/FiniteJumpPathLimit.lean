/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalPath
public import Rhone.MarkovChain.JumpProcesses.JumpClockCoupling

/-! # Weak limits of coupled finite jump paths under vanishing clocks -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem exponentialHold_pos {r e : ℝ} (hr : 0 ≤ r) (he : 0 < e) :
    0 < exponentialHold r e := by
  unfold exponentialHold
  split
  · exact WithTop.coe_lt_top 0
  · rename_i hz
    exact WithTop.coe_lt_coe.mpr (div_pos he (lt_of_le_of_ne hr (Ne.symm hz)))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem clockArrival_mono {hold : ℕ → WithTop ℝ} (hp : ∀ j, 0 ≤ hold j) :
    Monotone (clockArrival hold) :=
  monotone_nat_of_le_succ (fun j => le_add_of_nonneg_right (hp j))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem clockArrival_succ_pos {hold : ℕ → WithTop ℝ} (hp : ∀ j, 0 < hold j) (k : ℕ) :
    0 < clockArrival hold (k + 1) :=
  (hp k).trans_le (le_add_of_nonneg_left (clockArrival_nonneg (fun j => (hp j).le) k))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem clockArrival_strict_before_top {hold : ℕ → WithTop ℝ} (hp : ∀ j, 0 < hold j)
    {j k : ℕ} (hjk : j < k) (hk : clockArrival hold k ≠ ⊤) :
    clockArrival hold j < clockArrival hold k := by
  have hm := clockArrival_mono (fun i => (hp i).le)
  have hless : clockArrival hold (j + 1) < ⊤ :=
    (hm (Nat.succ_le_of_lt hjk)).trans_lt (lt_top_iff_ne_top.mpr hk)
  have hstep : clockArrival hold j < clockArrival hold (j + 1) := by
    have ha : clockArrival hold j ≠ ⊤ := ne_of_lt ((hm (Nat.le_succ j)).trans_lt hless)
    have hb : hold j ≠ ⊤ := by
      intro ht
      exact hless.ne (by simp only [clockArrival, ht, add_top])
    have hpos := hp j
    rw [clockArrival]
    lift clockArrival hold j to ℝ using ha with a ha'
    lift hold j to ℝ using hb with b hb'
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    exact lt_add_of_pos_right a (WithTop.coe_lt_coe.mp hpos)
  exact hstep.trans_le (hm (Nat.succ_le_of_lt hjk))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def FinChain.finiteJumpClockPath {n k : ℕ} {T : ℝ} {S : Type*}
    [TopologicalSpace S] (C : FinChain (Fin (n + 1))) (c : ℝ) (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) (w : (ℕ → ℝ) × (ℕ → ℝ)) : D T S :=
  finiteArrivalPath hT
    (fun i : Fin k => clockArrival (C.scaledJumpHold c w.1 w.2 x) (i.val + 1))
    (fun i : Fin (k + 1) => label (C.discreteGenerator.jumpChain.categoricalPath w.1 x i.val))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
noncomputable def RateChain.finiteJumpClockPath {n k : ℕ} {T : ℝ} {S : Type*}
    [TopologicalSpace S] (R : RateChain (Fin (n + 1))) (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) (w : (ℕ → ℝ) × (ℕ → ℝ)) : D T S :=
  finiteArrivalPath hT
    (fun i : Fin k => clockArrival (R.jumpHold w.1 w.2 x) (i.val + 1))
    (fun i : Fin (k + 1) => label (R.jumpChain.categoricalPath w.1 x i.val))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_finiteJumpClockPath {n k : ℕ} {ι S : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {T : ℝ} (hT : 0 < T)
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] {C : ι → FinChain (Fin (n + 1))}
    {c : ι → ℝ} {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m)
    (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m)
      l (𝓝 R.Q)) (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    TendstoInDistribution (fun m => (C m).finiteJumpClockPath (k := k) (c m) hT x label) l
      (R.finiteJumpClockPath (k := k) hT x label) (fun _ => jumpClockMeasure) jumpClockMeasure := by
  have hlabel : Measurable label := Measurable.of_discrete
  have hExit (y : Fin (n + 1)) :
      Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)) := by
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) y
    simpa [RateChain.rate, ← neg_div, neg_sub] using h.neg
  have hOff (y z : Fin (n + 1)) (hzy : z ≠ y) :
      Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)) := by
    simpa only [ite_eq_right hzy.symm, sub_zero] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) z
  apply tendstoInDistribution_finiteArrivalPath_of_ae_tendsto jumpClockMeasure hT
  · exact (Measurable.of_eval fun (i : Fin k) => measurable_clockArrival _
      (R.measurable_jumpHold x) (i.val + 1)).aemeasurable
  · intro m
    exact (Measurable.of_eval fun (i : Fin k) => measurable_clockArrival _
      ((C m).measurable_scaledJumpHold (c m) x) (i.val + 1)).aemeasurable
  · apply Measurable.aemeasurable
    exact Measurable.of_eval fun (i : Fin (k + 1)) => hlabel.comp ((measurable_pi_apply i.val).comp
      ((measurable_cdfSkeleton _ _).comp measurable_fst))
  · intro m
    apply Measurable.aemeasurable
    exact Measurable.of_eval fun (i : Fin (k + 1)) => hlabel.comp ((measurable_pi_apply i.val).comp
      ((measurable_cdfSkeleton _ _).comp measurable_fst))
  · filter_upwards [ae_jumpClockMeasure_inputs (fun y => cumulativeMass (R.jumpChain.P y)),
      R.ae_jumpClockMeasure_arrival_ne x hT] with w ⟨hu, he⟩ hhit
    obtain ⟨htime, hmark⟩ := tendsto_jumpClock_arrivals hc hc0 hExit hOff w.1 w.2 hu he x
    have hpos (j : ℕ) : 0 < R.jumpHold w.1 w.2 x j :=
      exponentialHold_pos (R.rate_nonneg _) (he j)
    refine ⟨fun i j hij => clockArrival_mono (fun j => (hpos j).le) (Nat.succ_le_succ hij),
      fun i => clockArrival_succ_pos hpos i.val,
      fun i j hij hj => clockArrival_strict_before_top hpos (Nat.succ_lt_succ hij) hj,
      fun i => hhit (i.val + 1), fun i => htime (i.val + 1), ?_, ?_⟩
    · exact tendsto_const_nhds
    · intro i hi
      refine tendsto_const_nhds.congr' ?_
      exact (hmark (i.val + 1) (ne_of_lt (hi.trans_le le_top))).mono fun m hm =>
        congrArg label (hm _ le_rfl).symm

end Rhone.MarkovChain
