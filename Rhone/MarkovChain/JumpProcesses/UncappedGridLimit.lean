/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedJumpClockLimit
public import Rhone.MarkovChain.JumpProcesses.DiscreteClockPathLaw
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath

/-! # Integer-grid paths converge to uncapped finite-state jump paths -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology
open External.RandomTrees.Skorokhod

private theorem tickRank_le_tick (d : ℕ → WithTop ℕ) (r : ℕ) : tickRank d r ≤ r := by
  have hA : ((Finset.range (r + 1)).filter
      (fun i => tickArrival d i ≤ (r : WithTop ℕ))).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), zero_le⟩⟩
  exact Nat.le_of_lt_succ (Finset.mem_range.mp
    (Finset.mem_of_mem_filter _ (Finset.max'_mem _ hA)))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem FinChain.uncappedScaledJumpClockPath_eq_integerGridPath {n : ℕ} {T c : ℝ}
    {S : Type*} [TopologicalSpace S] (C : FinChain (Fin (n + 1)))
    (hc : 0 < c) (hT : 0 < T) (x : Fin (n + 1)) (label : Fin (n + 1) → S)
    (w : (ℕ → ℝ) × (ℕ → ℝ)) :
    C.uncappedScaledJumpClockPath c hT x label w =
      integerGridPath c hT (fun i => label (C.commonClockGenerationPath x w i)) := by
  apply External.RandomTrees.Skorokhod.ext
  intro t
  rw [integerGridPath_apply hc]
  let d := C.jumpTickHold w.1 w.2 x
  let r := ⌊(t : ℝ) / c⌋₊
  have hr : r ≤ ⌊T / c⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right t.property.2 hc.le)
  let p : Fin (⌊T / c⌋₊ + 1) :=
    ⟨tickRank d r, Nat.lt_succ_of_le ((tickRank_le_tick d r).trans hr)⟩
  have hd (j : ℕ) : 0 < d j := geometricTickHold_pos _ _
  rw [FinChain.uncappedScaledJumpClockPath, C.finiteJumpClockPath_apply_of_tick hc hT x label w t p]
  · rfl
  · intro i
    rw [tickArrival_le_iff_le_tickRank hd (i.val + 1) r]
    exact Nat.succ_le_iff

private theorem measurable_integerGridPath_comp {n : ℕ} {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {T : ℝ}
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (c : ℝ) (hT : 0 < T)
    (label : Fin (n + 1) → S) :
    Measurable (fun w : ℕ → Fin (n + 1) => integerGridPath c hT (label ∘ w)) :=
  (measurable_integerGridPath c hT).comp
    (Measurable.of_eval fun j => Measurable.of_discrete.comp (measurable_pi_apply j))

theorem FinChain.map_uncappedScaledJumpClockPath_eq_map_pathLaw_integerGrid
    {n : ℕ} {T c : ℝ} {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (C : FinChain (Fin (n + 1))) (hc : 0 < c) (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    jumpClockMeasure.map (C.uncappedScaledJumpClockPath c hT x label) =
      (C.pathLaw x).map (fun w => integerGridPath c hT (label ∘ w)) := by
  rw [show C.uncappedScaledJumpClockPath c hT x label =
      (fun w => integerGridPath c hT (label ∘ w)) ∘ C.commonClockGenerationPath x from
      funext (C.uncappedScaledJumpClockPath_eq_integerGridPath hc hT x label),
    ← Measure.map_map (measurable_integerGridPath_comp c hT label)
      (C.measurable_commonClockGenerationPath x), C.map_jumpClockMeasure_commonClockGenerationPath]

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
theorem tendstoInDistribution_integerGridPath_uncapped {n : ℕ} {ι S : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {T : ℝ} (hT : 0 < T)
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] {C : ι → FinChain (Fin (n + 1))}
    {c : ι → ℝ} {R : RateChain (Fin (n + 1))} (hc : ∀ᶠ m in l, 0 < c m)
    (hc0 : Tendsto c l (𝓝 0))
    (hG : Tendsto (fun m => fun i j => ((C m).P i j - if i = j then 1 else 0) / c m) l (𝓝 R.Q))
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    TendstoInDistribution (fun m w => integerGridPath (c m) hT (label ∘ w)) l
      (R.uncappedJumpHoldPath hT label) (fun m => (C m).pathLaw x) (R.jumpHoldLaw x) := by
  have hExit (y : Fin (n + 1)) :
      Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)) := by
    have hy := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) y
    simpa [RateChain.rate, ← neg_div, neg_sub] using hy.neg
  have hOff (y z : Fin (n + 1)) (hzy : z ≠ y) :
      Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)) := by
    simpa only [ite_eq_right hzy.symm, sub_zero] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) z
  have hCommon := tendstoInDistribution_uncappedJumpClockPath hT hc hc0 hExit hOff x label
  refine ⟨fun m => (measurable_integerGridPath_comp (c m) hT label).aemeasurable,
    (R.measurable_uncappedJumpHoldPath hT label).aemeasurable, ?_⟩
  have hLimit := hCommon.tendsto
  have hTarget :
      (⟨jumpClockMeasure.map (R.uncappedJumpClockPath hT x label), inferInstance⟩ :
        ProbabilityMeasure (D T S)) =
      (⟨(R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT label), inferInstance⟩ :
        ProbabilityMeasure (D T S)) :=
    ProbabilityMeasure.toMeasure_injective
      (R.map_uncappedJumpClockPath_eq_map_jumpHoldLaw hT x label)
  rw [hTarget] at hLimit
  apply hLimit.congr'
  filter_upwards [hc] with m hm
  exact ProbabilityMeasure.toMeasure_injective
    ((C m).map_uncappedScaledJumpClockPath_eq_map_pathLaw_integerGrid hm hT x label)

end Rhone.MarkovChain
