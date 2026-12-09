/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.IntegerGridHorizonRestriction
public import Rhone.MarkovChain.JumpProcesses.UncappedJointHorizonLimit
public import Rhone.MarkovChain.JumpProcesses.UncappedHorizonConsistency
public import Rhone.MarkovChain.JumpProcesses.JumpHoldFixedTime
public import Rhone.Probability.WeakConvergence.WeakMapAlmostEverywhereContinuous

/-! # Joint short-horizon convergence from one longer grid-path limit -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory Filter Topology External.RandomTrees.Skorokhod

theorem tendstoInDistribution_integerGridPath_family_of_larger_horizon
    {A H : Type*} [Fintype A] [DecidableEq A] [MetricSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [DiscreteMeasurableSpace A] [Countable H]
    {U : ℝ} (hU : 0 < U) [MeasurableSpace (D U A)] [BorelSpace (D U A)]
    (T : H → ℝ) (hT : ∀ h, 0 < T h) (hTU : ∀ h, T h < U)
    [MeasurableSpace (∀ h, D (T h) A)] [BorelSpace (∀ h, D (T h) A)]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (μ N)]
    (R : RateChain A) (x : A) (step : ℕ → ℝ) (v : ∀ N, Ω N → ℕ → A)
    (hv : ∀ N, Measurable (v N))
    (h : TendstoInDistribution (fun N => integerGridPath (step N) hU ∘ v N) atTop
      (R.uncappedJumpHoldPath hU id) μ (R.jumpHoldLaw x)) :
    TendstoInDistribution (fun N ω j => integerGridPath (step N) (hT j) (v N ω)) atTop
      (fun p j => R.uncappedJumpHoldPath (hT j) id p) μ (R.jumpHoldLaw x) := by
  let F (p : D U A) (j : H) := skorokhodHorizonRestrict (hTU j).le p
  have hY (N : ℕ) : Measurable (fun ω j => integerGridPath (step N) (hT j) (v N ω)) := by
    rw [BorelSpace.measurable_eq (α := ∀ j, D (T j) A)]
    exact (measurable_integerGridPath_family T hT (step N) id measurable_id).comp (hv N)
  have hW : Measurable (fun p j => R.uncappedJumpHoldPath (hT j) id p) := by
    rw [BorelSpace.measurable_eq (α := ∀ j, D (T j) A)]
    exact R.measurable_uncappedJumpHoldPath_family T hT id
  refine tendsto_map_of_aeContinuousAt_agree F h (fun N => (hY N).aemeasurable)
    hW.aemeasurable ?_ ?_ ?_
  · intro N ω
    funext j
    exact (skorokhodHorizonRestrict_integerGridPath (hT j) (hTU j).le (step N) (v N ω)).symm
  · filter_upwards [R.ae_uncappedJumpHoldPath_apply_eq_on_overlap x id] with p hp
    funext j
    apply External.RandomTrees.Skorokhod.ext
    intro t
    change R.uncappedJumpHoldPath (hT j) id p t =
      skorokhodHorizonRestrict (hTU j).le (R.uncappedJumpHoldPath hU id p) t
    rw [skorokhodHorizonRestrict_apply]
    exact hp (hT j) hU t (liftSkorokhodTime (hTU j).le t) rfl
  · have hcont (j : H) := R.ae_continuousAt_uncappedJumpHoldPath x id hU
      ⟨T j, (hT j).le, (hTU j).le⟩ (hT j)
    filter_upwards [ae_all_iff.mpr hcont] with p hp
    exact continuousAt_pi.mpr fun j =>
      continuousAt_skorokhodHorizonRestrict (hT j) (hTU j) (hp j)

end Rhone.MarkovChain
