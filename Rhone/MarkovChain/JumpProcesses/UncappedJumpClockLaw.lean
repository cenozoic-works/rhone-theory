/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpHoldUncapped

/-! # The measurable common-clock law without a deterministic jump cap -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory ProbabilityTheory Filter Topology
open External.RandomTrees.Skorokhod

variable {n : ℕ} (R : RateChain (Fin (n + 1)))

local notation "Ω" => (ℕ → ℝ) × (ℕ → ℝ)

def uncappedJumpClockPath {S : Type*} [TopologicalSpace S] {T : ℝ} (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) (w : Ω) : D T S :=
  R.uncappedJumpHoldPath hT label (R.jumpChain.categoricalPath w.1 x, w.2)

theorem ae_finiteJumpClockPath_eq_uncapped {S : Type*} [TopologicalSpace S] {T : ℝ} (hT : 0 < T)
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ᶠ k in atTop,
      R.finiteJumpClockPath (k := k) hT x label w = R.uncappedJumpClockPath hT x label w := by
  filter_upwards [R.ae_jumpClockMeasure_tendsto_clockArrival x,
    ae_jumpClockMeasure_inputs (fun a => cumulativeMass (R.jumpChain.P a))] with w hw hu
  let p := (R.jumpChain.categoricalPath w.1 x, w.2)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).mp hw T)
  have hex : ∃ j, (T : WithTop ℝ) < R.holdArrival p (j + 1) :=
    ⟨k, hk (k + 1) (Nat.le_succ k)⟩
  filter_upwards [eventually_ge_atTop (R.horizonJumpCap T p)] with j hj
  exact R.finiteJumpHoldPath_eq_of_past_horizon hT label p hu.2 hj (R.horizonJumpCap_past T p hex)

section Measurability

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
variable {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]

theorem measurable_uncappedJumpClockPath (hT : 0 < T) (x : Fin (n + 1))
    (label : Fin (n + 1) → S) :
    Measurable (R.uncappedJumpClockPath hT x label) := by
  have hf : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun a => cumulativeMass (R.jumpChain.P a)) x
  exact (R.measurable_uncappedJumpHoldPath hT label).comp
    ((hf.comp measurable_fst).prodMk measurable_snd)

theorem map_uncappedJumpClockPath_eq_map_jumpHoldLaw (hT : 0 < T) (x : Fin (n + 1))
    (label : Fin (n + 1) → S) :
    jumpClockMeasure.map (R.uncappedJumpClockPath hT x label) =
      (R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT label) := by
  let f (w : Ω) := (R.jumpChain.categoricalPath w.1 x, w.2)
  have hSk : Measurable (fun u : ℕ → ℝ => R.jumpChain.categoricalPath u x) :=
    measurable_cdfSkeleton (fun a => cumulativeMass (R.jumpChain.P a)) x
  have hf : Measurable f := (hSk.comp measurable_fst).prodMk measurable_snd
  change jumpClockMeasure.map (R.uncappedJumpHoldPath hT label ∘ f) = _
  rw [← Measure.map_map (R.measurable_uncappedJumpHoldPath hT label) hf,
    show jumpClockMeasure.map f = R.jumpHoldLaw x from R.map_jumpClockMeasure_jumpHoldLaw x]

end Measurability

theorem tendstoInDistribution_finiteJumpHoldPath_uncapped
    {A S : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (Q : RateChain A) (x : A) {T : ℝ} (hT : 0 < T) (label : A → S)
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] :
    TendstoInDistribution (fun k => Q.finiteJumpHoldPath (k := k) hT label) atTop
      (Q.uncappedJumpHoldPath hT label) (fun _ => Q.jumpHoldLaw x) (Q.jumpHoldLaw x) := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun _ => (Q.measurable_finiteJumpHoldPath hT label).aemeasurable)
    (Q.measurable_uncappedJumpHoldPath hT label).aemeasurable ?_
  filter_upwards [Q.ae_finiteJumpHoldPath_eq_uncapped x hT label] with p hp
  refine tendsto_const_nhds.congr' ?_
  exact (eventually_ge_atTop (Q.horizonJumpCap T p)).mono fun k hk => (hp k hk).symm

end Rhone.MarkovChain.RateChain
