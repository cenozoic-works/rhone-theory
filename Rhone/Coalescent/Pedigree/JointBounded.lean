/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.JointHorizon
public import Rhone.MarkovChain.JumpProcesses.JumpHoldFixedTime
public import Rhone.Probability.WeakConvergence.WeakMapAlmostEverywhereContinuous
public import Rhone.Probability.Skorokhod.HorizonRestriction
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Almost-sure weak limits for bounded families of compact horizons -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  {H : Type*} [Countable H] (T : H → ℝ) (hT : ∀ h, 0 < T h)
  [MeasurableSpace (∀ h, D (T h) (MendelPartition A))]
  [BorelSpace (∀ h, D (T h) (MendelPartition A))]

theorem tendsto_mendelQuenchedJoint_of_larger_horizon
    {U : ℝ} (hU : 0 < U) (hTU : ∀ h, T h < U)
    [MeasurableSpace (D U (MendelPartition A))] [BorelSpace (D U (MendelPartition A))]
    (p : ℕ → ℕ) (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (G : (n : ℕ) → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hL : Tendsto (fun n => mendelQuenchedGridPathLaw hU (p n) (x n) (G n)) atTop
      (𝓝 (mendelKingmanCompactLaw (A := A) hU))) :
    Tendsto (fun n => mendelQuenchedJointGridPathLaw T hT (p n) (x n) (G n)) atTop
      (𝓝 (mendelKingmanJointCompactLaw (A := A) T hT)) := by
  let R : RateChain (MendelPartition A) := partitionChain A
  let μ (n : ℕ) := mendelSamplePathLaw (G n) 0 (x n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProbabilityMeasure_mendelSamplePathLaw ..
  let X (n : ℕ) (w : ℕ → A → GeneSlot (MendelKingmanPop A (p n))) :=
    integerGridPath (mendelKingmanStep A (p n)) hU (fun j => kerPartition (w j))
  let Y (n : ℕ) (w : ℕ → A → GeneSlot (MendelKingmanPop A (p n))) (j : H) :=
    integerGridPath (mendelKingmanStep A (p n)) (hT j) (fun k => kerPartition (w k))
  let Z (w : (ℕ → MendelPartition A) × (ℕ → ℝ)) := R.uncappedJumpHoldPath hU id w
  let W (w : (ℕ → MendelPartition A) × (ℕ → ℝ)) (h : H) :=
    R.uncappedJumpHoldPath (hT h) id w
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_integerGridPath (mendelKingmanStep A (p n)) hU).comp
      (measurable_kerPartitionTrace (p n))
  have hY (n : ℕ) : Measurable (Y n) := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact (measurable_integerGridPath_family T hT (mendelKingmanStep A (p n))
      id measurable_id).comp (measurable_kerPartitionTrace (p n))
  have hZ : Measurable Z := R.measurable_uncappedJumpHoldPath hU id
  have hW : Measurable W := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact R.measurable_uncappedJumpHoldPath_family T hT id
  have hConv : TendstoInDistribution X atTop Z μ (R.jumpHoldLaw ⊥) :=
    ⟨fun n => (hX n).aemeasurable, hZ.aemeasurable, hL⟩
  let F (v : D U (MendelPartition A)) (h : H) := skorokhodHorizonRestrict (hTU h).le v
  have h := tendsto_map_of_aeContinuousAt_agree F hConv (fun n => (hY n).aemeasurable)
    hW.aemeasurable ?_ ?_ ?_
  · exact h.tendsto
  · intro n w
    funext h
    apply External.RandomTrees.Skorokhod.ext
    intro t
    change Y n w h t = skorokhodHorizonRestrict (hTU h).le (X n w) t
    rw [skorokhodHorizonRestrict_apply]
    exact integerGridPath_apply_eq_on_overlap (mendelKingmanStep_pos (A := A) (p n))
      (hT h) hU _ t (liftSkorokhodTime (hTU h).le t) rfl
  · filter_upwards [R.ae_uncappedJumpHoldPath_apply_eq_on_overlap ⊥ id] with w hw
    funext h
    apply External.RandomTrees.Skorokhod.ext
    intro t
    change W w h t = skorokhodHorizonRestrict (hTU h).le (Z w) t
    rw [skorokhodHorizonRestrict_apply]
    exact hw (hT h) hU t (liftSkorokhodTime (hTU h).le t) rfl
  · have he (h : H) : ∀ᵐ w ∂R.jumpHoldLaw ⊥, ContinuousAt
        (fun s : Set.Icc (0 : ℝ) U => Z w s) ⟨T h, (hT h).le, (hTU h).le⟩ :=
      R.ae_continuousAt_uncappedJumpHoldPath ⊥ id hU _ (hT h)
    filter_upwards [ae_all_iff.mpr he] with w hw
    exact continuousAt_pi.mpr fun h =>
      continuousAt_skorokhodHorizonRestrict (hT h) (hTU h) (hw h)

theorem ae_tendsto_mendelQuenchedJoint_of_summable_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {U : ℝ} (hU : 0 < U) (hTU : ∀ h, T h < U)
    (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => mendelQuenchedJointGridPathLaw T hT (p n) (x n) (G n ω))
      atTop (𝓝 (mendelKingmanJointCompactLaw (A := A) T hT)) := by
  let : MeasurableSpace (D U (MendelPartition A)) := borel _
  let : BorelSpace (D U (MendelPartition A)) := ⟨rfl⟩
  filter_upwards [ae_tendsto_mendelQuenchedCompact_of_summable μ hU p hp x hx G hG hLaw]
    with ω hω
  exact tendsto_mendelQuenchedJoint_of_larger_horizon T hT hU hTU p x (fun n => G n ω) hω

end Rhone.Coalescent.PedigreeConditioning
