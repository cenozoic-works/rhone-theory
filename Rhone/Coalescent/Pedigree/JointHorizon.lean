/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.CompactAlmostSure
public import Rhone.MarkovChain.PathConvergence.HorizonPathConsistency
public import Rhone.MarkovChain.JumpProcesses.UncappedHorizonConsistency

/-! # Joint compact-horizon laws for quenched Mendelian samples -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A]
  [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  {H : Type*} [Countable H] (T : H → ℝ) (hT : ∀ h, 0 < T h)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem ae_tendsto_mendelQuenchedCompact_all_horizons_of_summable
    [∀ h, MeasurableSpace (D (T h) (MendelPartition A))]
    [∀ h, BorelSpace (D (T h) (MendelPartition A))]
    (p : ℕ → ℕ)
    (hp : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n))
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n))) :
    ∀ᵐ ω ∂μ, ∀ h : H,
      Tendsto (fun n => mendelQuenchedGridPathLaw (hT h) (p n) (x n) (G n ω)) atTop
        (𝓝 (mendelKingmanCompactLaw (A := A) (hT h))) :=
  ae_all_iff.mpr fun h =>
    ae_tendsto_mendelQuenchedCompact_of_summable μ (hT h) p hp x hx G hG hLaw

section Joint

variable [MeasurableSpace (∀ h, D (T h) (MendelPartition A))]
  [BorelSpace (∀ h, D (T h) (MendelPartition A))]

noncomputable def mendelQuenchedJointGridPathLaw (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m)) (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) :
    ProbabilityMeasure (∀ h, D (T h) (MendelPartition A)) := by
  let f (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) (h : H) :=
    integerGridPath (mendelKingmanStep A m) (hT h) (fun j => kerPartition (w j))
  letI := isProbabilityMeasure_mendelSamplePathLaw G 0 x
  refine ⟨(mendelSamplePathLaw G 0 x).map f, ?_⟩
  have hf : Measurable f := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact (measurable_integerGridPath_family T hT (mendelKingmanStep A m) id measurable_id).comp
      (measurable_kerPartitionTrace m)
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

noncomputable def mendelKingmanJointCompactLaw :
    ProbabilityMeasure (∀ h, D (T h) (MendelPartition A)) := by
  let R : RateChain (MendelPartition A) := partitionChain A
  let f (w : (ℕ → MendelPartition A) × (ℕ → ℝ)) (h : H) :=
    R.uncappedJumpHoldPath (hT h) id w
  refine ⟨(R.jumpHoldLaw ⊥).map f, ?_⟩
  have hf : Measurable f := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact R.measurable_uncappedJumpHoldPath_family T hT id
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

variable [∀ h, MeasurableSpace (D (T h) (MendelPartition A))]
  [∀ h, BorelSpace (D (T h) (MendelPartition A))]

theorem map_mendelQuenchedJointGridPathLaw_apply (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m))
    (G : ℕ → PedigreeLayer (MendelKingmanPop A m)) (h : H) :
    (mendelQuenchedJointGridPathLaw T hT m x G).map (fun w => w h) =
      mendelQuenchedGridPathLaw (hT h) m x G := by
  have hf : Measurable (fun (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) (h : H) =>
      integerGridPath (mendelKingmanStep A m) (hT h) (fun j => kerPartition (w j))) := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact (measurable_integerGridPath_family T hT (mendelKingmanStep A m) id measurable_id).comp
      (measurable_kerPartitionTrace m)
  apply Subtype.ext
  change ((mendelSamplePathLaw G 0 x).map _).map
      (fun w : ∀ j, D (T j) (MendelPartition A) => w h) =
    (mendelSamplePathLaw G 0 x).map _
  rw [Measure.map_map (continuous_apply h).measurable hf]
  rfl

theorem map_mendelKingmanJointCompactLaw_apply (h : H) :
    (mendelKingmanJointCompactLaw (A := A) T hT).map (fun w => w h) =
      mendelKingmanCompactLaw (A := A) (hT h) := by
  have hf : Measurable (fun w (h : H) => (partitionChain A).uncappedJumpHoldPath (hT h) id w) := by
    rw [BorelSpace.measurable_eq (α := ∀ h, D (T h) (MendelPartition A))]
    exact (partitionChain A).measurable_uncappedJumpHoldPath_family T hT id
  apply Subtype.ext
  change (((partitionChain A).jumpHoldLaw ⊥).map _).map
      (fun w : ∀ j, D (T j) (MendelPartition A) => w h) =
    ((partitionChain A).jumpHoldLaw ⊥).map _
  rw [Measure.map_map (continuous_apply h).measurable hf]
  rfl

end Joint

omit [SecondCountableTopology (MendelPartition A)] [MeasurableSpace (MendelPartition A)]
  [DiscreteMeasurableSpace (MendelPartition A)] [BorelSpace (MendelPartition A)] [Countable H] in
theorem mendel_grid_paths_agree_on_overlap (m : ℕ) (w : ℕ → MendelPartition A)
    (h j : H) (s : Set.Icc (0 : ℝ) (T h)) (t : Set.Icc (0 : ℝ) (T j))
    (heq : (s : ℝ) = (t : ℝ)) :
    integerGridPath (mendelKingmanStep A m) (hT h) w s =
      integerGridPath (mendelKingmanStep A m) (hT j) w t :=
  integerGridPath_apply_eq_on_overlap (mendelKingmanStep_pos m) (hT h) (hT j) w s t heq

omit [SecondCountableTopology (MendelPartition A)] [BorelSpace (MendelPartition A)] [Countable H] in
theorem ae_mendel_kingman_paths_agree_on_overlap :
    ∀ᵐ p ∂(partitionChain A).jumpHoldLaw ⊥, ∀ (h j : H)
      (s : Set.Icc (0 : ℝ) (T h)) (t : Set.Icc (0 : ℝ) (T j)), (s : ℝ) = (t : ℝ) →
      (partitionChain A).uncappedJumpHoldPath (hT h) id p s =
        (partitionChain A).uncappedJumpHoldPath (hT j) id p t :=
  ((partitionChain A).ae_uncappedJumpHoldPath_apply_eq_on_overlap ⊥ id).mono
    fun _ hp h j => hp (hT h) (hT j)

end Rhone.Coalescent.PedigreeConditioning
