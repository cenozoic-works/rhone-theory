/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.InfiniteSkorokhodConvergence
public import Rhone.Coalescent.Xi.PaintingTruncation
public import Rhone.Coalescent.Xi.PoissonCadlagClock
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLimit

/-! # Path limits of truncated Xi painting -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Finset MeasureTheory Rhone.MarkovChain Set Topology
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem tendstoInDistribution_xiPaintingTruncation_finitePath
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    let : MeasurableSpace (∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
    let : BorelSpace (∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)) := ⟨rfl⟩
    TendstoInDistribution
      (fun m p h => xiCompactPath (xiPaintingTruncation Ξ (xiPaintingThreshold m)) n
        (xiIntegerHorizon_pos h) p) atTop
      (fun p h => xiCompactPath Ξ n (xiIntegerHorizon_pos h) p)
      (fun m => xiProcessLaw (xiPaintingTruncation Ξ (xiPaintingThreshold m)))
      (xiProcessLaw Ξ) := by
  let W := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let R (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] := xiPartitionChain (α := Fin n) Ψ
  let f (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] (p : ℝ≥0 → EInf) : W :=
    fun h => xiCompactPath Ψ n (xiIntegerHorizon_pos h) p
  have hf (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] : Measurable (f Ψ) := by
    apply measurable_pi_of_mem_finiteMeshPaths xiIntegerHorizon
    · intro h
      let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
      let : BorelSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := ⟨rfl⟩
      exact measurable_xiCompactPath Ψ n (xiIntegerHorizon_pos h)
    · intro p h
      exact xiCompactPath_mem_finiteMeshPaths Ψ n (xiIntegerHorizon_pos h) p
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  have hmap (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] :
      (xiProcessLaw Ψ).map (f Ψ) = ((R Ψ).jumpHoldLaw ⊥).map
        (fun p h => (R Ψ).finiteJumpHoldPath (k := Fintype.card (XiPrefixState n) - 1)
          (xiIntegerHorizon_pos h) id p) := by
    have h := map_xiJointPathLaw_sample Ψ n
    have he : Measurable (fun (p : XiPathSpace) h => p (n,h)) :=
      (continuous_pi fun h => continuous_apply (n,h)).measurable
    change ((xiProcessLaw Ψ).map (xiPathFamily Ψ)).map _ = _ at h
    rw [Measure.map_map he (measurable_xiPathFamily Ψ)] at h
    exact h
  let Ψ (m : ℕ) := xiPaintingTruncation Ξ (xiPaintingThreshold m)
  let _ (m : ℕ) : IsFiniteMeasure (Ψ m) := by dsimp [Ψ]; infer_instance
  have hz (y : XiPrefixState n) (hy : (R Ξ).rate y = 0) :
      ∀ᶠ m in atTop, (R (Ψ m)).rate y = 0 :=
    Eventually.of_forall fun m => le_antisymm
      ((xiPaintingTruncation_rate_le Ξ (xiPaintingThreshold m) y).trans_eq hy)
      ((R (Ψ m)).rate_nonneg y)
  have hlim := (tendstoInDistribution_finiteJumpHoldPath_family_of_rate_zero
    (k := Fintype.card (XiPrefixState n) - 1) xiIntegerHorizon xiIntegerHorizon_pos
    (C := fun m => R (Ψ m)) (R := R Ξ) (tendsto_xiPaintingTruncation_Q Ξ)
    hz ⊥ id).tendsto
  refine ⟨fun m => (hf (Ψ m)).aemeasurable, (hf Ξ).aemeasurable, ?_⟩
  have htarget : (⟨(xiProcessLaw Ξ).map (f Ξ), inferInstance⟩ : ProbabilityMeasure W) =
      ⟨((R Ξ).jumpHoldLaw ⊥).map
        (fun p h => (R Ξ).finiteJumpHoldPath (k := Fintype.card (XiPrefixState n) - 1)
          (xiIntegerHorizon_pos h) id p), inferInstance⟩ := Subtype.ext (hmap Ξ)
  rw [← htarget] at hlim
  exact hlim.congr fun m => Subtype.ext (hmap (Ψ m)).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem tendsto_xiPaintingTruncation_path
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
    let ν : ProbabilityMeasure XiInfinitePathSpace :=
      ⟨xiInfinitePartitionPathLaw Ξ, isProbabilityMeasure_xiInfinitePartitionPathLaw Ξ⟩
    Tendsto (β := ProbabilityMeasure XiInfinitePathSpace)
      (fun m => ⟨xiInfinitePartitionPathLaw (xiPaintingTruncation Ξ (xiPaintingThreshold m)),
        isProbabilityMeasure_xiInfinitePartitionPathLaw _⟩) atTop (𝓝 ν) := by
  classical
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  apply tendsto_infinitePartitionPathLaw_of_finite_projections Ξ
  intro I
  let Y := ∀ i : I, D (xiIntegerHorizon i.1.2) (XiPrefixState i.1.1)
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let K := I.sup Prod.fst
  have hI (i : I) : i.1.1 ≤ K := Finset.le_sup i.2
  let W := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState K)
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let F (w : W) : Y := fun i => skorokhodStateMap
    (continuous_of_discreteTopology : Continuous (restrictAlong (Fin.castLE (hI i)))) (w i.1.2)
  have hF : Continuous F := continuous_pi fun i =>
    (continuous_skorokhodStateMap_finite (xiIntegerHorizon_pos i.1.2).le
      (restrictAlong (Fin.castLE (hI i)))).comp (continuous_apply i.1.2)
  let f (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] (p : ℝ≥0 → EInf) : W :=
    fun h => xiCompactPath Ψ K (xiIntegerHorizon_pos h) p
  have hπ : Measurable (I.restrict : XiPathSpace → Y) :=
    I.continuous_restrict.measurable
  have hmap (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] :
      (xiJointPathLaw Ψ).map I.restrict = (xiProcessLaw Ψ).map (F ∘ f Ψ) := by
    change ((xiProcessLaw Ψ).map (xiPathFamily Ψ)).map I.restrict = _
    rw [Measure.map_map hπ (measurable_xiPathFamily Ψ)]
    congr 1
    funext p i
    apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
    intro t
    exact (xiPathFamily_restrict_overlap Ψ p (hI i) t t rfl).symm
  have hFull (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] :
      (xiInfinitePartitionPathLaw Ψ).map (I.restrict ∘ observeInfinitePartitionPathFamily) =
        (xiProcessLaw Ψ).map (F ∘ f Ψ) := by
    rw [← Measure.map_map hπ continuous_observeInfinitePartitionPathFamily.measurable,
      map_xiInfinitePartitionPathLaw_observe Ψ, hmap Ψ]
  have hlim :=
    ((tendstoInDistribution_xiPaintingTruncation_finitePath Ξ K).continuous_comp hF).tendsto
  let ν : ProbabilityMeasure XiPathSpace := ⟨xiJointPathLaw Ξ,
    isProbabilityMeasure_xiJointPathLaw Ξ⟩
  have htarget :
      (⟨(xiProcessLaw Ξ).map (F ∘ f Ξ), inferInstance⟩ : ProbabilityMeasure Y) =
        ν.map (I.restrict : XiPathSpace → Y) := by
    apply Subtype.ext
    exact (hmap Ξ).symm
  rw [htarget] at hlim
  apply hlim.congr
  intro m
  apply Subtype.ext
  exact (hFull _).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiRetainedPoissonPaintingPathLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (δ : ℝ≥0∞) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    Measure XiInfinitePathSpace := by
  classical
  let : MeasurableSpace XiInfinitePathSpace := borel _
  let Ψ := xiRetainedPaintbox Ξ δ
  let r := xiPaintboxEventRate Ψ
  exact if xiEventIntensityMeasure Ψ univ = 0 then
      xiInfinitePartitionPathLaw (0 : Measure RankedMass)
    else ((poissonCommonClockLaw r).prod (xiGenerationColourStream Ψ r⁻¹)).map
      (xiCadlagPoissonPaintboxPathFamily Ψ)

omit [∀ n, MetricSpace (XiPrefixState n)] in
private theorem xiInfinitePartitionPathLaw_eq_of_measure_eq (Ξ Ψ : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ψ] (h : Ξ = Ψ) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    xiInfinitePartitionPathLaw Ξ = xiInfinitePartitionPathLaw Ψ := by
  subst Ψ
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiRetainedPoissonPaintingPathLaw_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    xiRetainedPoissonPaintingPathLaw Ξ δ = xiInfinitePartitionPathLaw (xiRetainedPaintbox Ξ δ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  classical
  unfold xiRetainedPoissonPaintingPathLaw
  dsimp only
  split_ifs with h
  · exact xiInfinitePartitionPathLaw_eq_of_measure_eq _ _
      (xiMeasure_eq_zero_of_eventIntensity_eq_zero _ h).symm
  · exact xiCadlagPoissonPaintboxPathFamily_law _ h
      (xiRetainedPaintbox_eventIntensity_ne_top Ξ hδ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiRetainedPoissonPaintingPathLaw_probability (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    IsProbabilityMeasure (xiRetainedPoissonPaintingPathLaw Ξ δ) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  rw [xiRetainedPoissonPaintingPathLaw_eq Ξ hδ]
  exact isProbabilityMeasure_xiInfinitePartitionPathLaw _

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem tendsto_xiRetainedPoissonPaintingPathLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hz : Ξ {p | paintboxCollisionMass p = 0} = 0) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    let : BorelSpace XiInfinitePathSpace := ⟨rfl⟩
    let ν : ProbabilityMeasure XiInfinitePathSpace :=
      ⟨xiInfinitePartitionPathLaw Ξ, isProbabilityMeasure_xiInfinitePartitionPathLaw Ξ⟩
    Tendsto (β := ProbabilityMeasure XiInfinitePathSpace)
      (fun m => ⟨xiRetainedPoissonPaintingPathLaw Ξ (xiPaintingThreshold m),
        xiRetainedPoissonPaintingPathLaw_probability Ξ (xiPaintingThreshold_pos m)⟩)
      atTop (𝓝 ν) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  have hzero : xiKingmanComponent Ξ = 0 := Measure.restrict_eq_zero.mpr hz
  apply (tendsto_xiPaintingTruncation_path Ξ).congr
  intro m
  apply Subtype.ext
  have hp := xiPaintingThreshold_pos m
  have hs : xiPaintingTruncation Ξ (xiPaintingThreshold m) =
      xiRetainedPaintbox Ξ (xiPaintingThreshold m) := by
    rw [xiPaintingTruncation_split Ξ hp, hzero, add_zero]
  exact (xiInfinitePartitionPathLaw_eq_of_measure_eq _ _ hs).trans
    (xiRetainedPoissonPaintingPathLaw_eq Ξ hp).symm

end Rhone.Coalescent.ExchangeablePartition
