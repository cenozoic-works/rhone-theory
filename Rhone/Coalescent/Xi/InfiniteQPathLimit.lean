/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePathFeller
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathContinuity

/-! # Xi path limits from converging finite generators -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Finset Rhone.MarkovChain
open Rhone.Coalescent.PartitionRateFamily
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem xiPrefixState_hasFDD_from (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (R : EInf) (n : ℕ) :
    ((xiPartitionFamily Ξ).chains n).HasFDD (transitionPrefix n R)
      (processLaw_from (xiPartitionFamily Ξ) R) (xiPrefixState Ξ n) := by
  let F := xiPartitionFamily Ξ
  let μ := processLaw_from F R
  have hF := processLaw_hasFDD_from F R n
  refine ⟨(xiPrefixState_hasFDD Ξ n).measurable, ?_⟩
  intro k t ht
  have hall : ∀ᵐ p ∂μ, ∀ i, regularizedProcess F (t i) p = p (t i) :=
    ae_all_iff.mpr fun i => regularizedProcess_ae_eq_from F R
      (xiPartitionFamily_coarsens Ξ) (t i)
  have he : (fun p i => xiPrefixState Ξ n (t i) p) =ᵐ[μ]
      (fun p i => transitionPrefix n (p (t i))) := by
    filter_upwards [hall] with p hp
    exact funext fun i => congrArg (transitionPrefix n) (hp i)
  rw [Measure.map_congr he]
  exact hF.map_fdd k t ht

variable [∀ n, MetricSpace (XiPrefixState n)]

private theorem map_processLaw_from_xiCompactPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (R : EInf) (n : ℕ) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (XiPrefixState n))] [BorelSpace (D T (XiPrefixState n))] :
    (processLaw_from (xiPartitionFamily Ξ) R).map (xiCompactPath Ξ n hT) =
      ((xiPartitionChain (α := Fin n) Ξ).jumpHoldLaw (transitionPrefix n R)).map
        ((xiPartitionChain (α := Fin n) Ξ).finiteJumpHoldPath
          (k := Fintype.card (XiPrefixState n) - 1) hT id) := by
  let Q := xiPartitionChain (α := Fin n) Ξ
  refine map_eq_of_skorokhodOrderedEvalMarginals hT.le (measurable_xiCompactPath Ξ n hT)
    (Q.measurable_finiteJumpHoldPath hT id)
    (Eventually.of_forall (xiCompactPath_mem_finiteMeshPaths Ξ n hT))
    (Eventually.of_forall fun _ => finiteArrivalPath_mem_finiteMeshPaths hT _ _) ?_
  intro k t ht
  let s (i : Fin k) : ℝ≥0 := ⟨(t i).val, (t i).property.1⟩
  have hs : Monotone s := fun _ _ h => ht.monotone h
  have hQ (a b : XiPrefixState n) (hne : a ≠ b) (h : Q.Q a b ≠ 0) : id a < id b := by
    have hle : a ≤ b := by
      by_contra hn
      exact h (xiPartitionChain_Q_zero_of_not_le Ξ a b hn)
    exact lt_of_le_of_ne hle hne
  have hk : Fintype.card (XiPrefixState n) ≤ (Fintype.card (XiPrefixState n) - 1) + 1 := by
    omega
  simp only [xiCompactPath_apply]
  exact ((xiPrefixState_hasFDD_from Ξ R n).map_fdd k s hs).trans
    (Q.map_finiteJumpHoldPath_eval_eq_fdd id hQ (transitionPrefix n R) hT hk t ht.monotone).symm

private abbrev XiSampleHorizonSpace (n : ℕ) := ∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)

private theorem map_processLaw_from_xiCompactPath_family (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (R : EInf) (n : ℕ) :
    let : MeasurableSpace (XiSampleHorizonSpace n) := borel _
    (processLaw_from (xiPartitionFamily Ξ) R).map
      (fun p h => xiCompactPath Ξ n (xiIntegerHorizon_pos h) p) =
      ((xiPartitionChain (α := Fin n) Ξ).jumpHoldLaw (transitionPrefix n R)).map
        (fun p h => (xiPartitionChain (α := Fin n) Ξ).finiteJumpHoldPath
          (k := Fintype.card (XiPrefixState n) - 1) (xiIntegerHorizon_pos h) id p) := by
  let : MeasurableSpace (XiSampleHorizonSpace n) := borel _
  let : ∀ h : ℕ, MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := fun _ => borel _
  let : ∀ h : ℕ, BorelSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := fun _ => ⟨rfl⟩
  let Q := xiPartitionChain (α := Fin n) Ξ
  let k := Fintype.card (XiPrefixState n) - 1
  let X (p : ℝ≥0 → EInf) (h : ℕ) := xiCompactPath Ξ n (xiIntegerHorizon_pos h) p
  let Y (p : (ℕ → XiPrefixState n) × (ℕ → ℝ)) (h : ℕ) :=
    Q.finiteJumpHoldPath (k := k) (xiIntegerHorizon_pos h) id p
  change (processLaw_from (xiPartitionFamily Ξ) R).map X = (Q.jumpHoldLaw _).map Y
  refine map_eq_of_horizonOverlap xiIntegerHorizon (fun h => (xiIntegerHorizon_pos h).le)
    xiIntegerHorizon_mono (fun h => measurable_xiCompactPath Ξ n (xiIntegerHorizon_pos h))
    (fun h => Q.measurable_finiteJumpHoldPath (xiIntegerHorizon_pos h) id)
    (fun p h => xiCompactPath_mem_finiteMeshPaths Ξ n (xiIntegerHorizon_pos h) p)
    (fun _ h => finiteArrivalPath_mem_finiteMeshPaths (xiIntegerHorizon_pos h) _ _) ?_ ?_ ?_
  · refine Eventually.of_forall fun p i j t u he => ?_
    have hEq : (⟨t.val, t.property.1⟩ : ℝ≥0) = ⟨u.val, u.property.1⟩ := Subtype.ext he
    simp only [X, xiCompactPath_apply, hEq]
  · exact (Q.ae_finiteJumpHoldPath_apply_eq_on_overlap (transitionPrefix n R) id).mono
      fun _ hp i j t u he => hp k (xiIntegerHorizon_pos i) (xiIntegerHorizon_pos j) t u he
  · exact fun h => map_processLaw_from_xiCompactPath Ξ R n (xiIntegerHorizon_pos h)

private theorem measurable_xiCompactPath_family (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) :
    let : MeasurableSpace (XiSampleHorizonSpace n) := borel _
    Measurable (fun p h => xiCompactPath Ξ n (xiIntegerHorizon_pos h) p) := by
  apply measurable_pi_of_mem_finiteMeshPaths xiIntegerHorizon
  · intro h
    let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
    let : BorelSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := ⟨rfl⟩
    exact measurable_xiCompactPath Ξ n (xiIntegerHorizon_pos h)
  · exact fun p h => xiCompactPath_mem_finiteMeshPaths Ξ n (xiIntegerHorizon_pos h) p

private theorem tendsto_xiCompactPath_family (Ξ : ℕ → Measure RankedMass)
    [∀ m, IsFiniteMeasure (Ξ m)] (Ξ₀ : Measure RankedMass) [IsFiniteMeasure Ξ₀]
    (R : ℕ → EInf) (R₀ : EInf) (hR : Tendsto R atTop (𝓝 R₀))
    (n : ℕ)
    (hQ : Tendsto (fun m => (xiPartitionChain (α := Fin n) (Ξ m)).Q) atTop
      (𝓝 (xiPartitionChain (α := Fin n) Ξ₀).Q)) :
    let : MeasurableSpace (XiSampleHorizonSpace n) := borel _
    let : BorelSpace (XiSampleHorizonSpace n) := ⟨rfl⟩
    TendstoInDistribution
      (fun m p h => xiCompactPath (Ξ m) n (xiIntegerHorizon_pos h) p) atTop
      (fun p h => xiCompactPath Ξ₀ n (xiIntegerHorizon_pos h) p)
      (fun m => processLaw_from (xiPartitionFamily (Ξ m)) (R m))
      (processLaw_from (xiPartitionFamily Ξ₀) R₀) := by
  let W := XiSampleHorizonSpace n
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let μ (m : ℕ) := processLaw_from (xiPartitionFamily (Ξ m)) (R m)
  let ν := processLaw_from (xiPartitionFamily Ξ₀) R₀
  let X (m : ℕ) (p : ℝ≥0 → EInf) : W := fun h =>
    xiCompactPath (Ξ m) n (xiIntegerHorizon_pos h) p
  let Z (p : ℝ≥0 → EInf) : W := fun h => xiCompactPath Ξ₀ n (xiIntegerHorizon_pos h) p
  let Q (m : ℕ) := xiPartitionChain (α := Fin n) (Ξ m)
  let Q₀ := xiPartitionChain (α := Fin n) Ξ₀
  let k := Fintype.card (XiPrefixState n) - 1
  let x := transitionPrefix n R₀
  let Y (C : RateChain (XiPrefixState n)) (p : (ℕ → XiPrefixState n) × (ℕ → ℝ)) : W :=
    fun h => C.finiteJumpHoldPath (k := k) (xiIntegerHorizon_pos h) id p
  have hlimit := (tendstoInDistribution_finiteJumpHoldPath_family (k := k)
    xiIntegerHorizon xiIntegerHorizon_pos (C := Q) (R := Q₀) hQ x id).tendsto
  have hY : (⟨(Q₀.jumpHoldLaw x).map (Y Q₀), inferInstance⟩ : ProbabilityMeasure W) =
      ⟨ν.map Z, inferInstance⟩ :=
    Subtype.ext (map_processLaw_from_xiCompactPath_family Ξ₀ R₀ n).symm
  rw [hY] at hlimit
  refine ⟨fun m => (measurable_xiCompactPath_family (Ξ m) n).aemeasurable,
    (measurable_xiCompactPath_family Ξ₀ n).aemeasurable, ?_⟩
  apply hlimit.congr'
  filter_upwards [hR (Metric.ball_mem_nhds R₀ (show 0 < (1 / 2 : ℝ) ^ n by positivity))]
    with m hm
  apply Subtype.ext
  have hx : transitionPrefix n (R m) = x :=
    congrArg Rhone.Coalescent.finitePartitionOfSetoid
      (restrictInf_eq_of_dist_lt (Metric.mem_ball.mp hm))
  have he := map_processLaw_from_xiCompactPath_family (Ξ m) (R m) n
  rw [hx] at he
  exact he.symm

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem tendsto_xiPathProbabilityMeasure_of_Q (Ξ : ℕ → Measure RankedMass)
    [∀ m, IsFiniteMeasure (Ξ m)] (Ξ₀ : Measure RankedMass) [IsFiniteMeasure Ξ₀]
    (R : ℕ → EInf) (R₀ : EInf) (hR : Tendsto R atTop (𝓝 R₀))
    (hQ : ∀ n, Tendsto (fun m => (xiPartitionChain (α := Fin n) (Ξ m)).Q) atTop
      (𝓝 (xiPartitionChain (α := Fin n) Ξ₀).Q)) :
    Tendsto (fun m => xiPathProbabilityMeasure (Ξ m) (R m)) atTop
      (𝓝 (xiPathProbabilityMeasure Ξ₀ R₀)) := by
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let f := observeInfinitePartitionPathFamily ∘ globalPartitionRestrictions
  have hInd : IsInducing f := isInducing_observeInfinitePartitionPathFamily.comp
    isEmbedding_globalPartitionRestrictions.isInducing
  have hf : Continuous f := hInd.continuous
  let B (i : ℕ × ℕ) := D (xiIntegerHorizon i.2) (XiPrefixState i.1)
  let : ∀ i, MeasurableSpace (B i) := fun _ => borel _
  let : ∀ i, BorelSpace (B i) := fun _ => ⟨rfl⟩
  let P (i : ℕ × ℕ) := ↥(finiteMeshPaths (xiIntegerHorizon i.2) (XiPrefixState i.1))
  let : ∀ i, MeasurableSpace (P i) := fun i => (borel (B i)).comap Subtype.val
  let : ∀ i, BorelSpace (P i) := fun _ => ⟨borel_comap.symm⟩
  let : ∀ i, TopologicalSpace.SeparableSpace (P i) :=
    fun i => (isSeparable_finiteMeshPaths (xiIntegerHorizon i.2)).separableSpace
  let : ∀ i, SecondCountableTopology (P i) := fun _ => UniformSpace.secondCountable_of_separable _
  let W := ∀ i, P i
  let : MeasurableSpace W := inferInstanceAs (MeasurableSpace (∀ i, P i))
  let : BorelSpace W := inferInstanceAs (BorelSpace (∀ i, P i))
  let g (w : W) : XiPathSpace := fun i => (w i).val
  have hg : Continuous g := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let Z (p : ℝ≥0 → EInf) : W := fun i =>
    ⟨xiPathFamily Ξ₀ p i, xiCompactPath_mem_finiteMeshPaths Ξ₀ i.1
      (xiIntegerHorizon_pos i.2) p⟩
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    (measurable_xiCompactPath Ξ₀ i.1 (xiIntegerHorizon_pos i.2)).subtype_mk
  let ν : ProbabilityMeasure W := ⟨(processLaw_from (xiPartitionFamily Ξ₀) R₀).map Z, inferInstance⟩
  let μ (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] (x : EInf) :=
    xiPathProbabilityMeasure Ψ x
  have hmap (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] (x : EInf) :
      (((μ Ψ x : ProbabilityMeasure GlobalPartitionPath) : Measure GlobalPartitionPath).map f) =
        (processLaw_from (xiPartitionFamily Ψ) x).map (xiPathFamily Ψ) := by
    change ((processLaw_from (xiPartitionFamily Ψ) x).map (xiGlobalPartitionPath Ψ)).map f = _
    rw [Measure.map_map hf.measurable (measurable_xiGlobalPartitionPath Ψ)]
    congr 1
    funext p i
    change observeInfinitePartitionPathFamily
      (globalPartitionRestrictions (xiGlobalPartitionPath Ψ p)) i = xiPathFamily Ψ p i
    rw [globalPartitionRestrictions_xiGlobalPartitionPath]
    exact partitionPrefixPath_xiInfinitePartitionPath Ψ (xiIntegerHorizon_pos i.2) p i.1
  have hν : ν.map g = (μ Ξ₀ R₀).map f := by
    apply Subtype.ext
    change ((processLaw_from (xiPartitionFamily Ξ₀) R₀).map Z).map g =
      ((μ Ξ₀ R₀ : ProbabilityMeasure GlobalPartitionPath) : Measure GlobalPartitionPath).map f
    rw [hmap, Measure.map_map hg.measurable hZ]
    rfl
  have hObs : Tendsto (fun m => (μ (Ξ m) (R m)).map f) atTop (𝓝 ((μ Ξ₀ R₀).map f)) := by
    rw [← hν]
    apply tendsto_probabilityMeasure_of_finite_projections hg ν
    intro I
    let Y := ∀ i : I, D (xiIntegerHorizon i.val.2) (XiPrefixState i.val.1)
    let : MeasurableSpace Y := borel _
    let : BorelSpace Y := ⟨rfl⟩
    let K := I.sup Prod.fst
    have hI (i : I) : i.val.1 ≤ K := Finset.le_sup i.property
    let A := XiSampleHorizonSpace K
    let : MeasurableSpace A := borel _
    let : BorelSpace A := ⟨rfl⟩
    let F (w : A) : Y := fun i => skorokhodStateMap
      (continuous_of_discreteTopology : Continuous (restrictAlong (Fin.castLE (hI i)))) (w i.val.2)
    have hF : Continuous F := continuous_pi fun i =>
      (continuous_skorokhodStateMap_finite (xiIntegerHorizon_pos i.val.2).le
        (restrictAlong (Fin.castLE (hI i)))).comp (continuous_apply i.val.2)
    let X (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] (p : ℝ≥0 → EInf) : A :=
      fun h => xiCompactPath Ψ K (xiIntegerHorizon_pos h) p
    let proj : XiPathSpace → Y := I.restrict
    have hπ : Measurable proj := I.continuous_restrict.measurable
    have he (Ψ : Measure RankedMass) [IsFiniteMeasure Ψ] (x : EInf) :
        ((μ Ψ x).map f).map proj =
          ⟨(processLaw_from (xiPartitionFamily Ψ) x).map (F ∘ X Ψ), inferInstance⟩ := by
      apply Subtype.ext
      change (((μ Ψ x : ProbabilityMeasure GlobalPartitionPath) : Measure GlobalPartitionPath).map
        f).map proj = (processLaw_from (xiPartitionFamily Ψ) x).map (F ∘ X Ψ)
      rw [hmap, Measure.map_map hπ (measurable_xiPathFamily Ψ)]
      congr 1
      funext p i
      apply Rhone.MarkovChain.External.RandomTrees.Skorokhod.ext
      intro t
      exact (xiPathFamily_restrict_overlap Ψ p (hI i) t t rfl).symm
    change Tendsto (fun m => ((μ (Ξ m) (R m)).map f).map proj) atTop (𝓝 ((ν.map g).map proj))
    rw [hν, he]
    exact (((tendsto_xiCompactPath_family Ξ Ξ₀ R R₀ hR K (hQ K)).continuous_comp hF).tendsto).congr
      (fun m => (he (Ξ m) (R m)).symm)
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have hOpen : IsOpen[(inferInstance : TopologicalSpace XiPathSpace).induced f] U :=
    hInd.eq_induced ▸ hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hOpen
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hObs hV
  simpa only [ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable hV.measurableSet] using hm

end Rhone.Coalescent.ExchangeablePartition
