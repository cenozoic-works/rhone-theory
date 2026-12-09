/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePathKernel
public import Rhone.Coalescent.Xi.InfiniteSkorokhodConvergence

/-! # Weak continuity of the Xi path kernel at the initial partition -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Topology Finset Rhone.MarkovChain
open Rhone.Coalescent.PartitionRateFamily
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

private theorem xiPrefixState_hasFDD_from (R : EInf) (n : ℕ) :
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

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem map_processLaw_from_xiCompactPath_eq {R S : EInf} {n : ℕ}
    (hRS : transitionPrefix n R = transitionPrefix n S) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (XiPrefixState n))] [BorelSpace (D T (XiPrefixState n))] :
    (processLaw_from (xiPartitionFamily Ξ) R).map (xiCompactPath Ξ n hT) =
      (processLaw_from (xiPartitionFamily Ξ) S).map (xiCompactPath Ξ n hT) := by
  refine map_eq_of_skorokhodOrderedEvalMarginals hT.le (measurable_xiCompactPath Ξ n hT)
    (measurable_xiCompactPath Ξ n hT)
    (Eventually.of_forall (xiCompactPath_mem_finiteMeshPaths Ξ n hT))
    (Eventually.of_forall (xiCompactPath_mem_finiteMeshPaths Ξ n hT)) ?_
  intro k t ht
  let s (i : Fin k) : ℝ≥0 := ⟨(t i).val, (t i).property.1⟩
  have hs : Monotone s := fun _ _ h => ht.monotone h
  simp only [xiCompactPath_apply]
  exact ((xiPrefixState_hasFDD_from Ξ R n).map_fdd k s hs).trans
    (hRS ▸ (xiPrefixState_hasFDD_from Ξ S n).map_fdd k s hs).symm

private abbrev XiMeshCoordinate (i : ℕ × ℕ) :=
  ↥(finiteMeshPaths (xiIntegerHorizon i.2) (XiPrefixState i.1))

@[instance_reducible]
private noncomputable def xiMeshCoordinateMeasurable (i : ℕ × ℕ) :
    MeasurableSpace (XiMeshCoordinate i) :=
  (borel (D (xiIntegerHorizon i.2) (XiPrefixState i.1))).comap Subtype.val

attribute [local instance] xiMeshCoordinateMeasurable

private theorem xiMeshCoordinateBorel (i : ℕ × ℕ) : BorelSpace (XiMeshCoordinate i) :=
  ⟨borel_comap.symm⟩

attribute [local instance] xiMeshCoordinateBorel

private noncomputable def xiMeshFamily (p : ℝ≥0 → EInf) (i : ℕ × ℕ) : XiMeshCoordinate i :=
  ⟨xiPathFamily Ξ p i, xiCompactPath_mem_finiteMeshPaths Ξ i.1
    (xiIntegerHorizon_pos i.2) p⟩

private theorem measurable_xiMeshFamily : Measurable (xiMeshFamily Ξ) :=
  measurable_pi_iff.2 fun i => by
    let : MeasurableSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := borel _
    let : BorelSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := ⟨rfl⟩
    exact (measurable_xiCompactPath Ξ i.1 (xiIntegerHorizon_pos i.2)).subtype_mk

private theorem map_processLaw_from_xiMeshFamily_restrict_eq {R S : EInf}
    (I : Finset (ℕ × ℕ)) (hRS : transitionPrefix (I.sup Prod.fst) R =
      transitionPrefix (I.sup Prod.fst) S) :
    (processLaw_from (xiPartitionFamily Ξ) R).map (I.restrict ∘ xiMeshFamily Ξ) =
      (processLaw_from (xiPartitionFamily Ξ) S).map (I.restrict ∘ xiMeshFamily Ξ) := by
  classical
  let f := I.restrict ∘ xiMeshFamily Ξ
  let μ := processLaw_from (xiPartitionFamily Ξ) R
  let ν := processLaw_from (xiPartitionFamily Ξ) S
  let n := I.sup Prod.fst
  let h := I.sup Prod.snd
  let B := D (xiIntegerHorizon h) (XiPrefixState n)
  let : MeasurableSpace B := borel _
  let : BorelSpace B := ⟨rfl⟩
  let g : (ℝ≥0 → EInf) → B := xiCompactPath Ξ n (xiIntegerHorizon_pos h)
  have hg : Measurable g := measurable_xiCompactPath Ξ n (xiIntegerHorizon_pos h)
  have hf : Measurable f := (Finset.measurable_restrict I).comp (measurable_xiMeshFamily Ξ)
  let C : Set (Set (∀ i : I, XiMeshCoordinate i.val)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun i => {a : Set (XiMeshCoordinate i.val) | MeasurableSet a}
  change μ.map f = ν.map f
  refine ext_of_generate_finite C generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    have ha' (i : I) : MeasurableSet (a i) := ha i (Set.mem_univ i)
    have hBox : MeasurableSet (Set.pi Set.univ a) := MeasurableSet.univ_pi ha'
    have hRead (i : I) :
        ∃ c : Set (SkorokhodEvalIndex (xiIntegerHorizon i.val.2) → XiPrefixState i.val.1),
          MeasurableSet c ∧ ∀ p : XiMeshCoordinate i.val,
            skorokhodEvalCoordinates (xiIntegerHorizon_pos i.val.2).le p.val ∈ c ↔ p ∈ a i := by
      let : MeasurableSpace (D (xiIntegerHorizon i.val.2) (XiPrefixState i.val.1)) := borel _
      let : BorelSpace (D (xiIntegerHorizon i.val.2) (XiPrefixState i.val.1)) := ⟨rfl⟩
      obtain ⟨b, hb, hab⟩ := ha' i
      obtain ⟨c, hc, he⟩ := exists_skorokhodEval_measurableSet
        (xiIntegerHorizon_pos i.val.2).le hb
      exact ⟨c, hc, fun p => (he p.val p.property).trans (by rw [← hab]; rfl)⟩
    choose c hc he using hRead
    let read (p : B) (i : I) (q : SkorokhodEvalIndex (xiIntegerHorizon i.val.2)) :
        XiPrefixState i.val.1 :=
      restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.fst) i.property))
        (p (xiLiftHorizonTime (Finset.le_sup (f := Prod.snd) i.property)
          (skorokhodEvalTime (xiIntegerHorizon_pos i.val.2).le q)))
    have hm (i : I) : Measurable (fun p => read p i) := by
      apply Measurable.of_eval
      intro q
      let t : Set.Icc (0 : ℝ) (xiIntegerHorizon h) :=
        xiLiftHorizonTime (Finset.le_sup (f := Prod.snd) i.property)
          (skorokhodEvalTime (xiIntegerHorizon_pos i.val.2).le q)
      have hr : Measurable (restrictAlong (Fin.castLE (Finset.le_sup (f := Prod.fst)
          i.property)) : XiPrefixState n → XiPrefixState i.val.1) := Measurable.of_discrete
      exact hr.comp (measurable_skorokhod_eval_finite (S := XiPrefixState n) t)
    let U : Set B := ⋂ i : I, (fun p => read p i) ⁻¹' c i
    have hU : MeasurableSet U := MeasurableSet.iInter fun i => hm i (hc i)
    have hpre : f ⁻¹' Set.pi Set.univ a = g ⁻¹' U := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, U, Set.mem_iInter]
      apply forall_congr'
      intro i
      have hj : read (g p) i =
          skorokhodEvalCoordinates (xiIntegerHorizon_pos i.val.2).le (f p i).val := by
        funext q
        exact xiPathFamily_restrict_overlap Ξ p (Finset.le_sup i.property) _ _ rfl
      rw [hj, he]
    rw [Measure.map_apply hf hBox, Measure.map_apply hf hBox, hpre,
      ← Measure.map_apply hg hU, ← Measure.map_apply hg hU]
    exact congrArg (fun m : Measure B => m U)
      (map_processLaw_from_xiCompactPath_eq Ξ hRS (xiIntegerHorizon_pos h))
  · rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hf MeasurableSet.univ]
    simp

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def xiPathProbabilityMeasure (R : EInf) :
    ProbabilityMeasure GlobalPartitionPath :=
  ⟨(xiPathKernel Ξ) R, inferInstance⟩

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem continuous_xiPathProbabilityMeasure :
    Continuous (xiPathProbabilityMeasure Ξ) := by
  apply continuous_iff_seqContinuous.mpr
  intro u R hu
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let f := observeInfinitePartitionPathFamily ∘ globalPartitionRestrictions
  have hInd : IsInducing f := isInducing_observeInfinitePartitionPathFamily.comp
    isEmbedding_globalPartitionRestrictions.isInducing
  have hf : Continuous f := hInd.continuous
  let P (i : ℕ × ℕ) := XiMeshCoordinate i
  let : ∀ i, TopologicalSpace.SeparableSpace (P i) :=
    fun i => (isSeparable_finiteMeshPaths (xiIntegerHorizon i.2)).separableSpace
  let : ∀ i, SecondCountableTopology (P i) := fun _ => UniformSpace.secondCountable_of_separable _
  let incl (p : ∀ i, P i) : XiPathSpace := fun i => (p i).val
  have hincl : Continuous incl := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  let ν (S : EInf) : ProbabilityMeasure (∀ i, P i) :=
    ⟨(processLaw_from (xiPartitionFamily Ξ) S).map (xiMeshFamily Ξ), inferInstance⟩
  let μ := xiPathProbabilityMeasure Ξ
  have he (S : EInf) : (μ S).map f = (ν S).map incl := by
    apply Subtype.ext
    let M := processLaw_from (xiPartitionFamily Ξ) S
    change (M.map (xiGlobalPartitionPath Ξ)).map f = (M.map (xiMeshFamily Ξ)).map incl
    rw [Measure.map_map hf.measurable (measurable_xiGlobalPartitionPath Ξ),
      Measure.map_map hincl.measurable (measurable_xiMeshFamily Ξ)]
    congr 1
    funext p i
    change observeInfinitePartitionPathFamily
      (globalPartitionRestrictions (xiGlobalPartitionPath Ξ p)) i = xiPathFamily Ξ p i
    rw [globalPartitionRestrictions_xiGlobalPartitionPath]
    exact partitionPrefixPath_xiInfinitePartitionPath Ξ (xiIntegerHorizon_pos i.2) p i.1
  have hObs : Tendsto (fun k => (μ (u k)).map f) atTop (𝓝 ((μ R).map f)) := by
    simp_rw [he]
    apply tendsto_probabilityMeasure_of_finite_projections hincl (ν R)
    intro I
    let A := ∀ i : I, D (xiIntegerHorizon i.val.2) (XiPrefixState i.val.1)
    let : MeasurableSpace A := borel _
    let : BorelSpace A := ⟨rfl⟩
    let g (p : ∀ i : I, P i.val) : A := fun i => (p i).val
    have hg : Continuous g := continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i)
    let proj : XiPathSpace → A := I.restrict
    have hproj : Measurable proj := I.continuous_restrict.measurable
    have hi (S : EInf) : ((ν S).map incl).map proj =
        ⟨((processLaw_from (xiPartitionFamily Ξ) S).map
          (I.restrict ∘ xiMeshFamily Ξ)).map g, inferInstance⟩ := by
      apply Subtype.ext
      let M := processLaw_from (xiPartitionFamily Ξ) S
      change ((M.map (xiMeshFamily Ξ)).map incl).map proj =
        (M.map (I.restrict ∘ xiMeshFamily Ξ)).map g
      have hm : Measurable (I.restrict : (∀ i, P i) → ∀ i : I, P i.val) :=
        Finset.measurable_restrict I
      have hZ := measurable_xiMeshFamily Ξ
      rw [Measure.map_map hproj hincl.measurable,
        Measure.map_map (hproj.comp hincl.measurable) hZ,
        Measure.map_map hg.measurable (hm.comp hZ)]
      rfl
    apply tendsto_const_nhds.congr'
    let n := I.sup Prod.fst
    have hball : ∀ᶠ k in atTop, u k ∈ Metric.ball R ((1 / 2 : ℝ) ^ n) :=
      hu (Metric.ball_mem_nhds R (by positivity))
    filter_upwards [hball] with k hk
    have hprefix : transitionPrefix n (u k) = transitionPrefix n R :=
      congrArg Rhone.Coalescent.finitePartitionOfSetoid
        (restrictInf_eq_of_dist_lt (Metric.mem_ball.mp hk))
    rw [hi, hi]
    apply Subtype.ext
    exact congrArg (Measure.map g)
      (map_processLaw_from_xiMeshFamily_restrict_eq Ξ I hprefix).symm
  change Tendsto (fun k => μ (u k)) atTop (𝓝 (μ R))
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  have hOpen : IsOpen[(inferInstance : TopologicalSpace XiPathSpace).induced f] U :=
    hInd.eq_induced ▸ hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hOpen
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hObs hV
  simpa only [ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable hV.measurableSet] using hm

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem continuous_integral_xiPathKernel
    (g : BoundedContinuousFunction GlobalPartitionPath ℝ) :
    Continuous (fun R : EInf => ∫ p, g p ∂(xiPathKernel Ξ) R) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
    (continuous_xiPathProbabilityMeasure Ξ)

end Rhone.Coalescent.ExchangeablePartition
