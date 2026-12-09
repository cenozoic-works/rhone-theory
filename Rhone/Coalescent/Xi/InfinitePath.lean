/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfiniteCoalescent
public import Rhone.MarkovChain.JumpProcesses.FiniteMonotonePath
public import Rhone.MarkovChain.PathConvergence.HorizonPathConsistency
public import Rhone.MarkovChain.PathConvergence.JointHorizonLawDetermination
public import Rhone.MarkovChain.JumpProcesses.CompactPathFDD
public import Rhone.MarkovChain.PathConvergence.SkorokhodStateMap

/-! # Compact paths of the infinite Xi process -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
abbrev XiPrefixState (n : ℕ) := Finpartition (univ : Finset (Fin n))

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiPrefixState (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (t : ℝ≥0) (p : ℝ≥0 → EInf) : XiPrefixState n :=
  finitePartitionOfSetoid (restrictInf n (xiProcess Ξ t p))

private theorem partition_le_of_rel {n : ℕ} {P Q : Setoid (Fin n)}
    (h : ∀ a b, P.r a b → Q.r a b) : finitePartitionOfSetoid P ≤ finitePartitionOfSetoid Q := by
  intro s hs
  obtain ⟨a, _, ha⟩ := (finitePartitionOfSetoid P).part_surjOn hs
  refine ⟨(finitePartitionOfSetoid Q).part a, (Finpartition.part_mem _).mpr (mem_univ a), ?_⟩
  intro b hb
  apply (finitePartitionOfSetoid_mem_part _ _ _).mpr
  exact h a b ((finitePartitionOfSetoid_mem_part _ _ _).mp (ha ▸ hb))

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPrefixState_mono (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (p : ℝ≥0 → EInf) : Monotone (fun t => xiPrefixState Ξ n t p) := by
  intro s t hst
  apply partition_le_of_rel
  intro a b hab
  exact (xiPartitionFamily Ξ).regularizedProcess_mono p hst hab

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPrefixState_right (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (p : ℝ≥0 → EInf) (t : ℝ≥0) :
    ∃ u : ℝ≥0, t < u ∧ ∀ s, t ≤ s → s < u → xiPrefixState Ξ n s p = xiPrefixState Ξ n t p := by
  obtain ⟨u, hu, h⟩ :=
    (xiPartitionFamily Ξ).regularizedProcess_prefix_locally_constant_right p t n
  exact ⟨u, hu, fun s hts hsu => congrArg finitePartitionOfSetoid (h s hts hsu)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPrefixState_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥ (xiProcessLaw Ξ) (xiPrefixState Ξ n) := by
  exact (xiPartitionFamily Ξ).regularizedProcess_hasFDD (xiPartitionFamily_coarsens Ξ) n

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiCompactPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) [TopologicalSpace (XiPrefixState n)] {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0 → EInf) : D T (XiPrefixState n) := by
  let f (t : Set.Icc (0 : ℝ) T) := xiPrefixState Ξ n ⟨t.val, t.property.1⟩ p
  refine finiteMonotonePath hT f (fun _ _ h => xiPrefixState_mono Ξ n p h) ?_
  intro t
  obtain ⟨u, hu, h⟩ := xiPrefixState_right Ξ n p ⟨t.val, t.property.1⟩
  refine ⟨(u : ℝ) - (t : ℝ), sub_pos.mpr hu, fun s hts hsu => ?_⟩
  exact h ⟨s.val, s.property.1⟩ hts (by change (s : ℝ) < (u : ℝ); linarith)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiCompactPath_apply (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) [TopologicalSpace (XiPrefixState n)] {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0 → EInf) (t : Set.Icc (0 : ℝ) T) :
    xiCompactPath Ξ n hT p t = xiPrefixState Ξ n ⟨t.val, t.property.1⟩ p := by
  unfold xiCompactPath
  exact (finiteMonotonePath_spec _ _ _ _).2 t

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiCompactPath_mem_finiteMeshPaths (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) [TopologicalSpace (XiPrefixState n)] {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0 → EInf) : xiCompactPath Ξ n hT p ∈ finiteMeshPaths T (XiPrefixState n) := by
  unfold xiCompactPath
  exact (finiteMonotonePath_spec _ _ _ _).1

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiCompactPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) [MetricSpace (XiPrefixState n)] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (XiPrefixState n))] [BorelSpace (D T (XiPrefixState n))] :
    Measurable (xiCompactPath Ξ n hT) := by
  refine measurable_of_finiteMesh_eval hT.le (xiCompactPath_mem_finiteMeshPaths Ξ n hT) fun t => ?_
  simpa only [xiCompactPath_apply] using (xiPrefixState_hasFDD Ξ n).measurable
    (⟨t.val, t.property.1⟩ : ℝ≥0)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiProcessLaw_compactPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) [MetricSpace (XiPrefixState n)] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (XiPrefixState n))] [BorelSpace (D T (XiPrefixState n))] :
    (xiProcessLaw Ξ).map (xiCompactPath Ξ n hT) =
      ((xiPartitionChain (α := Fin n) Ξ).jumpHoldLaw ⊥).map
        ((xiPartitionChain (α := Fin n) Ξ).finiteJumpHoldPath
          (k := Fintype.card (XiPrefixState n) - 1) hT id) := by
  let R := xiPartitionChain (α := Fin n) Ξ
  refine map_eq_of_skorokhodOrderedEvalMarginals hT.le (measurable_xiCompactPath Ξ n hT)
    (R.measurable_finiteJumpHoldPath hT id)
    (Eventually.of_forall (xiCompactPath_mem_finiteMeshPaths Ξ n hT))
    (Eventually.of_forall fun _ => finiteArrivalPath_mem_finiteMeshPaths hT _ _) ?_
  intro k t ht
  let s (i : Fin k) : ℝ≥0 := ⟨(t i).val, (t i).property.1⟩
  have hs : Monotone s := fun _ _ h => ht.monotone h
  have hR (a b : XiPrefixState n) (hne : a ≠ b) (h : R.Q a b ≠ 0) : id a < id b := by
    have hle : a ≤ b := by
      by_contra hn
      exact h (xiPartitionChain_Q_zero_of_not_le Ξ a b hn)
    exact lt_of_le_of_ne hle hne
  simp only [xiCompactPath_apply]
  have hk : Fintype.card (XiPrefixState n) ≤ (Fintype.card (XiPrefixState n) - 1) + 1 := by
    omega
  exact ((xiPrefixState_hasFDD Ξ n).map_fdd k s hs).trans
    (R.map_finiteJumpHoldPath_eval_eq_fdd id hR ⊥ hT hk t ht.monotone).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
def xiIntegerHorizon (h : ℕ) : ℝ := ↑(h + 1 : ℕ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiIntegerHorizon_pos (h : ℕ) : 0 < xiIntegerHorizon h :=
  Nat.cast_pos.mpr (Nat.succ_pos h)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
abbrev XiPathSpace [∀ n, TopologicalSpace (XiPrefixState n)] :=
  ∀ i : ℕ × ℕ, D (xiIntegerHorizon i.2) (XiPrefixState i.1)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiPathFamily [∀ n, TopologicalSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (p : ℝ≥0 → EInf) : XiPathSpace :=
  fun i => xiCompactPath Ξ i.1 (xiIntegerHorizon_pos i.2) p

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem measurable_xiPathFamily [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    @Measurable (ℝ≥0 → EInf) XiPathSpace _ (borel _) (xiPathFamily Ξ) := by
  apply measurable_pi_of_mem_dependent_finiteMeshPaths (fun i : ℕ × ℕ => XiPrefixState i.1)
    (fun i => xiIntegerHorizon i.2)
  · intro i
    let : MeasurableSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := borel _
    let : BorelSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := ⟨rfl⟩
    exact measurable_xiCompactPath Ξ i.1 (xiIntegerHorizon_pos i.2)
  · exact fun p i => xiCompactPath_mem_finiteMeshPaths Ξ i.1 (xiIntegerHorizon_pos i.2) p

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
noncomputable def xiJointPathLaw [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    let : MeasurableSpace XiPathSpace := borel _
    Measure XiPathSpace := by
  let : MeasurableSpace XiPathSpace := borel _
  exact (xiProcessLaw Ξ).map (xiPathFamily Ξ)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem isProbabilityMeasure_xiJointPathLaw [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    let : MeasurableSpace XiPathSpace := borel _
    IsProbabilityMeasure (xiJointPathLaw Ξ) := by
  let : MeasurableSpace XiPathSpace := borel _
  exact (Measure.isProbabilityMeasure_map_iff (measurable_xiPathFamily Ξ).aemeasurable).mpr
    inferInstance

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiJointPathLaw_coordinate [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n h : ℕ) :
    let : MeasurableSpace XiPathSpace := borel _
    let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
    (xiJointPathLaw Ξ).map (fun p => p (n, h)) =
      ((xiPartitionChain (α := Fin n) Ξ).jumpHoldLaw ⊥).map
        ((xiPartitionChain (α := Fin n) Ξ).finiteJumpHoldPath
          (k := Fintype.card (XiPrefixState n) - 1) (xiIntegerHorizon_pos h) id) := by
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
  let : BorelSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := ⟨rfl⟩
  have he : Measurable (fun p : XiPathSpace => p (n, h)) :=
    (continuous_apply (n, h)).measurable
  change (((xiProcessLaw Ξ).map (xiPathFamily Ξ)).map (fun p => p (n, h))) = _
  rw [Measure.map_map he (measurable_xiPathFamily Ξ)]
  exact map_xiProcessLaw_compactPath Ξ n (xiIntegerHorizon_pos h)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiPathFamily_restrict_overlap [∀ n, TopologicalSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (p : ℝ≥0 → EInf)
    {m n h j : ℕ} (hmn : m ≤ n)
    (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)) (u : Set.Icc (0 : ℝ) (xiIntegerHorizon j))
    (he : (t : ℝ) = (u : ℝ)) :
    restrictAlong (Fin.castLE hmn) (xiPathFamily Ξ p (n, h) t) =
      xiPathFamily Ξ p (m, j) u := by
  have he' : (⟨t.val, t.property.1⟩ : ℝ≥0) = ⟨u.val, u.property.1⟩ := Subtype.ext he
  simp only [xiPathFamily, xiCompactPath_apply, he', xiPrefixState]
  let R := xiProcess Ξ ⟨u.val, u.property.1⟩ p
  change restrictAlong (Fin.castLEEmb hmn) (finitePartitionOfSetoid (restrictInf n R)) =
    finitePartitionOfSetoid (restrictInf m R)
  rw [finitePartitionOfSetoid_restrictAlong]
  exact congrArg finitePartitionOfSetoid (restrictInf_restrictFinite hmn R)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem xiIntegerHorizon_mono : Monotone xiIntegerHorizon := by
  intro i j h
  exact Nat.cast_le.mpr (Nat.succ_le_succ h)

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
def xiLiftHorizonTime {h j : ℕ} (hh : h ≤ j)
    (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)) : Set.Icc (0 : ℝ) (xiIntegerHorizon j) :=
  ⟨t.val, t.property.1, t.property.2.trans (xiIntegerHorizon_mono hh)⟩

private def XiPathsEvalCoherent [∀ n, TopologicalSpace (XiPrefixState n)]
    (p : XiPathSpace) : Prop :=
  ∀ (m n : ℕ) (hm : m ≤ n) (h j : ℕ) (hh : h ≤ j) (q : SkorokhodEvalIndex (xiIntegerHorizon h)),
    restrictAlong (Fin.castLE hm)
      (p (n, j) (xiLiftHorizonTime hh (skorokhodEvalTime (xiIntegerHorizon_pos h).le q))) =
        p (m, h) (skorokhodEvalTime (xiIntegerHorizon_pos h).le q)

private theorem measurableSet_xiPathsEvalCoherent [∀ n, MetricSpace (XiPrefixState n)] :
    @MeasurableSet XiPathSpace (borel _) {p | XiPathsEvalCoherent p} := by
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  simp only [XiPathsEvalCoherent, Set.ofPred_forall]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun hm =>
    MeasurableSet.iInter fun h => MeasurableSet.iInter fun j => MeasurableSet.iInter fun hh =>
    MeasurableSet.iInter fun q => ?_
  let : MeasurableSpace (D (xiIntegerHorizon j) (XiPrefixState n)) := borel _
  let : BorelSpace (D (xiIntegerHorizon j) (XiPrefixState n)) := ⟨rfl⟩
  let : MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState m)) := borel _
  let : BorelSpace (D (xiIntegerHorizon h) (XiPrefixState m)) := ⟨rfl⟩
  let t := skorokhodEvalTime (xiIntegerHorizon_pos h).le q
  have hA : Measurable (fun p : XiPathSpace => p (n, j) (xiLiftHorizonTime hh t)) :=
    (measurable_skorokhod_eval_finite (xiLiftHorizonTime hh t)).comp
      (continuous_apply (n, j)).measurable
  have hB : Measurable (fun p : XiPathSpace => p (m, h) t) :=
    (measurable_skorokhod_eval_finite t).comp (continuous_apply (m, h)).measurable
  have hg : Measurable (restrictAlong (Fin.castLE hm)) := Measurable.of_discrete
  exact measurableSet_eq_fun (hg.comp hA) hB

private theorem xiPathsEvalCoherent_apply [∀ n, MetricSpace (XiPrefixState n)]
    {p : XiPathSpace} (hp : XiPathsEvalCoherent p)
    {m n h j : ℕ} (hm : m ≤ n) (hh : h ≤ j) (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)) :
    restrictAlong (Fin.castLE hm) (p (n, j) (xiLiftHorizonTime hh t)) = p (m, h) t := by
  rcases t.property.2.lt_or_eq with ht | ht
  · obtain ⟨ε, hε, hR⟩ := exists_skorokhod_right_eq_on_interval (p (n, j))
      (xiLiftHorizonTime hh t)
    obtain ⟨δ, hδ, hS⟩ := exists_skorokhod_right_eq_on_interval (p (m, h)) t
    have hUpper : (t : ℝ) < min (xiIntegerHorizon h) (min ((t : ℝ) + ε) ((t : ℝ) + δ)) :=
      lt_min ht (lt_min (lt_add_of_pos_right _ hε) (lt_add_of_pos_right _ hδ))
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hUpper
    have hq0 : (0 : ℝ) ≤ q := t.property.1.trans hq.le
    have hqh : (q : ℝ) ≤ xiIntegerHorizon h := hq'.le.trans (min_le_left _ _)
    let a : SkorokhodEvalIndex (xiIntegerHorizon h) := some ⟨q, hq0, hqh⟩
    let v := skorokhodEvalTime (xiIntegerHorizon_pos h).le a
    have hqε : (q : ℝ) < (t : ℝ) + ε :=
      hq'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hqδ : (q : ℝ) < (t : ℝ) + δ :=
      hq'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h₁ : p (n, j) (xiLiftHorizonTime hh v) = p (n, j) (xiLiftHorizonTime hh t) :=
      hR _ (by exact hq) (by exact hqε)
    have h₂ : p (m, h) v = p (m, h) t := hS _ hq hqδ
    have hEq := hp m n hm h j hh a
    change restrictAlong (Fin.castLE hm) (p (n, j) (xiLiftHorizonTime hh v)) = p (m, h) v at hEq
    rw [h₁, h₂] at hEq
    exact hEq
  · have he : t = skorokhodEvalTime (xiIntegerHorizon_pos h).le none := Subtype.ext ht
    rw [he]
    exact hp m n hm h j hh none

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem ae_xiJointPathLaw_restrict_overlap [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    let : MeasurableSpace XiPathSpace := borel _
    ∀ᵐ p ∂xiJointPathLaw Ξ,
      ∀ (m n : ℕ) (hm : m ≤ n) (h j : ℕ) (hh : h ≤ j)
        (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)),
        restrictAlong (Fin.castLE hm) (p (n, j) (xiLiftHorizonTime hh t)) = p (m, h) t := by
  let : MeasurableSpace XiPathSpace := borel _
  have h : ∀ᵐ p ∂xiJointPathLaw Ξ, XiPathsEvalCoherent p :=
    (ae_map_iff (measurable_xiPathFamily Ξ).aemeasurable
      measurableSet_xiPathsEvalCoherent).mpr (Eventually.of_forall fun p m n hm h j hh q =>
        xiPathFamily_restrict_overlap Ξ p hm _ _ rfl)
  exact h.mono fun _ hp m n hm h j hh t => xiPathsEvalCoherent_apply hp hm hh t

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem map_xiJointPathLaw_sample [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    let : MeasurableSpace XiPathSpace := borel _
    let : MeasurableSpace (∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
    (xiJointPathLaw Ξ).map (fun p h => p (n, h)) =
      ((xiPartitionChain (α := Fin n) Ξ).jumpHoldLaw ⊥).map
        (fun p h => (xiPartitionChain (α := Fin n) Ξ).finiteJumpHoldPath
          (k := Fintype.card (XiPrefixState n) - 1) (xiIntegerHorizon_pos h) id p) := by
  let : MeasurableSpace XiPathSpace := borel _
  let : BorelSpace XiPathSpace := ⟨rfl⟩
  let : MeasurableSpace (∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)) := borel _
  let : BorelSpace (∀ h : ℕ, D (xiIntegerHorizon h) (XiPrefixState n)) := ⟨rfl⟩
  let : ∀ h : ℕ, MeasurableSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := fun _ => borel _
  let : ∀ h : ℕ, BorelSpace (D (xiIntegerHorizon h) (XiPrefixState n)) := fun _ => ⟨rfl⟩
  let R := xiPartitionChain (α := Fin n) Ξ
  let k := Fintype.card (XiPrefixState n) - 1
  let X (p : ℝ≥0 → EInf) (h : ℕ) := xiCompactPath Ξ n (xiIntegerHorizon_pos h) p
  let Y (p : (ℕ → XiPrefixState n) × (ℕ → ℝ)) (h : ℕ) :=
    R.finiteJumpHoldPath (k := k) (xiIntegerHorizon_pos h) id p
  let π (p : XiPathSpace) (h : ℕ) := p (n, h)
  have hπ : Measurable π := (continuous_pi fun h => continuous_apply (n, h)).measurable
  change (((xiProcessLaw Ξ).map (xiPathFamily Ξ)).map π) = (R.jumpHoldLaw ⊥).map Y
  rw [Measure.map_map hπ (measurable_xiPathFamily Ξ)]
  change (xiProcessLaw Ξ).map X = (R.jumpHoldLaw ⊥).map Y
  refine map_eq_of_horizonOverlap xiIntegerHorizon (fun h => (xiIntegerHorizon_pos h).le)
    xiIntegerHorizon_mono (fun h => measurable_xiCompactPath Ξ n (xiIntegerHorizon_pos h))
    (fun h => R.measurable_finiteJumpHoldPath (xiIntegerHorizon_pos h) id)
    (fun p h => xiCompactPath_mem_finiteMeshPaths Ξ n (xiIntegerHorizon_pos h) p)
    (fun _ h => finiteArrivalPath_mem_finiteMeshPaths (xiIntegerHorizon_pos h) _ _) ?_ ?_ ?_
  · refine Eventually.of_forall fun p i j t u he => ?_
    have hEq : (⟨t.val, t.property.1⟩ : ℝ≥0) = ⟨u.val, u.property.1⟩ := Subtype.ext he
    simp only [X, xiCompactPath_apply, hEq]
  · exact (R.ae_finiteJumpHoldPath_apply_eq_on_overlap ⊥ id).mono fun _ hp i j t u he =>
      hp k (xiIntegerHorizon_pos i) (xiIntegerHorizon_pos j) t u he
  · exact fun h => map_xiProcessLaw_compactPath Ξ n (xiIntegerHorizon_pos h)

end Rhone.Coalescent.ExchangeablePartition
