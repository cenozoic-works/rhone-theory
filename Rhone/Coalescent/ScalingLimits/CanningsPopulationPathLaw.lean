/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ScalingLimits.CanningsJointHorizonLimit
public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency
public import Rhone.Coalescent.Xi.InfinitePath

/-! # Joint compact paths from one Cannings population -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology MeasureTheory
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open External.RandomTrees.Skorokhod
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem map_ancestralChain_pathLaw_restrictAlong (M : CanningsModel N Ω)
    {m n : ℕ} (hn : n ≤ N) (e : Fin m ↪ Fin n) (x : XiPrefixState n) :
    ((M.ancestralChain (Fin n) (by simpa using hn)).pathLaw x).map
      (fun w t => restrictAlong e (w t)) =
    (M.ancestralChain (Fin m) (by
      simpa using (Fintype.card_le_of_injective e e.injective).trans
        (show Fintype.card (Fin n) ≤ N by simpa using hn))).pathLaw (restrictAlong e x) := by
  apply FinChain.Lumps.map_pathLaw
  intro a b
  simpa only [ancestralChain_P] using M.ancestralMatrix_lumps_restrictAlong hn e a b

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
noncomputable def populationAncestralLaw (M : CanningsModel N Ω) :
    Measure (ℕ → XiPrefixState N) :=
  (M.ancestralChain (Fin N) (by simp)).pathLaw ⊥

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
instance isProbabilityMeasure_populationAncestralLaw (M : CanningsModel N Ω) :
    IsProbabilityMeasure M.populationAncestralLaw := by
  unfold populationAncestralLaw
  infer_instance

/-- Source: mohle_sagitov2001, p. 1548, eq. (3). -/
theorem map_populationAncestralLaw_prefix (M : CanningsModel N Ω) {n : ℕ} (hn : n ≤ N) :
    M.populationAncestralLaw.map (fun w t => restrictAlong (Fin.castLE hn) (w t)) =
      (M.ancestralChain (Fin n) (by simpa using hn)).pathLaw ⊥ := by
  simpa only [populationAncestralLaw, Fin.coe_castLEEmb,
    restrictAlong_bot (Fin.castLE_injective hn)]
    using M.map_ancestralChain_pathLaw_restrictAlong le_rfl (Fin.castLEEmb hn) ⊥

/-- Source: mohle_sagitov2001, pp. 1548, 1551. -/
noncomputable def populationGridPath [∀ n, TopologicalSpace (XiPrefixState n)]
    (c : ℝ) (w : ℕ → XiPrefixState N) : XiPathSpace :=
  fun i => integerGridPath c (xiIntegerHorizon_pos i.2)
    (if h : i.1 ≤ N then fun t => restrictAlong (Fin.castLE h) (w t) else fun _ => ⊥)

/-- Source: mohle_sagitov2001, pp. 1548, 1551. -/
theorem populationGridPath_mem_finiteMeshPaths [∀ n, TopologicalSpace (XiPrefixState n)]
    (c : ℝ) (w : ℕ → XiPrefixState N) (i : ℕ × ℕ) :
    populationGridPath c w i ∈ finiteMeshPaths (xiIntegerHorizon i.2) (XiPrefixState i.1) := by
  unfold populationGridPath integerGridPath
  exact finiteArrivalPath_mem_finiteMeshPaths (xiIntegerHorizon_pos i.2) _ _

/-- Source: mohle_sagitov2001, pp. 1548, 1551. -/
theorem measurable_populationGridPath [∀ n, MetricSpace (XiPrefixState n)] (c : ℝ) :
    @Measurable (ℕ → XiPrefixState N) XiPathSpace _ (borel _) (populationGridPath c) := by
  apply measurable_pi_of_mem_dependent_finiteMeshPaths (fun i : ℕ × ℕ => XiPrefixState i.1)
    (fun i => xiIntegerHorizon i.2)
  · intro i
    let : MeasurableSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := borel _
    let : BorelSpace (D (xiIntegerHorizon i.2) (XiPrefixState i.1)) := ⟨rfl⟩
    unfold populationGridPath
    apply (measurable_integerGridPath c (xiIntegerHorizon_pos i.2)).comp
    split
    · rename_i h
      exact Measurable.of_eval fun t =>
        (Measurable.of_discrete (f := restrictAlong (Fin.castLE h))).comp (measurable_pi_apply t)
    · exact measurable_const
  · exact populationGridPath_mem_finiteMeshPaths c

/-- Source: mohle_sagitov2001, pp. 1548, 1551. -/
noncomputable def populationGridPathLaw [∀ n, MetricSpace (XiPrefixState n)]
    (M : CanningsModel N Ω) (c : ℝ) :
    let : MeasurableSpace XiPathSpace := borel _
    Measure XiPathSpace := by
  let : MeasurableSpace XiPathSpace := borel _
  exact M.populationAncestralLaw.map (populationGridPath c)

/-- Source: mohle_sagitov2001, pp. 1548, 1551. -/
theorem isProbabilityMeasure_populationGridPathLaw [∀ n, MetricSpace (XiPrefixState n)]
    (M : CanningsModel N Ω) (c : ℝ) :
    let : MeasurableSpace XiPathSpace := borel _
    IsProbabilityMeasure (M.populationGridPathLaw c) := by
  let : MeasurableSpace XiPathSpace := borel _
  exact (Measure.isProbabilityMeasure_map_iff (measurable_populationGridPath c).aemeasurable).mpr
    inferInstance

/-- Source: mohle_sagitov2001, pp. 1548, 1551. -/
theorem populationGridPath_restrict_overlap [∀ n, TopologicalSpace (XiPrefixState n)]
    {c : ℝ} (hc : 0 < c) (w : ℕ → XiPrefixState N) {m n h j : ℕ}
    (hmn : m ≤ n) (hn : n ≤ N)
    (t : Set.Icc (0 : ℝ) (xiIntegerHorizon h)) (u : Set.Icc (0 : ℝ) (xiIntegerHorizon j))
    (he : (t : ℝ) = (u : ℝ)) :
    restrictAlong (Fin.castLE hmn) (populationGridPath c w (n, h) t) =
      populationGridPath c w (m, j) u := by
  unfold populationGridPath
  simp only [dite_eq_left hn, dite_eq_left (hmn.trans hn), integerGridPath_apply hc, he,
    ← restrictAlong_comp]
  rfl

end Rhone.MarkovChain.CanningsModel
