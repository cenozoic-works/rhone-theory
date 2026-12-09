/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.PathLaw
public import Rhone.Coalescent.Xi.InfiniteSkorokhodPath

/-! # Skorokhod law and simultaneous version agreement for annular Xi painting -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.MarkovChain Topology
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_map_eq_xiInfinitePartitionPathLaw_of_painting
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] [∀ n, MetricSpace (XiPrefixState n)]
    (hΞ : Ξ {p | 0 < paintboxCollisionMass p} ≠ 0) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
      (xiInfinitePartitionPathFamily Ξ ∘ xiAnnularGraphicalPath) =
      xiInfinitePartitionPathLaw Ξ := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  change (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map
    (xiInfinitePartitionPathFamily Ξ ∘ xiAnnularGraphicalPath) = _
  rw [← Measure.map_map (measurable_xiInfinitePartitionPathFamily Ξ)
    measurable_xiAnnularGraphicalPath,
    xiAnnularGraphicalPath_map_eq_xiProcessLaw_of_painting Ξ hΞ]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_ae_eq_regularized_of_map_eq
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)).map xiAnnularGraphicalPath =
      xiProcessLaw Ξ) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ), ∀ t,
      xiProcess Ξ t (xiAnnularGraphicalPath u) = xiAnnularGraphicalPath u t := by
  let F := xiPartitionFamily Ξ
  let P := xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)
  let d (a : ℕ × ℕ) : ℝ≥0 := (a.2 : ℝ≥0) / (2 : ℝ≥0) ^ a.1
  have hq (a) : ∀ᵐ u ∂P, xiProcess Ξ (d a) (xiAnnularGraphicalPath u) =
      xiAnnularGraphicalPath u (d a) := by
    have hm : MeasurableSet
        {p : ℝ≥0 → EInf | xiProcess Ξ (d a) p = p (d a)} :=
      measurableSet_eq_fun (F.measurable_regularizedProcess (d a)) (measurable_pi_apply _)
    apply (ae_map_iff measurable_xiAnnularGraphicalPath.aemeasurable hm).mp
    rw [show P.map xiAnnularGraphicalPath = xiProcessLaw Ξ from hΞ]
    exact F.regularizedProcess_ae_eq (xiPartitionFamily_coarsens Ξ) (d a)
  filter_upwards [ae_all_iff.mpr hq, xiAnnularGraphicalInputLaw_ae_restrict Ξ (xiKingmanRate Ξ)]
    with u hu hf
  intro t
  apply eq_ofCompatible
  intro n
  obtain ⟨b, hb, hR⟩ := F.regularizedProcess_prefix_locally_constant_right
    (xiAnnularGraphicalPath u) t n
  obtain ⟨M, hM⟩ :=
    xiTruncatedAnnularGraphicalPrefix_eventually_eq u n (hf n (t + 1)).1
  obtain ⟨c, hc, hL⟩ := xiTruncatedAnnularGraphicalPrefix_const_right u n M t
  let v := min b (min c (t + 1))
  have hv : t < v := lt_min hb (lt_min hc (lt_add_one t))
  have he : ∀ᶠ m in atTop, dyadicCeilTime m t < v :=
    (tendsto_dyadicCeilTime t).eventually_lt_const hv
  obtain ⟨m, hm⟩ := he.exists
  let s := dyadicCeilTime m t
  have hts : t ≤ s := le_dyadicCeilTime m t
  have hs : xiProcess Ξ s (xiAnnularGraphicalPath u) = xiAnnularGraphicalPath u s :=
    hu (m, ⌈(t : ℝ) * (2 : ℝ) ^ m⌉₊)
  have hsT : s ≤ t + 1 := hm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htT : t ≤ t + 1 := hts.trans hsT
  have hL' : restrictInf n (xiAnnularGraphicalPath u s) =
      restrictInf n (xiAnnularGraphicalPath u t) := by
    rw [(hf n (t + 1)).2 s hsT, (hf n (t + 1)).2 t htT,
      ← hM M le_rfl s hsT, ← hM M le_rfl t htT,
      hL s ⟨hts, hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩]
  exact (hR s hts (hm.trans_le (min_le_left _ _))).symm.trans
    ((congrArg (restrictInf n) hs).trans hL')

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_ae_eq_regularized_of_painting
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ {p | 0 < paintboxCollisionMass p} ≠ 0) :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ), ∀ t,
      xiProcess Ξ t (xiAnnularGraphicalPath u) = xiAnnularGraphicalPath u t :=
  xiAnnularGraphicalPath_ae_eq_regularized_of_map_eq Ξ
    (xiAnnularGraphicalPath_map_eq_xiProcessLaw_of_painting Ξ hΞ)

end Rhone.Coalescent.ExchangeablePartition
