/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.GraphicalPathLaw
public import Rhone.Coalescent.Xi.InfiniteSkorokhodPath

/-! # The Skorokhod law of the shared graphical source -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.MarkovChain Topology
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPath_map_eq_xiInfinitePartitionPathLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] [∀ n, MetricSpace (XiPrefixState n)]
    (κ : ℝ≥0) (hκ : 0 < κ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    (xiSharedGraphicalClockInputLaw Ξ κ).map
      (xiInfinitePartitionPathFamily (Ξ + κ • Measure.dirac p₀) ∘ xiSharedGraphicalPath) =
        xiInfinitePartitionPathLaw (Ξ + κ • Measure.dirac p₀) := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  change (xiSharedGraphicalClockInputLaw Ξ κ).map
    (xiInfinitePartitionPathFamily (Ξ + κ • Measure.dirac p₀) ∘ xiSharedGraphicalPath) = _
  rw [← Measure.map_map (measurable_xiInfinitePartitionPathFamily _)
    measurable_xiSharedGraphicalPath,
    xiSharedGraphicalPath_map_eq_xiProcessLaw Ξ κ hκ h₀ hfin hzero]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiSharedGraphicalPath_ae_eq_regularized (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (hκ : 0 < κ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0) :
    ∀ᵐ u ∂xiSharedGraphicalClockInputLaw Ξ κ, ∀ t,
      xiProcess (Ξ + κ • Measure.dirac p₀) t (xiSharedGraphicalPath u) =
        xiSharedGraphicalPath u t := by
  let Ξ' := Ξ + κ • Measure.dirac p₀
  let F := xiPartitionFamily Ξ'
  let P := xiSharedGraphicalClockInputLaw Ξ κ
  let d (a : ℕ × ℕ) : ℝ≥0 := (a.2 : ℝ≥0) / (2 : ℝ≥0) ^ a.1
  have hq (a) : ∀ᵐ u ∂P, xiProcess Ξ' (d a) (xiSharedGraphicalPath u) =
      xiSharedGraphicalPath u (d a) := by
    have hm : MeasurableSet
        {p : ℝ≥0 → EInf | xiProcess Ξ' (d a) p = p (d a)} :=
      measurableSet_eq_fun (F.measurable_regularizedProcess (d a)) (measurable_pi_apply _)
    apply (ae_map_iff measurable_xiSharedGraphicalPath.aemeasurable hm).mp
    rw [show P.map xiSharedGraphicalPath = xiProcessLaw Ξ' from
      xiSharedGraphicalPath_map_eq_xiProcessLaw Ξ κ hκ h₀ hfin hzero]
    exact F.regularizedProcess_ae_eq (xiPartitionFamily_coarsens Ξ') (d a)
  filter_upwards [ae_all_iff.mpr hq] with u hu
  intro t
  apply eq_ofCompatible
  intro n
  obtain ⟨b, hb, hR⟩ := F.regularizedProcess_prefix_locally_constant_right
    (xiSharedGraphicalPath u) t n
  obtain ⟨c, hc, hL⟩ := xiSharedGraphicalPrefix_const_right u n t
  have he : ∀ᶠ m in atTop, dyadicCeilTime m t < min b c :=
    (tendsto_dyadicCeilTime t).eventually_lt_const (lt_min hb hc)
  obtain ⟨m, hm⟩ := he.exists
  let s := dyadicCeilTime m t
  have hts : t ≤ s := le_dyadicCeilTime m t
  have hs : xiProcess Ξ' s (xiSharedGraphicalPath u) = xiSharedGraphicalPath u s :=
    hu (m, ⌈(t : ℝ) * (2 : ℝ) ^ m⌉₊)
  have hL' : restrictInf n (xiSharedGraphicalPath u s) =
      restrictInf n (xiSharedGraphicalPath u t) := by
    rw [restrictInf_xiSharedGraphicalPath, restrictInf_xiSharedGraphicalPath,
      hL s ⟨hts, hm.trans_le (min_le_right b c)⟩]
  exact (hR s hts (hm.trans_le (min_le_left b c))).symm.trans
    ((congrArg (restrictInf n) hs).trans hL')

end Rhone.Coalescent.ExchangeablePartition
