/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.MeshInput
public import Rhone.Coalescent.Xi.Annular.MeasureSplit
public import Rhone.Coalescent.Xi.SharedClock.MeshTaggedDriver

/-! # Rendering a merged tag and source-specific mark gives the hybrid paintbox law -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

local instance (M n : ℕ) : MeasurableSpace (XiAnnularMeshSource M n) := ⊤
local instance (M n : ℕ) : DiscreteMeasurableSpace (XiAnnularMeshSource M n) := ⟨fun _ => trivial⟩

private theorem xiEventIntensityMeasure_finsetSum {I : Type*}
    (S : Finset I) (Ξ : I → Measure RankedMass) :
    xiEventIntensityMeasure (∑ i ∈ S, Ξ i) = ∑ i ∈ S, xiEventIntensityMeasure (Ξ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [xiEventIntensityMeasure]
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, xiEventIntensityMeasure, withDensity_add_measure]
    change xiEventIntensityMeasure (Ξ i) + xiEventIntensityMeasure (∑ j ∈ S, Ξ j) = _
    rw [ih]

private theorem annularWeightedMarkLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {M n : ℕ} (m : Fin M) :
    (xiAnnularMeshSourceRate Ξ 0 (.inl m : XiAnnularMeshSource M n) : ℝ≥0∞) •
        xiAnnularMeshSourceColourLaw Ξ (.inl m : XiAnnularMeshSource M n) =
      (xiEventIntensityMeasure (xiAnnularPainting Ξ m.val)).bind rankedColourKernel := by
  let Ξm := xiAnnularPainting Ξ m.val
  let r := xiPaintboxEventRate Ξm
  let ν := xiEventIntensityMeasure Ξm
  have hfin : ν Set.univ ≠ ∞ := xiAnnularPainting_eventIntensity_ne_top Ξ m.val
  have hr : (r : ℝ≥0∞) = ν Set.univ := ENNReal.coe_toNNReal hfin
  change (r : ℝ≥0∞) •
    (if r = 0 then Measure.dirac (fun _ => 0) else xiGenerationColourLaw Ξm r⁻¹) =
      ν.bind rankedColourKernel
  by_cases hz : r = 0
  · have hν : ν = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← hr, hz, ENNReal.coe_zero]
    rw [hz, ENNReal.coe_zero, zero_smul, hν]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable rankedColourKernel)]
    simp
  · have hν : ν Set.univ ≠ 0 := by
      intro h
      exact hz (ENNReal.coe_eq_zero.mp (hr.trans h))
    rw [ite_eq_right hz, xiGenerationColourLaw_at_event_rate Ξm hν hfin, smul_smul,
      hr, ENNReal.mul_inv_cancel hν hfin, one_smul]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMeshSource_weightedColourLaw_sum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (m n : ℕ) :
    (∑ i : XiAnnularMeshSource (m + 1) n,
      (xiAnnularMeshSourceRate Ξ κ i : ℝ≥0∞) • xiAnnularMeshSourceColourLaw Ξ i) =
      xiHybridColourIntensity (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n := by
  classical
  rw [Fintype.sum_sum_type, xiHybridColourIntensity]
  congr 1
  · simp_rw [show ∀ j : Fin (m + 1),
      (xiAnnularMeshSourceRate Ξ κ (.inl j : XiAnnularMeshSource (m + 1) n) : ℝ≥0∞) •
        xiAnnularMeshSourceColourLaw Ξ (.inl j : XiAnnularMeshSource (m + 1) n) =
          (xiEventIntensityMeasure (xiAnnularPainting Ξ j.val)).bind rankedColourKernel
      from fun j => annularWeightedMarkLaw Ξ (n := n) j]
    rw [xiRetainedPaintbox_eq_sum_annular, xiEventIntensityMeasure_finsetSum]
    have he := Measure.bind_sum
      (fun j : Fin (m + 1) => xiEventIntensityMeasure (xiAnnularPainting Ξ j.val))
      rankedColourKernel (Kernel.aemeasurable rankedColourKernel)
    simp only [Measure.sum_fintype] at he
    exact he.symm
  · rw [xiBinaryColourIntensity, Finset.smul_sum]
    exact Finset.sum_attach (xiBinaryPairs n)
      (fun p => (κ : ℝ≥0∞) • Measure.dirac (xiBinaryColour p.1.val p.2.val))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMeshSourceRate_sum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (m n : ℕ) :
    ∑ i : XiAnnularMeshSource (m + 1) n, xiAnnularMeshSourceRate Ξ κ i =
      xiHybridRate (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n := by
  have he := congrArg (fun μ : Measure (ℕ → ℕ) => μ Set.univ)
    (xiAnnularMeshSource_weightedColourLaw_sum Ξ κ m n)
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofNNReal_finsetSum] at he
  exact congrArg ENNReal.toNNReal he

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularTaggedRender {M n : ℕ}
    (v : XiAnnularMeshSource M n × (XiAnnularMeshSource M n → ℕ → ℕ)) : ℕ → ℕ :=
  v.2 v.1

private theorem measurable_xiAnnularTaggedRender (M n : ℕ) :
    Measurable (xiAnnularTaggedRender (M := M) (n := n)) :=
  measurable_from_prod_countable_right measurable_pi_apply

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularTaggedRender_map (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (m n : ℕ) :
    ((finiteRateTagLaw (xiAnnularMeshSourceRate Ξ κ (M := m + 1) (n := n))).prod
        (Measure.infinitePi (xiAnnularMeshSourceColourLaw Ξ))).map xiAnnularTaggedRender =
      xiHybridColourLaw (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n := by
  let I := XiAnnularMeshSource (m + 1) n
  let r : I → ℝ≥0 := xiAnnularMeshSourceRate Ξ κ
  let μ : I → Measure (ℕ → ℕ) := xiAnnularMeshSourceColourLaw Ξ
  let f := xiAnnularTaggedRender (M := m + 1) (n := n)
  have hf : Measurable f := measurable_xiAnnularTaggedRender (m + 1) n
  let V := xiHybridColourIntensity (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n
  have hweighted : (∑ i, (r i : ℝ≥0∞) • μ i) = V :=
    xiAnnularMeshSource_weightedColourLaw_sum Ξ κ m n
  have hmass : ((∑ i, r i : ℝ≥0) : ℝ≥0∞) = V Set.univ := by
    have h := congrArg (fun ν : Measure (ℕ → ℕ) => ν Set.univ) hweighted
    simpa only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofNNReal_finsetSum] using h
  change ((finiteRateTagLaw r).prod (Measure.infinitePi μ)).map f = (V Set.univ)⁻¹ • V
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), finiteRateTagLaw, lintegral_smul_measure,
    lintegral_finsetSum_measure, Measure.smul_apply, smul_eq_mul, hmass]
  congr 1
  rw [← hweighted, Measure.finsetSum_apply]
  apply sum_congr rfl
  intro i _
  rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply, smul_eq_mul]
  change (r i : ℝ≥0∞) * (Measure.infinitePi μ) ((fun z => z i) ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_pi_apply i) hA, Measure.infinitePi_map_eval]
  rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiAnnularTaggedInput (M n : ℕ) :=
  (ℝ≥0 → ℕ) × (ℕ → XiAnnularMeshSource M n × (XiAnnularMeshSource M n → ℕ → ℕ))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMergedDriver (Ξ : Measure RankedMass) (κ : ℝ≥0) (m n : ℕ) :
    Measure (XiAnnularTaggedInput (m + 1) n) :=
  let r := xiAnnularMeshSourceRate Ξ κ (M := m + 1) (n := n)
  (poissonCommonClockLaw (∑ i, r i)).prod
    (Measure.infinitePi (fun _ : ℕ => (finiteRateTagLaw r).prod
      (Measure.infinitePi (xiAnnularMeshSourceColourLaw Ξ))))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMergedDriver_probability (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (m n : ℕ)
    (h₀ : xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) Set.univ ≠ 0) :
    IsProbabilityMeasure (xiAnnularMergedDriver Ξ κ m n) := by
  let r := xiAnnularMeshSourceRate Ξ κ (M := m + 1) (n := n)
  have hr : 0 < ∑ i, r i := by
    rw [show ∑ i, r i = _ from xiAnnularMeshSourceRate_sum Ξ κ m n]
    exact xiHybridRate_pos _ κ n h₀
      (xiRetainedPaintbox_eventIntensity_ne_top Ξ (xiPaintingThreshold_pos m))
  let _ := finiteRateTagLaw_probability r hr
  unfold xiAnnularMergedDriver
  infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMergedDriver_map_colourStream (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (m n : ℕ)
    (h₀ : xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) Set.univ ≠ 0) :
    (xiAnnularMergedDriver Ξ κ m n).map (fun u => (u.1, fun j => xiAnnularTaggedRender (u.2 j))) =
      xiHybridGraphicalDriver (xiRetainedPaintbox Ξ (xiPaintingThreshold m)) κ n := by
  let P := xiRetainedPaintbox Ξ (xiPaintingThreshold m)
  let r := xiAnnularMeshSourceRate Ξ κ (M := m + 1) (n := n)
  let ρ := (finiteRateTagLaw r).prod
    (Measure.infinitePi (xiAnnularMeshSourceColourLaw Ξ (M := m + 1) (n := n)))
  let f (z : ℕ → XiAnnularMeshSource (m + 1) n × (XiAnnularMeshSource (m + 1) n → ℕ → ℕ))
      (j : ℕ) := xiAnnularTaggedRender (z j)
  have hr : 0 < ∑ i, r i := by
    rw [show ∑ i, r i = _ from xiAnnularMeshSourceRate_sum Ξ κ m n]
    exact xiHybridRate_pos P κ n h₀
      (xiRetainedPaintbox_eventIntensity_ne_top Ξ (xiPaintingThreshold_pos m))
  let _ := finiteRateTagLaw_probability r hr
  let _ : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  have hF : Measurable (xiAnnularTaggedRender (M := m + 1) (n := n)) :=
    measurable_xiAnnularTaggedRender (m + 1) n
  have hf : Measurable f := Measurable.of_eval fun j => hF.comp (measurable_pi_apply j)
  change ((poissonCommonClockLaw (∑ i, r i)).prod (Measure.infinitePi fun _ : ℕ => ρ)).map
    (Prod.map id f) = _
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  unfold f
  rw [Measure.infinitePi_map_pi _ (fun _ => hF)]
  simp_rw [show ρ.map xiAnnularTaggedRender = _ from xiAnnularTaggedRender_map Ξ κ m n]
  rw [show ∑ i, r i = _ from xiAnnularMeshSourceRate_sum Ξ κ m n]
  rfl

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMergedDriver_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (m n : ℕ) (h₀ : xiEventIntensityMeasure (xiRetainedPaintbox Ξ (xiPaintingThreshold m))
      Set.univ ≠ 0) {p₀ : RankedMass} (hzero : paintboxCollisionMass p₀ = 0) :
    (xiPartitionChain (α := Fin n) (xiPaintingTruncation Ξ (xiPaintingThreshold m))).HasFDD ⊥
      (xiAnnularMergedDriver Ξ (xiKingmanRate Ξ) m n)
      (fun t u => xiGenerationPrefix n (fun j => xiAnnularTaggedRender (u.2 j))
        (poissonClockRightContinuous u.1 t)) := by
  let κ := xiKingmanRate Ξ
  let P := xiRetainedPaintbox Ξ (xiPaintingThreshold m)
  let Q := xiAnnularMergedDriver Ξ κ m n
  have hfin := xiRetainedPaintbox_eventIntensity_ne_top Ξ (xiPaintingThreshold_pos m)
  have h := xiHybridGraphicalDriver_hasFDD P κ n h₀ hfin hzero
  have he : xiPaintingTruncation Ξ (xiPaintingThreshold m) = P + κ • Measure.dirac p₀ := by
    rw [xiPaintingTruncation_split Ξ (xiPaintingThreshold_pos m),
      xiKingmanComponent_eq_smul_dirac Ξ hzero]
  let f (u : XiAnnularTaggedInput (m + 1) n) := (u.1, fun j => xiAnnularTaggedRender (u.2 j))
  have hf : Measurable f := measurable_fst.prodMk
    (Measurable.of_eval fun j => (measurable_xiAnnularTaggedRender (m + 1) n).comp
      ((measurable_pi_apply j).comp measurable_snd))
  have hchain (A B : Measure RankedMass) [IsFiniteMeasure A] [IsFiniteMeasure B]
      (hAB : A = B) : xiPartitionChain (α := Fin n) A = xiPartitionChain B := by
    subst B
    rfl
  rw [hchain _ _ he]
  refine ⟨fun t => (h.measurable t).comp hf, ?_⟩
  intro k t ht
  let g (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) :=
    xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 (t i))
  have hg : Measurable g := Measurable.of_eval fun i => h.measurable (t i)
  change Q.map (g ∘ f) = _
  rw [← Measure.map_map hg hf,
    show Q.map f = _ from xiAnnularMergedDriver_map_colourStream Ξ κ m n h₀]
  exact h.map_fdd k t ht

end Rhone.Coalescent.ExchangeablePartition
