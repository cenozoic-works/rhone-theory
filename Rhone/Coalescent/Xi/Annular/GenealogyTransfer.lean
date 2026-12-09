/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.Measurable
public import Rhone.Coalescent.Xi.PaintingTruncationError
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Transfer of identified finite annular laws to the full Xi genealogy -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.MarkovChain Set Topology
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem tendsto_truncation_semigroup_entry (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (x y : XiPrefixState n) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => (xiPartitionChain (xiPaintingTruncation Ξ
      (xiPaintingThreshold m))).semigroup t x y) atTop
      (𝓝 ((xiPartitionChain Ξ).semigroup t x y)) := by
  have hm := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_xiOmittedPainting_mass Ξ)
  have hm' : Tendsto (fun m => (Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))).toReal)
      atTop (𝓝 0) := by
    change Tendsto (fun m => (Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))).toReal)
      atTop _ at hm
    simpa only [ENNReal.toReal_zero] using hm
  have hz : Tendsto (fun m => ((n.choose 2 : ℝ) *
      (Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))).toReal) * t) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hm'.const_mul (n.choose 2 : ℝ)).mul_const t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun m => ?_) hz
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa only [Fintype.card_fin] using
    xiPaintingTruncation_semigroup_abs_error Ξ (xiPaintingThreshold m) x y ht

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem tendsto_xiPaintingTruncation_fdd_singleton (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (q : Fin k → XiPrefixState n) :
    Tendsto (fun m => (xiPartitionChain (α := Fin n)
      (xiPaintingTruncation Ξ (xiPaintingThreshold m))).fdd ⊥ (fun i => (t i : ℝ)) {q})
      atTop (𝓝 ((xiPartitionChain (α := Fin n) Ξ).fdd ⊥ (fun i => (t i : ℝ)) {q})) := by
  simp only [RateChain.fdd_apply_singleton, RateChain.fddMass]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_finsetProd
  intro i _
  exact tendsto_truncation_semigroup_entry Ξ _ _
    (RateChain.fdd_increment_nonneg (fun _ _ h => NNReal.coe_le_coe.mpr (ht h))
      (fun j => (t j).property) i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPrefix_hasFDD_of_truncations
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (κ : ℝ≥0) (n : ℕ)
    (htrunc : ∀ᶠ m in atTop, (xiPartitionChain (α := Fin n)
        (xiPaintingTruncation Ξ (xiPaintingThreshold m))).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ κ)
      (fun t u => xiTruncatedAnnularGraphicalPrefix u n (m + 1) t)) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥ (xiAnnularGraphicalInputLaw Ξ κ)
      (fun t u => xiAnnularGraphicalPrefix u n t) := by
  let P := xiAnnularGraphicalInputLaw Ξ κ
  refine ⟨measurable_xiAnnularGraphicalPrefix n, fun k t ht => ?_⟩
  let f (u : XiAnnularGraphicalInput) (i : Fin k) := xiAnnularGraphicalPrefix u n (t i)
  let g (m : ℕ) (u : XiAnnularGraphicalInput) (i : Fin k) :=
    xiTruncatedAnnularGraphicalPrefix u n (m + 1) (t i)
  have hf : Measurable f := Measurable.of_eval fun i => measurable_xiAnnularGraphicalPrefix n (t i)
  have hg (m : ℕ) : Measurable (g m) :=
    Measurable.of_eval fun i => measurable_xiTruncatedAnnularGraphicalPrefix n (m + 1) (t i)
  have hs : ∀ᵐ u ∂P, ∀ᶠ m in atTop, g m u = f u := by
    let T : ℝ≥0 := ∑ i, t i
    have hT (i : Fin k) : t i ≤ T :=
      Finset.single_le_sum (f := t) (fun j _ => (zero_le : 0 ≤ t j)) (Finset.mem_univ i)
    filter_upwards [xiAnnularGraphicalInputLaw_ae_stabilization Ξ κ] with u hu
    obtain ⟨M, hM⟩ := hu n T
    exact (eventually_ge_atTop M).mono fun m hm =>
      funext fun i => hM (m + 1) (hm.trans (Nat.le_succ m)) (t i) (hT i)
  apply Measure.ext_of_singleton
  intro q
  change P.map f {q} = (xiPartitionChain (α := Fin n) Ξ).fdd ⊥ (fun i => (t i : ℝ)) {q}
  have hlim : Tendsto (fun m => P ((g m) ⁻¹' {q})) atTop (𝓝 (P (f ⁻¹' {q}))) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (hf (measurableSet_singleton q)) (fun m => hg m (measurableSet_singleton q))
      (hs.mono fun u hu => hu.mono fun _ hm => by simp [hm])
  have hEq : ∀ᶠ m in atTop, P ((g m) ⁻¹' {q}) = (xiPartitionChain (α := Fin n)
      (xiPaintingTruncation Ξ (xiPaintingThreshold m))).fdd ⊥ (fun i => (t i : ℝ)) {q} := by
    filter_upwards [htrunc] with m hm
    rw [← Measure.map_apply (hg m) (measurableSet_singleton q)]
    exact congrArg (fun ν : Measure (Fin k → XiPrefixState n) => ν {q})
      (hm.map_fdd k t ht)
  have hlim' := (tendsto_xiPaintingTruncation_fdd_singleton Ξ n t ht q).congr'
    (hEq.mono fun _ h => h.symm)
  rw [Measure.map_apply hf (measurableSet_singleton q)]
  exact tendsto_nhds_unique hlim hlim'

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPath_map_eq_xiProcessLaw_of_truncations
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (κ : ℝ≥0)
    (htrunc : ∀ n, ∀ᶠ m in atTop, (xiPartitionChain (α := Fin n)
        (xiPaintingTruncation Ξ (xiPaintingThreshold m))).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ κ)
      (fun t u => xiTruncatedAnnularGraphicalPrefix u n (m + 1) t)) :
    (xiAnnularGraphicalInputLaw Ξ κ).map xiAnnularGraphicalPath = xiProcessLaw Ξ := by
  let P := xiAnnularGraphicalInputLaw Ξ κ
  change P.map xiAnnularGraphicalPath = xiProcessLaw Ξ
  apply (xiProcessLaw_existsUnique Ξ).unique
  · refine ⟨(Measure.isProbabilityMeasure_map_iff
      measurable_xiAnnularGraphicalPath.aemeasurable).mpr inferInstance, ?_⟩
    intro n
    let f (t : ℝ≥0) (p : ℝ≥0 → EInf) := finitePartitionOfSetoid (restrictInf n (p t))
    have hf (t) : Measurable (f t) :=
      (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf n).comp (measurable_pi_apply t))
    refine ⟨hf, fun k t ht => ?_⟩
    have hF : Measurable (fun p i => f (t i) p) := Measurable.of_eval fun i => hf (t i)
    change (P.map xiAnnularGraphicalPath).map (fun p i => f (t i) p) = _
    rw [Measure.map_map hF measurable_xiAnnularGraphicalPath]
    have he : (fun p i => f (t i) p) ∘ xiAnnularGraphicalPath =ᵐ[P]
        fun u i => xiAnnularGraphicalPrefix u n (t i) := by
      filter_upwards [xiAnnularGraphicalInputLaw_ae_restrict Ξ κ] with u hu
      funext i
      exact (congrArg finitePartitionOfSetoid ((hu n (t i)).2 (t i) le_rfl)).trans
        (finitePartitionOfSetoid_finpartitionSetoid _)
    rw [Measure.map_congr he]
    exact (xiAnnularGraphicalPrefix_hasFDD_of_truncations Ξ κ n (htrunc n)).map_fdd k t ht
  · exact ⟨inferInstance, fun n => xiProcessLaw_hasFDD_sampling Ξ ⟨Fin.val, Fin.val_injective⟩⟩

end Rhone.Coalescent.ExchangeablePartition
