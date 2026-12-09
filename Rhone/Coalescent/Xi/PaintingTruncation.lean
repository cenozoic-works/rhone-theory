/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PositiveClock

/-! # Truncating Xi painting while retaining the binary component -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.MarkovChain Set Topology
open scoped ENNReal NNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiOmittedPaintingSet (δ : ℝ≥0∞) : Set RankedMass :=
  {p | 0 < paintboxCollisionMass p ∧ paintboxCollisionMass p < δ}

private theorem measurableSet_xiOmittedPaintingSet (δ : ℝ≥0∞) :
    MeasurableSet (xiOmittedPaintingSet δ) :=
  (measurableSet_lt measurable_const measurable_paintboxCollisionMass).inter
    (measurableSet_lt measurable_paintboxCollisionMass measurable_const)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiOmittedPainting (Ξ : Measure RankedMass) (δ : ℝ≥0∞) : Measure RankedMass :=
  Ξ.restrict (xiOmittedPaintingSet δ)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiPaintingTruncation (Ξ : Measure RankedMass) (δ : ℝ≥0∞) : Measure RankedMass :=
  Ξ.restrict (xiOmittedPaintingSet δ)ᶜ

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiRetainedPaintbox (Ξ : Measure RankedMass) (δ : ℝ≥0∞) : Measure RankedMass :=
  Ξ.restrict {p | δ ≤ paintboxCollisionMass p}

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiKingmanComponent (Ξ : Measure RankedMass) : Measure RankedMass :=
  Ξ.restrict {p | paintboxCollisionMass p = 0}

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (δ : ℝ≥0∞) :
    IsFiniteMeasure (xiOmittedPainting Ξ δ) := by unfold xiOmittedPainting; infer_instance

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (δ : ℝ≥0∞) :
    IsFiniteMeasure (xiPaintingTruncation Ξ δ) := by unfold xiPaintingTruncation; infer_instance

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (δ : ℝ≥0∞) :
    IsFiniteMeasure (xiRetainedPaintbox Ξ δ) := by unfold xiRetainedPaintbox; infer_instance

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    IsFiniteMeasure (xiKingmanComponent Ξ) := by unfold xiKingmanComponent; infer_instance

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiPaintingTruncation_split (Ξ : Measure RankedMass) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    xiPaintingTruncation Ξ δ = xiRetainedPaintbox Ξ δ + xiKingmanComponent Ξ := by
  have he : (xiOmittedPaintingSet δ)ᶜ = {p | δ ≤ paintboxCollisionMass p} ∪
      {p | paintboxCollisionMass p = 0} := by
    ext p
    by_cases hc : paintboxCollisionMass p = 0
    · simp [xiOmittedPaintingSet, hc]
    · have hp : 0 < paintboxCollisionMass p := bot_lt_iff_ne_bot.mpr hc
      simp [xiOmittedPaintingSet, hc, hp]
  have hd : Disjoint {p : RankedMass | δ ≤ paintboxCollisionMass p}
      {p | paintboxCollisionMass p = 0} := by
    apply Set.disjoint_left.mpr
    intro p hp hz
    exact (not_le_of_gt hδ) (hz ▸ hp)
  rw [xiPaintingTruncation, he, Measure.restrict_union hd
    (measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const)]
  rfl

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiPaintingTruncation_add_omitted (Ξ : Measure RankedMass) (δ : ℝ≥0∞) :
    xiPaintingTruncation Ξ δ + xiOmittedPainting Ξ δ = Ξ := by
  rw [add_comm]
  exact Measure.restrict_add_restrict_compl (measurableSet_xiOmittedPaintingSet δ)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiRetainedPaintbox_eventIntensity_bound (Ξ : Measure RankedMass) (δ : ℝ≥0∞) :
    xiEventIntensityMeasure (xiRetainedPaintbox Ξ δ) univ ≤ δ⁻¹ * Ξ univ := by
  let B : Set RankedMass := {p | δ ≤ paintboxCollisionMass p}
  have hB : MeasurableSet B := measurableSet_le measurable_const measurable_paintboxCollisionMass
  rw [xiEventIntensityMeasure_total]
  change (∫⁻ p in B, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≤ _
  calc
    _ ≤ ∫⁻ _p in B, δ⁻¹ ∂Ξ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with p hp
      exact ENNReal.inv_le_inv.mpr hp
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact subset_univ B

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiRetainedPaintbox_eventIntensity_ne_top (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {δ : ℝ≥0∞} (hδ : 0 < δ) : xiEventIntensityMeasure (xiRetainedPaintbox Ξ δ) univ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hδ.ne') (measure_ne_top _ _))
    (xiRetainedPaintbox_eventIntensity_bound Ξ δ)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiPartitionChain_add_Q (Ξ Ψ : Measure RankedMass)
    [IsFiniteMeasure Ξ] [IsFiniteMeasure Ψ] :
    (xiPartitionChain (α := α) (Ξ + Ψ)).Q =
      (xiPartitionChain (α := α) Ξ).Q + (xiPartitionChain (α := α) Ψ).Q := by
  funext π σ
  exact integral_add_measure (integrable_xiPaintboxQ Ξ π σ) (integrable_xiPaintboxQ Ψ π σ)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiPartitionChain_kingmanComponent_Q (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    (xiPartitionChain (α := α) (xiKingmanComponent Ξ)).Q =
      (Ξ {p | paintboxCollisionMass p = 0}).toReal • (Rhone.Coalescent.partitionChain α).Q := by
  classical
  let B : Set RankedMass := {p | paintboxCollisionMass p = 0}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const
  funext π σ
  change (∫ p in B, xiPaintboxQ p π σ ∂Ξ) = Ξ.real B * (Rhone.Coalescent.partitionChain α).Q π σ
  calc
    _ = ∫ _p in B, (Rhone.Coalescent.partitionChain α).Q π σ ∂Ξ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB] with p hp
      exact ite_eq_left hp
    _ = _ := by simp [Measure.real]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiPartitionChain_truncation_Q (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (δ : ℝ≥0∞) :
    (xiPartitionChain (α := α) Ξ).Q =
      (xiPartitionChain (α := α) (xiPaintingTruncation Ξ δ)).Q +
        (xiPartitionChain (α := α) (xiOmittedPainting Ξ δ)).Q := by
  rw [← xiPartitionChain_add_Q]
  funext π σ
  change (∫ p, xiPaintboxQ p π σ ∂Ξ) =
    ∫ p, xiPaintboxQ p π σ ∂(xiPaintingTruncation Ξ δ + xiOmittedPainting Ξ δ)
  rw [xiPaintingTruncation_add_omitted]

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiOmittedPainting_rate_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (δ : ℝ≥0∞) (π : Finpartition (Finset.univ : Finset α)) :
    (xiPartitionChain (xiOmittedPainting Ξ δ)).rate π ≤
      (Nat.choose π.parts.card 2 : ℝ) * (Ξ (xiOmittedPaintingSet δ)).toReal := by
  simpa only [xiOmittedPainting, Measure.restrict_apply_univ] using
    xiPartitionChain_rate_bound (xiOmittedPainting Ξ δ) π

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintingTruncation_Q_abs_error (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (δ : ℝ≥0∞) (π σ : Finpartition (Finset.univ : Finset α)) :
    |(xiPartitionChain Ξ).Q π σ - (xiPartitionChain (xiPaintingTruncation Ξ δ)).Q π σ| ≤
      (Nat.choose π.parts.card 2 : ℝ) * (Ξ (xiOmittedPaintingSet δ)).toReal := by
  rw [xiPartitionChain_truncation_Q Ξ δ, Matrix.add_apply, add_sub_cancel_left]
  exact (xiRateChain_entry_bound (xiPartitionChain (xiOmittedPainting Ξ δ)) π σ).trans
    (xiOmittedPainting_rate_bound Ξ δ π)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiPaintingThreshold (m : ℕ) : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiPaintingThreshold_pos (m : ℕ) : 0 < xiPaintingThreshold m := by
  unfold xiPaintingThreshold
  exact ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)

private theorem antitone_xiOmittedPaintingSet :
    Antitone (xiOmittedPaintingSet ∘ xiPaintingThreshold) := by
  intro m n h p hp
  exact ⟨hp.1, hp.2.trans_le (ENNReal.inv_le_inv.mpr (add_le_add_left (Nat.cast_le.mpr h) _))⟩

private theorem iInter_xiOmittedPaintingSet :
    (⋂ m : ℕ, xiOmittedPaintingSet (xiPaintingThreshold m)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hc := (mem_iInter.mp hp 0).1
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hc.ne')
  have hcap : xiPaintingThreshold m ≤ paintboxCollisionMass p := by
    unfold xiPaintingThreshold
    rw [← inv_inv (paintboxCollisionMass p), ENNReal.inv_le_inv]
    exact hm.le.trans (self_le_add_right _ _)
  exact (not_lt_of_ge hcap) (mem_iInter.mp hp m).2

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem tendsto_xiOmittedPainting_mass (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Tendsto (fun m => Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := Ξ)
    (fun m => (measurableSet_xiOmittedPaintingSet (xiPaintingThreshold m)).nullMeasurableSet)
    antitone_xiOmittedPaintingSet
    ⟨0, measure_ne_top _ _⟩
  change Tendsto (fun m => Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))) atTop _ at h
  simpa only [Function.comp_apply, iInter_xiOmittedPaintingSet, measure_empty] using h

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem tendsto_xiPaintingTruncation_Q (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    Tendsto (fun m => (xiPartitionChain (α := α) (xiPaintingTruncation Ξ
      (xiPaintingThreshold m))).Q) atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q) := by
  apply tendsto_pi_nhds.mpr
  intro π
  apply tendsto_pi_nhds.mpr
  intro σ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz : Tendsto (fun m => (Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_xiOmittedPainting_mass Ξ)
    change Tendsto (fun m => (Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))).toReal) atTop _ at h
    simpa only [ENNReal.toReal_zero] using h
  have hlim : Tendsto (fun m => (Nat.choose π.parts.card 2 : ℝ) *
      (Ξ (xiOmittedPaintingSet (xiPaintingThreshold m))).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hz
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  exact Eventually.of_forall fun m => by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact xiPaintingTruncation_Q_abs_error Ξ (xiPaintingThreshold m) π σ

/-- Source: schweinsberg2000, sec. 3, eq. (18), p. 11. -/
theorem xiPaintingTruncation_rate_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (δ : ℝ≥0∞) (π : Finpartition (Finset.univ : Finset α)) :
    (xiPartitionChain (xiPaintingTruncation Ξ δ)).rate π ≤ (xiPartitionChain Ξ).rate π := by
  have he : (xiPartitionChain Ξ).rate π =
      (xiPartitionChain (xiPaintingTruncation Ξ δ)).rate π +
        (xiPartitionChain (xiOmittedPainting Ξ δ)).rate π := by
    simp only [RateChain.rate, xiPartitionChain_truncation_Q Ξ δ, Matrix.add_apply, neg_add_rev,
      add_comm]
  rw [he]
  exact le_add_of_nonneg_right ((xiPartitionChain (xiOmittedPainting Ξ δ)).rate_nonneg π)

end Rhone.Coalescent.ExchangeablePartition
