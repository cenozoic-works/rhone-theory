/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.RankedPaintboxOrderStatistics
public import Rhone.Coalescent.ExchangeablePartition.PaintboxFrequencyRecovery

/-! # Recovery of ranked directing laws from paintbox partitions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
def rankedMassCoordinates (s : RankedMass) : ℕ → ℝ≥0∞ := fun n => s.1 n

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem measurableEmbedding_rankedMassCoordinates : MeasurableEmbedding rankedMassCoordinates := by
  classical
  apply MeasurableEmbedding.iff_comap_eq.mpr
  refine ⟨?_, rfl, ?_⟩
  · intro s t h
    apply Subtype.ext
    apply PMF.ext
    intro n
    exact congrFun h n
  · have hrange : range rankedMassCoordinates =
        {f : ℕ → ℝ≥0∞ | (∑' n, f n) = 1 ∧ Antitone (fun n => f (n + 1))} := by
      ext f
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s.1.tsum_coe, s.2⟩
      · rintro ⟨hsum, hanti⟩
        have hf : HasSum f 1 := by
          rw [← hsum]
          exact ENNReal.summable.hasSum
        exact ⟨⟨⟨f, hf⟩, hanti⟩, rfl⟩
    rw [hrange]
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun (Measurable.tsum (fun n => measurable_pi_apply n)) measurable_const
    · change MeasurableSet {f : ℕ → ℝ≥0∞ | ∀ a b, a ≤ b → f (b + 1) ≤ f (a + 1)}
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        MeasurableSet.iInter fun _ =>
          measurableSet_le (measurable_pi_apply (b + 1)) (measurable_pi_apply (a + 1))

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
noncomputable def rankedBlockMasses (R : EInf) (k : ℕ) : ℝ≥0∞ :=
  distinctBlockOrderStatistic R (blockMass R) k

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem measurable_rankedBlockMasses (k : ℕ) : Measurable (fun R => rankedBlockMasses R k) :=
  measurable_distinctBlockOrderStatistic blockMass measurable_blockMass k

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem iidColourMeasure_rankedBlockMasses (p : RankedMass) :
    ∀ᵐ z ∂iidColourMeasure p.1, ∀ k, rankedBlockMasses (paintboxRel z) k = p.1 (k + 1) := by
  filter_upwards [iidColourMeasure_blockMass p.1,
    iidColourMeasure_positive_colours_observed p.1] with z hmass hobs
  intro k
  unfold rankedBlockMasses
  rw [show blockMass (paintboxRel z) =
    (fun i => if z i = 0 then 0 else p.1 (z i)) from funext hmass]
  exact distinctBlockOrderStatistic_paintbox p z
    (fun c _ hc => hobs c (pos_iff_ne_zero.mpr hc)) k

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
noncomputable def rankedMassObservation (R : EInf) : ℕ → ℝ≥0∞ :=
  Nat.rec (1 - ∑' k, rankedBlockMasses R k) (fun k _ => rankedBlockMasses R k)

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem measurable_rankedMassObservation : Measurable rankedMassObservation := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_const.sub (Measurable.tsum measurable_rankedBlockMasses)
  | succ k => exact measurable_rankedBlockMasses k

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem iidColourMeasure_rankedMassObservation (p : RankedMass) :
    ∀ᵐ z ∂iidColourMeasure p.1,
      rankedMassObservation (paintboxRel z) = rankedMassCoordinates p := by
  filter_upwards [iidColourMeasure_rankedBlockMasses p] with z hz
  funext n
  cases n with
  | zero =>
    change 1 - ∑' k, rankedBlockMasses (paintboxRel z) k = p.1 0
    simp_rw [hz]
    have hsum : p.1 0 + (∑' k, p.1 (k + 1)) = 1 :=
      (tsum_eq_zero_add' (ENNReal.summable (f := fun k => p.1 (k + 1)))).symm.trans
        p.1.tsum_coe
    have htail : (∑' k, p.1 (k + 1)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans le_add_self (le_of_eq hsum))
    exact (ENNReal.eq_sub_of_add_eq htail hsum).symm
  | succ k => exact hz k

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem paintboxLaw_map_rankedMassObservation (p : RankedMass) :
    (paintboxLaw p.1).map rankedMassObservation = Measure.dirac (rankedMassCoordinates p) := by
  rw [paintboxLaw, colouringPartitionLaw,
    Measure.map_map measurable_rankedMassObservation
      (measurable_paintboxRel (fun i => measurable_pi_apply i))]
  calc
    (iidColourMeasure p.1).map (rankedMassObservation ∘ paintboxRel) =
        (iidColourMeasure p.1).map (fun _ => rankedMassCoordinates p) :=
      Measure.map_congr (iidColourMeasure_rankedMassObservation p)
    _ = Measure.dirac (rankedMassCoordinates p) := by simp

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem rankedPaintboxMixture_map_rankedMassObservation (ν : Measure RankedMass) :
    (rankedPaintboxMixture ν).map rankedMassObservation = ν.map rankedMassCoordinates := by
  have hc : Measurable rankedMassCoordinates := measurableEmbedding_rankedMassCoordinates.measurable
  have hk : rankedPaintboxKernel.map rankedMassObservation =
      Kernel.deterministic rankedMassCoordinates hc := by
    apply Kernel.ext
    intro s
    rw [Kernel.map_apply _ measurable_rankedMassObservation, Kernel.deterministic_apply]
    exact paintboxLaw_map_rankedMassObservation s
  rw [rankedPaintboxMixture, Measure.map_comp ν rankedPaintboxKernel
    measurable_rankedMassObservation, hk]
  exact Measure.bind_dirac_eq_map ν hc

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem rankedPaintboxMixture_injective : Function.Injective rankedPaintboxMixture := by
  intro ν₁ ν₂ h
  apply measurableEmbedding_rankedMassCoordinates.map_injective
  rw [← rankedPaintboxMixture_map_rankedMassObservation ν₁,
    ← rankedPaintboxMixture_map_rankedMassObservation ν₂, h]

/-- Source: berestycki2009, Cor. 1.1, p. 11. -/
theorem rankedPaintboxMixture_eq_iff (ν₁ ν₂ : Measure RankedMass) :
    rankedPaintboxMixture ν₁ = rankedPaintboxMixture ν₂ ↔ ν₁ = ν₂ :=
  rankedPaintboxMixture_injective.eq_iff

end Rhone.Coalescent.ExchangeablePartition
