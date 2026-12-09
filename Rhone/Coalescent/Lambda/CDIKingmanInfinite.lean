/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.CDIKingmanSemigroup
public import Rhone.Coalescent.Lambda.InfiniteLambdaCoarsening
public import Rhone.Coalescent.Lambda.InfiniteLambdaRegularization
public import Rhone.Coalescent.Lambda.InfiniteLambdaContinuity

/-! # Coming down from infinity for the Kingman partition process -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain ExchangeablePartition
open scoped ENNReal NNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

theorem infiniteKingmanProcessLaw_finite_at_pos (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ p ∂infiniteLambdaProcessLaw (Λ := Measure.dirac 0) (measure_ne_top _ _),
      Finite (Quotient (p t)) := by
  let P := infiniteLambdaProcessLaw (Λ := Measure.dirac 0) (measure_ne_top _ _)
  let : IsProbabilityMeasure P := infiniteLambdaProcessLaw_probability _
  have hfin : ∀ᵐ R ∂P.map (fun p => p t), Finite (Quotient R) := by
    apply finite_quotient_ae_of_kingman_kernel_marginals _ t
      (show (0 : ℝ) < t by exact_mod_cast ht)
    intro n
    rw [Measure.map_map (measurable_prefixBlockCount n) (measurable_pi_apply t)]
    have h := infiniteKingmanProcessLaw_blockCount t n
    convert h using 1
    congr 1
    funext p
    exact prefixBlockCount_eq_parts_card n (p t)
  exact (ae_map_iff (measurable_pi_apply t).aemeasurable measurableSet_finite_quotient).mp hfin

theorem infiniteLambdaObservation_ae_le {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (s t : ℝ≥0) (hst : s ≤ t) :
    ∀ᵐ y ∂lambdaObservationLaw hΛ, infiniteLambdaProcess s y ≤ infiniteLambdaProcess t y := by
  have h := infiniteLambdaProcessLaw_ae_le hΛ s t hst
  rw [infiniteLambdaProcessLaw] at h
  exact ae_of_ae_map (measurable_pi_iff.mpr measurable_infiniteLambdaProcess).aemeasurable h

theorem infiniteLambdaObservation_le_envelope_ae {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (t : ℝ≥0) :
    ∀ᵐ y ∂lambdaObservationLaw hΛ, infiniteLambdaProcess t y ≤
      rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t := by
  apply le_rationalRightEnvelope_ae (lambdaObservationLaw hΛ) infiniteLambdaProcess t
  intro q hq
  apply infiniteLambdaObservation_ae_le hΛ t (Real.toNNReal q)
  change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
  rw [Real.coe_toNNReal _ (by linarith [t.coe_nonneg])]
  exact hq.le

theorem infiniteKingmanObservation_finite_at_pos (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ y ∂lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _),
      Finite (Quotient (infiniteLambdaProcess t y)) := by
  have h := infiniteKingmanProcessLaw_finite_at_pos t ht
  rw [infiniteLambdaProcessLaw] at h
  exact ae_of_ae_map (measurable_pi_iff.mpr measurable_infiniteLambdaProcess).aemeasurable h

theorem infiniteKingmanEnvelope_finite_at_pos (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ y ∂lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _),
      Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)) := by
  filter_upwards [infiniteKingmanObservation_finite_at_pos t ht,
    infiniteLambdaObservation_le_envelope_ae (Λ := Measure.dirac 0) (measure_ne_top _ _) t]
    with y hy hle
  exact finite_quotient_of_rel_le hle hy

theorem infiniteKingmanEnvelope_comesDown :
    ∀ᵐ y ∂lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _),
      ∀ t : ℝ≥0, 0 < t →
        Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)) := by
  have hfin : ∀ n : ℕ,
      ∀ᵐ y ∂lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _),
        Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y)
          (1 / (n + 1 : ℝ≥0)))) := fun n =>
    infiniteKingmanEnvelope_finite_at_pos _ (by positivity)
  have hall := ae_all_iff.mpr hfin
  filter_upwards [hall] with y hy t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t by exact_mod_cast ht)
  have hnt : (1 / (n + 1 : ℝ≥0)) ≤ t := by exact_mod_cast hn.le
  exact finite_quotient_of_rel_le
    (rationalRightEnvelope_mono (fun s => infiniteLambdaProcess s y) hnt) (hy n)

theorem infiniteLambdaEnvelopeObservation_hasFDD {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) (n : ℕ) :
    (lambdaPartitionChain (Fin n) Λ).HasFDD ⊥ (lambdaObservationLaw hΛ)
      (fun t y => finitePartitionOfSetoid (restrictInf n
        (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) := by
  have h := regularizedInfiniteLambdaProcess_hasFDD hΛ n
  have hm : Measurable (fun y t => infiniteLambdaProcess t y) :=
    measurable_pi_iff.mpr measurable_infiniteLambdaProcess
  refine ⟨fun t => (h.measurable t).comp hm, ?_⟩
  intro k times htimes
  have hmap := h.map_fdd k times htimes
  rw [infiniteLambdaProcessLaw,
    Measure.map_map (measurable_pi_iff.mpr fun i => h.measurable (times i)) hm] at hmap
  exact hmap

theorem infiniteKingmanEnvelope_correct :
    IsProbabilityMeasure (lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _)) ∧
      (∀ n : ℕ, (lambdaPartitionChain (Fin n) (Measure.dirac 0)).HasFDD ⊥
        (lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _))
        (fun t y => finitePartitionOfSetoid (restrictInf n
          (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t)))) ∧
      (∀ᵐ y ∂lambdaObservationLaw (Λ := Measure.dirac 0) (measure_ne_top _ _),
        ∀ t : ℝ≥0, 0 < t →
          Finite (Quotient (rationalRightEnvelope (fun s => infiniteLambdaProcess s y) t))) :=
  ⟨lambdaObservationLaw_probability _,
    fun n => infiniteLambdaEnvelopeObservation_hasFDD _ n, infiniteKingmanEnvelope_comesDown⟩

end Rhone.Coalescent
