/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PositiveClock
public import Rhone.Coalescent.Xi.CanningsRealizationLimit

/-! # Exact finite Cannings populations at an admissible positive Xi clock -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory Rhone.MarkovChain Rhone.Coalescent.MohleSagitov
open scoped ENNReal NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiPositiveClock_rate_cap (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (univ : Finset α)) :
    (a : ℝ) * (xiPartitionChain Ξ).rate π ≤ 1 := by
  have hπ := xiPartitionChain_diag_of_scaled_intensity Ξ π a ha h
  unfold RateChain.rate
  linarith only [hπ, mul_neg (a : ℝ) ((xiPartitionChain Ξ).Q π π)]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
def xiPositiveClockCanningsModel (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (N : ℕ) : CanningsModel N (SamplePartition N × Equiv.Perm (Fin N)) :=
  xiCanningsModelAtClock Ξ a N a.property (xiPositiveClock_rate_cap Ξ a ha h ⊥)

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockLaw_discrete_exchangeable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (N : ℕ) (τ : Equiv.Perm (Fin N)) :
    (xiPositiveClockLaw Ξ a (⊥ : SamplePartition N)).map (restrictAlong τ) =
      xiPositiveClockLaw Ξ a (⊥ : SamplePartition N) := by
  classical
  let μ := xiPositiveClockLaw Ξ a (⊥ : SamplePartition N)
  let _ : IsProbabilityMeasure μ := xiPositiveClockLaw_isProbabilityMeasure Ξ a ⊥ h
  apply Measure.ext_of_singleton
  intro q
  have hstep (p : SamplePartition N) : μ.real {p} = xiStep Ξ (a : ℝ) ⊥ p :=
    xiPositiveClockLaw_matrix Ξ a ha h ⊥ p
  have he : restrictAlong τ ⁻¹' {q} =
      ((univ.filter fun p : SamplePartition N => restrictAlong τ p = q) : Set _) := by
    ext p
    simp
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map (restrictAlong τ)).real {q} = μ.real {q}
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton q), he,
    ← sum_measureReal_singleton]
  simp_rw [hstep]
  rw [xiStep_restrictAlong, restrictAlong_bot τ.injective]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockCanningsModel_weight (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (N : ℕ) (q : SamplePartition N) (τ : Equiv.Perm (Fin N)) :
    (xiPositiveClockCanningsModel Ξ a ha h N).w (q, τ) =
      (xiPositiveClockLaw Ξ a (⊥ : SamplePartition N)).real {q} /
        Fintype.card (Equiv.Perm (Fin N)) := by
  change xiStep Ξ a (⊥ : SamplePartition N) q / _ = _
  rw [xiPositiveClockLaw_real_singleton Ξ a ha h]
  by_cases hq : q = (⊥ : SamplePartition N)
  · subst q
    rfl
  · simp only [xiStep, ite_eq_right hq, ite_eq_right (Ne.symm hq)]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockCanningsModel_offspring (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    (N : ℕ) (q : SamplePartition N) (τ : Equiv.Perm (Fin N)) :
    (xiPositiveClockCanningsModel Ξ a ha h N).ν (q, τ) =
      parentMultiplicity (fun i => τ.symm (parentLabel q i)) := rfl

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockCanningsModel_ancestralMatrix (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (hN : Fintype.card α ≤ N) :
    (xiPositiveClockCanningsModel Ξ a ha h N).ancestralMatrix α =
      1 + (a : ℝ) • (xiPartitionChain (α := α) Ξ).Q := by
  funext π σ
  calc
    _ = xiStep Ξ (a : ℝ) π σ :=
      xiCanningsModelAtClock_ancestralMatrix_fintype Ξ (a : ℝ) a.property
        (xiPositiveClock_rate_cap Ξ a ha h ⊥) hN π σ
    _ = _ := rfl

/-- Source: schweinsberg2000, eq. (12), p. 5, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockCanningsModel_pairCoalProb (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (xiPositiveClockCanningsModel Ξ a ha h N).pairCoalProb = (a : ℝ) * Ξ.real Set.univ :=
  xiCanningsModelAtClock_pairCoalProb Ξ _ _ _ hN

/-- Source: schweinsberg2000, eq. (12), p. 5, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockCanningsModel_normalized_generator_finite (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (a : ℝ≥0) (ha : 0 < a)
    (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) (hΞ : 0 < Ξ.real Set.univ)
    {N : ℕ} (hN₂ : 2 ≤ N) {α : Type*} [Fintype α] [DecidableEq α] (hN : Fintype.card α ≤ N)
    (π σ : Finpartition (univ : Finset α)) :
    ((xiPositiveClockCanningsModel Ξ a ha h N).ancestralMatrix α π σ -
      (1 : Matrix _ _ ℝ) π σ) / (xiPositiveClockCanningsModel Ξ a ha h N).pairCoalProb =
      (xiPartitionChain Ξ).Q π σ / Ξ.real Set.univ := by
  rw [xiPositiveClockCanningsModel_ancestralMatrix Ξ a ha h hN,
    xiPositiveClockCanningsModel_pairCoalProb Ξ a ha h hN₂,
    Matrix.add_apply, Matrix.smul_apply, add_sub_cancel_left, smul_eq_mul]
  field_simp [(NNReal.coe_pos.mpr ha).ne', hΞ.ne']

/-- Source: schweinsberg2000, eq. (12), p. 5, Prop. 7, pp. 23--25. -/
theorem xiPositiveClockCanningsModel_normalized_generator (Ξ : Measure RankedMass)
    [IsProbabilityMeasure Ξ] (a : ℝ≥0) (ha : 0 < a)
    (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {N : ℕ} (hN₂ : 2 ≤ N) {α : Type*} [Fintype α] [DecidableEq α] (hN : Fintype.card α ≤ N)
    (π σ : Finpartition (univ : Finset α)) :
    ((xiPositiveClockCanningsModel Ξ a ha h N).ancestralMatrix α π σ -
      (1 : Matrix _ _ ℝ) π σ) / (xiPositiveClockCanningsModel Ξ a ha h N).pairCoalProb =
      (xiPartitionChain Ξ).Q π σ := by
  simpa only [probReal_univ, div_one] using
    xiPositiveClockCanningsModel_normalized_generator_finite Ξ a ha h
      (by rw [probReal_univ]; exact zero_lt_one) hN₂ hN π σ

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6, Prop. 7, pp. 23--25. -/
theorem xiPositiveClock_cannings_iff (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (p₀ : RankedMass) (hp₀ : paintboxCollisionMass p₀ = 0) :
    (∀ N : ℕ, ∃ M : CanningsModel N (SamplePartition N × Equiv.Perm (Fin N)),
      M.ancestralMatrix (Fin N) = 1 + (a : ℝ) • (xiPartitionChain Ξ).Q) ↔
      Ξ {p₀} = 0 ∧
      (∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≠ ∞ ∧
      (a : ℝ≥0∞) *
        (∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≤ 1 := by
  constructor
  · intro hm
    apply (xiPartitionChain_positiveClock_iff Ξ a ha p₀ hp₀).mp
    intro N
    obtain ⟨M, hM⟩ := hm N
    rw [← hM]
    exact Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨M.ancestralMatrix_nonneg, M.ancestralMatrix_row_sum (by simp)⟩
  · rintro ⟨hz, _, h⟩ N
    rw [← paintboxCollisionMass_zero_fibre p₀ hp₀] at hz
    rw [← xiEventIntensityMeasure_total_eq_nonzero_lintegral Ξ hz] at h
    exact ⟨xiPositiveClockCanningsModel Ξ a ha h N,
      xiPositiveClockCanningsModel_ancestralMatrix Ξ a ha h (by simp)⟩

end Rhone.Coalescent.ExchangeablePartition
