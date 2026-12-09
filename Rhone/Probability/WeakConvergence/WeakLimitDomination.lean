/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Preservation of measure domination under weak limits -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

theorem smul_le_of_weak_limits {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [HasOuterApproxClosed Ω] {l : Filter ι} [l.NeBot]
    {μs νs : ι → ProbabilityMeasure Ω} {μ ν : ProbabilityMeasure Ω}
    [Measure.WeaklyRegular (μ : Measure Ω)] (hμ : Tendsto μs l (𝓝 μ))
    (hν : Tendsto νs l (𝓝 ν)) (c : ℝ≥0)
    (hdom : ∀ᶠ i in l, (c : ℝ≥0∞) • (μs i : Measure Ω) ≤ (νs i : Measure Ω)) :
    (c : ℝ≥0∞) • (μ : Measure Ω) ≤ (ν : Measure Ω) := by
  have hTest (f : Ω →ᵇ ℝ≥0) :
      (c : ℝ≥0∞) * (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure Ω)) ≤
        ∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure Ω) := by
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) f
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hν) f
    apply le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)) h2
    filter_upwards [hdom] with i hi
    change (c : ℝ≥0∞) • (∫⁻ x, (f x : ℝ≥0∞) ∂(μs i : Measure Ω)) ≤ _
    rw [← lintegral_smul_measure]
    exact lintegral_mono' hi le_rfl
  have hClosed {F : Set Ω} (hF : IsClosed F) :
      (c : ℝ≥0∞) * (μ : Measure Ω) F ≤ (ν : Measure Ω) F := by
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ : Measure Ω)
    have h2 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (ν : Measure Ω)
    exact le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top))
      h2 (fun n => hTest (hF.apprSeq n))
  apply Measure.le_iff.2
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul,
    hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (μ : Measure Ω) S), ENNReal.mul_iSup]
  refine iSup_le fun F => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hFS => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun hF => (hClosed hF).trans (measure_mono hFS)

end Rhone.Probability
