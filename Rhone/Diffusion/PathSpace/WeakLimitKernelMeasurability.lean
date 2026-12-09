/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Measure-valued measurability of weak probability-kernel limits. -/
@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

theorem pathLawKernel_measurable_of_pointwise_weak_limit
    {A X : Type*} [MeasurableSpace A] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X]
    (K : ℕ → ProbabilityTheory.Kernel A X)
    (hK : ∀ n a, IsProbabilityMeasure (K n a))
    (P : A → ProbabilityMeasure X)
    (hWeak : ∀ a, Filter.Tendsto
      (fun n => (⟨K n a, hK n a⟩ : ProbabilityMeasure X))
      Filter.atTop (nhds (X := ProbabilityMeasure X) (P a))) :
    Measurable (fun a => (P a : Measure X)) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := fun a => (P a : Measure X))
    (S := {F : Set X | IsClosed F})
    (by rw [BorelSpace.measurable_eq (α := X),borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed ?_
  intro F hF
  have hApproximant (j : ℕ) : Measurable
      (fun a => ∫⁻ x, hF.apprSeq j x ∂(P a : Measure X)) := by
    refine ENNReal.measurable_of_tendsto
      (f := fun n a => ∫⁻ x, hF.apprSeq j x ∂K n a)
      (fun n => Measurable.lintegral_kernel (κ := K n)
        (ENNReal.continuous_coe.comp (hF.apprSeq j).continuous).measurable) ?_
    apply tendsto_pi_nhds.mpr
    intro a
    exact (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hWeak a)) (hF.apprSeq j)
  refine ENNReal.measurable_of_tendsto hApproximant ?_
  apply tendsto_pi_nhds.mpr
  intro a
  exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (P a : Measure X)

end Rhone.Diffusion
