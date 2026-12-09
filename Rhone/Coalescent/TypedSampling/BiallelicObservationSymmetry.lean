/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSampleBiallelicMoments
public import Rhone.Coalescent.TypedSampling.TreePIMPairTable
public import Mathlib.Probability.Distributions.Uniform

/-! # Allele-exchange symmetry of the stationary observation law -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open MeasureTheory ProbabilityTheory IntervalProcess BiallelicObservation
open scoped NNReal ENNReal

theorem twoProbePIM_rename_singleton {N KA KB : ℕ}
    (x y : GenomicProbe) (πA : PMF (Fin KA)) (πB : PMF (Fin KB)) (θA θB : ℝ≥0)
    (eA : Fin KA ≃ Fin KA) (eB : Fin KB ≃ Fin KB)
    (hA : ∀ a, πA (eA a) = πA a) (hB : ∀ b, πB (eB b) = πB b) (g : Genealogy N)
    (w : (Fin N → Fin KA) × (Fin N → Fin KB)) :
    twoProbePIMObservationKernel x y πA πB θA θB g {(eA ∘ w.1,eB ∘ w.2)} =
      twoProbePIMObservationKernel x y πA πB θA θB g {w} := by
  let := probePIMObservationKernel_isMarkov (N := N) x πA θA
  let := probePIMObservationKernel_isMarkov (N := N) y πB θB
  rw [twoProbePIMObservationKernel, Kernel.prod_apply]
  rcases w with ⟨u,v⟩
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod]
  simp only [probePIMObservationKernel, Kernel.comap_apply, pairTablePIMMutationKernel]
  rw [treePIMMutationKernel_rename_singleton πA θA _ eA hA u,
    treePIMMutationKernel_rename_singleton πB θB _ eB hB v]

theorem bind_twoProbePIM_rename_singleton {N KA KB : ℕ}
    (μ : Measure (Genealogy N))
    (x y : GenomicProbe) (πA : PMF (Fin KA)) (πB : PMF (Fin KB)) (θA θB : ℝ≥0)
    (eA : Fin KA ≃ Fin KA) (eB : Fin KB ≃ Fin KB)
    (hA : ∀ a, πA (eA a) = πA a) (hB : ∀ b, πB (eB b) = πB b)
    (w : (Fin N → Fin KA) × (Fin N → Fin KB)) :
    (μ.bind (twoProbePIMObservationKernel x y πA πB θA θB)) {(eA ∘ w.1,eB ∘ w.2)} =
      (μ.bind (twoProbePIMObservationKernel x y πA πB θA θB)) {w} := by
  rw [Measure.bind_apply MeasurableSet.of_discrete
    (twoProbePIMObservationKernel x y πA πB θA θB).aemeasurable,
    Measure.bind_apply MeasurableSet.of_discrete
      (twoProbePIMObservationKernel x y πA πB θA θB).aemeasurable]
  exact lintegral_congr fun g => twoProbePIM_rename_singleton x y πA πB θA θB eA eB hA hB g w

end Rhone.Coalescent.SmcPrime
