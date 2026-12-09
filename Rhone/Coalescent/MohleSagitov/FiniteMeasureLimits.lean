/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OffspringMeasures

/-! # Weak finite-measure limits for the literal finite coalescent simplex -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Filter Set
open scoped Topology NNReal

/-- Source: mohle_sagitov1999_preprint, Thm 2.1, eq. (19), p. 5. -/
theorem finiteSimplex_exists_weak_cluster {r : ℕ}
    (μ : ℕ → FiniteMeasure (FiniteCoalescentSimplex r)) (C : ℝ≥0)
    (hC : ∀ᶠ n in atTop, (μ n).mass ≤ C) :
    ∃ ν : FiniteMeasure (FiniteCoalescentSimplex r), ν.mass ≤ C ∧
      MapClusterPt ν atTop μ := by
  exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (FiniteCoalescentSimplex r) C).exists_mapClusterPt_of_frequently hC.frequently

/-- Source: mohle_sagitov1999_preprint, Thm 2.1, eq. (19), p. 5. -/
theorem finiteSimplex_moments_represented_of_tendsto {r : ℕ}
    (μ : ℕ → FiniteMeasure (FiniteCoalescentSimplex r)) (C : ℝ≥0)
    (hC : ∀ᶠ n in atTop, (μ n).mass ≤ C) (L : (Fin r → ℕ) → ℝ)
    (hL : ∀ b : Fin r → ℕ, Tendsto
      (fun n => ∫ x, simplexMonomial b x ∂(μ n : Measure (FiniteCoalescentSimplex r)))
      atTop (𝓝 (L b))) :
    ∃ ν : FiniteMeasure (FiniteCoalescentSimplex r), ν.mass ≤ C ∧
      ∀ b : Fin r → ℕ,
        ∫ x, simplexMonomial b x ∂(ν : Measure (FiniteCoalescentSimplex r)) = L b := by
  obtain ⟨ν, hν, hcluster⟩ := finiteSimplex_exists_weak_cluster μ C hC
  refine ⟨ν, hν, fun b => ?_⟩
  have hf : Continuous (fun ρ : FiniteMeasure (FiniteCoalescentSimplex r) =>
      ∫ x, simplexMonomial b x ∂(ρ : Measure (FiniteCoalescentSimplex r))) :=
    FiniteMeasure.continuous_integral_continuousMap
      (⟨simplexMonomial b, continuous_simplexMonomial b⟩ : C(FiniteCoalescentSimplex r, ℝ))
  have ht : Tendsto (fun ρ : FiniteMeasure (FiniteCoalescentSimplex r) =>
      ∫ x, simplexMonomial b x ∂(ρ : Measure (FiniteCoalescentSimplex r)))
      (Filter.map μ atTop) (𝓝 (L b)) := by
    rw [tendsto_map'_iff]
    exact hL b
  exact eq_of_nhds_neBot (hcluster.map hf.continuousAt ht)

/-- Source: mohle_sagitov1999_preprint, Thm 2.1, eq. (19), p. 5. -/
theorem symmetricSimplexMeasure_of_monomial_perm {r : ℕ}
    (μ : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ]
    (hm : ∀ (b : Fin r → ℕ) (τ : Equiv.Perm (Fin r)),
      ∫ x, simplexMonomial (fun i => b (τ i)) x ∂μ = ∫ x, simplexMonomial b x ∂μ) :
    SymmetricSimplexMeasure μ := by
  intro τ
  apply simplex_measure_eq_of_monomials
  intro b
  rw [integral_map (continuous_simplexPermute τ).measurable.aemeasurable
    (continuous_simplexMonomial b).measurable.aestronglyMeasurable]
  have heq : (fun x => simplexMonomial b (simplexPermute τ x)) =
      simplexMonomial (fun i => b (τ.symm i)) := by
    funext x
    exact simplexMonomial_perm b τ.symm x
  rw [heq]
  exact hm b τ.symm

end Rhone.Coalescent.MohleSagitov
