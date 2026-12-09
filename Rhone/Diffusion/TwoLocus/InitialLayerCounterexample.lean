/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.InitialLayerObstruction

/-! # Initial-layer obstruction to continuous-path convergence. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open Rhone.Probability
open scoped NNReal BoundedContinuousFunction Matrix

attribute [local instance] twoLocusInitialLayerProbabilityTopology

/--
Source: durrett2008, Thm 8.9, eq.
(8.9), pp. 326–327. -/
theorem twoLocus_actual_initial_layer_counterexample_exists :
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z =>
      z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
    ∃ K : ProbabilityTheory.Kernel (ℝ≥0 × gameteSimplex 2 2)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
    ∃ hK : (
      ∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2,
        IsProbabilityMeasure (K (rho, z0)) ∧
        (∀ᵐ w ∂K (rho, z0), w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
        (∀ᵐ w ∂K (rho, z0), ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
        (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
          ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
            (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 (rho : ℝ) (fun _ => (1 / 2 : ℝ))
                  (fun _ => (1 / 2 : ℝ)) (0 : Fin 2) 0 f)) *
                h (fun l => w (r l)) ∂K (rho, z0)) = 0)),
      (
      ∀ z0 : gameteSimplex 2 2, D (z0 : Fin 2 × Fin 2 → ℝ) ≠ 0 →
        ∀ rho : ℕ → ℝ≥0, Filter.Tendsto rho Filter.atTop Filter.atTop →
        ∀ Q : ProbabilityMeasure C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
          ¬Filter.Tendsto
            (fun n => (⟨K (rho n, z0), (hK (rho n) z0).1⟩ :
              ProbabilityMeasure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)))
            Filter.atTop (𝓝 Q)) ∧
      ∃ zdiag : gameteSimplex 2 2,
        ((zdiag : Fin 2 × Fin 2 → ℝ) =
          fun g => if g.1 = g.2 then (1 / 2 : ℝ) else 0) ∧
        D (zdiag : Fin 2 × Fin 2 → ℝ) = (1 / 4 : ℝ) := by
  classical
  let G := Fin 2 × Fin 2
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
  obtain ⟨K, hK, _, _⟩ := twoLocus_neutral_linkage_equilibrium_kernel_exists
  refine ⟨K, hK, ?_, ?_⟩
  · exact twoLocus_nonLE_no_continuous_path_limit K hK
  · let z : G → ℝ := fun g => if g.1 = g.2 then (1 / 2 : ℝ) else 0
    have hz : z ∈ gameteSimplex 2 2 := by
      constructor
      · intro g
        dsimp only [z]
        split_ifs <;> norm_num
      · norm_num [z, Fintype.sum_prod_type, Fin.sum_univ_two]
    refine ⟨⟨z, hz⟩, rfl, ?_⟩
    norm_num [D, z, Fin.sum_univ_two]

end Rhone.Diffusion
