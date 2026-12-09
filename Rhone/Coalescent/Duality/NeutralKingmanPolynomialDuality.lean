/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.DiffusionLineageCountDuality

/-! # Neutral polynomial observations from the physical Kingman lineage count

Berestycki (2009), Theorem 2.7, equation (34), pp. 50–51.
The ancestral process at degree k starts from k labelled singleton blocks.
-/

@[expose] public section
namespace Rhone.Coalescent
open MeasureTheory Diffusion Polynomial Finset
open scoped NNReal

/-- For a polynomial response, weight the actual k-tip Kingman sampling law by
the coefficient of degree k. The same forward diffusion law works at every degree. -/
theorem kingman_neutral_polynomial_duality {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (p : ℝ[X]) (t : ℝ≥0) :
    (∫ w, p.eval (w t) ∂P) = ∑ k ∈ range (p.natDegree + 1), p.coeff k *
      ∫ a, x ^ lineageCountAt k t a ∂((partitionChain (Fin k)).jumpHoldLaw ⊥) := by
  let _ := hP.isProbabilityMeasure
  have hi (k : ℕ) : Integrable (fun w : C(ℝ≥0, ℝ) => w t ^ k) P := by
    apply Integrable.of_bound ((continuous_eval_const t).pow k).aestronglyMeasurable 1
    filter_upwards [hP.mem] with w hw
    change ‖w t ^ k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hw t).1 _)]
    exact pow_le_one₀ (hw t).1 (hw t).2
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul (p.coeff k))]
  exact sum_congr rfl fun k _ => by rw [integral_const_mul, wf_lineageCount_duality hP]

/-- Every starting frequency admits a unique neutral diffusion law with both its
ancestral moment identity and its polynomial observable identity at every time. -/
theorem existsUnique_neutral_kingman_sampling_law {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P ∧
      (∀ (n : ℕ) (t : ℝ≥0), (∫ w, w t ^ n ∂P) =
        ∫ a, x ^ lineageCountAt n t a ∂((partitionChain (Fin n)).jumpHoldLaw ⊥)) ∧
      (∀ (p : ℝ[X]) (t : ℝ≥0), (∫ w, p.eval (w t) ∂P) =
        ∑ k ∈ range (p.natDegree + 1), p.coeff k *
          ∫ a, x ^ lineageCountAt k t a ∂((partitionChain (Fin k)).jumpHoldLaw ⊥)) := by
  obtain ⟨P, hP⟩ := wrightFisherDiffusionLaw_exists hx
  exact ⟨P, ⟨hP, wf_lineageCount_duality hP, kingman_neutral_polynomial_duality hP⟩,
    fun Q hQ => hQ.1.unique hP⟩

end Rhone.Coalescent
