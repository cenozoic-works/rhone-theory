/-
Provenance:
  source: https://github.com/stat-lib/statlib
  commit: eeaac0283690efaa60c31115400cf561836baeb9
  path: Statlib/ForMathlib/MeasureTheory/Measure/Decomposition/RNDerivProd.lean
  license: Apache-2.0
  authors: Rémy Degenne
  bib: statlib_product_density_eeaac0283690
  declarations: Rhone.Probability.Fisher.MeasureProduct.pi_withDensity <-
    MeasureTheory.Measure.pi_withDensity
  changes: Extract the named lemma with its full context; relocate namespace and imports; preserve
    declaration types and proof content.

Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Rhone.Probability.Fisher.ProductIntegral

/-! # Densities of finite product measures -/

@[expose] public section
open scoped ENNReal
namespace Rhone.Probability.Fisher.MeasureProduct
open MeasureTheory

variable {ι : Type*} [Fintype ι] {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
  {μ ν : (i : ι) → Measure (X i)}

/-- Source: statlib_product_density_eeaac0283690,
“Statlib/ForMathlib/MeasureTheory/Measure/Decomposition/RNDerivProd.lean”, “pi_withDensity”. -/
lemma pi_withDensity [∀ i, SigmaFinite (ν i)] {f : (i : ι) → X i → ℝ≥0∞}
    [∀ i, SigmaFinite ((ν i).withDensity (f i))] (hf : ∀ i, AEMeasurable (f i) (ν i)) :
    Measure.pi (fun i ↦ (ν i).withDensity (f i))
      = (Measure.pi ν).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have h_ind : (Set.univ.pi s).indicator (fun x ↦ ∏ i, f i (x i))
      = fun x ↦ ∏ i, (s i).indicator (f i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [h_ind, lintegral_fintype_prod_eq_prod fun i ↦ (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

end Rhone.Probability.Fisher.MeasureProduct
