/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.ExcursionLaw
public import Rhone.MarkovChain.JumpProcesses.ExcursionWordReversal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The founder capture measure on the unit interval -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset Rhone.MarkovChain

noncomputable def wordCaptureFraction (φ : ℝ) (v : ExcursionWord) : ℝ :=
  1 - ∏ i : Fin v.length, (1 + ((v.2 i).val : ℝ) * φ)⁻¹

theorem wordCaptureFraction_mem_Icc {φ : ℝ} (hφ : 0 ≤ φ) (v : ExcursionWord) :
    wordCaptureFraction φ v ∈ Set.Icc (0 : ℝ) 1 := by
  have hprod₀ : 0 ≤ ∏ i : Fin v.length, (1 + ((v.2 i).val : ℝ) * φ)⁻¹ :=
    prod_nonneg fun i _ => by positivity
  have hprod₁ : (∏ i : Fin v.length, (1 + ((v.2 i).val : ℝ) * φ)⁻¹) ≤ 1 := by
    refine prod_le_one₀ (fun i _ => by positivity) fun i _ => ?_
    have hi : 1 ≤ 1 + ((v.2 i).val : ℝ) * φ := le_add_of_nonneg_right (by positivity)
    rw [← one_div]
    exact (div_le_one (by positivity)).2 hi
  exact ⟨sub_nonneg.2 hprod₁, sub_le_self _ hprod₀⟩

theorem wordCaptureFraction_reverse (φ : ℝ) (v : ExcursionWord) :
    wordCaptureFraction φ v.reverse = wordCaptureFraction φ v := by
  unfold wordCaptureFraction
  congr 1
  change (∏ i : Fin v.length, (1 + ((v.2 i.rev).val : ℝ) * φ)⁻¹) =
    ∏ i : Fin v.length, (1 + ((v.2 i).val : ℝ) * φ)⁻¹
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin v.length => (1 + ((v.2 i).val : ℝ) * φ)⁻¹)

noncomputable def founderCaptureLaw (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) : Measure ℝ :=
  (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)).map (wordCaptureFraction φ)

instance (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) :
    IsProbabilityMeasure (founderCaptureLaw φ r hφ hr) := by
  unfold founderCaptureLaw
  have := twoTypePoisson_founderWordLaw_isProbabilityMeasure φ r hφ hr
  infer_instance

theorem founderCaptureLaw_ae_mem_Icc (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) :
    ∀ᵐ x ∂(founderCaptureLaw φ r hφ hr), x ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable (wordCaptureFraction φ) := measurable_of_countable _
  have hset : MeasurableSet {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1} := measurableSet_Icc
  unfold founderCaptureLaw
  exact (ae_map_iff hm.aemeasurable hset).2
    (Filter.Eventually.of_forall (wordCaptureFraction_mem_Icc hφ.le))

theorem integral_founderCaptureLaw (φ r : ℝ) (hφ : 0 < φ) (hr : 0 ≤ r) (b k : ℕ) :
    (∫ x, x ^ k * (1 - x) ^ (b - k) ∂(founderCaptureLaw φ r hφ hr)) =
      ∫ v, wordCaptureFraction φ v ^ k * (1 - wordCaptureFraction φ v) ^ (b - k)
        ∂(ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr).pathLaw 1)) := by
  exact integral_map (measurable_of_countable (wordCaptureFraction φ)).aemeasurable
    (show Measurable (fun x : ℝ => x ^ k * (1 - x) ^ (b - k)) by fun_prop).aestronglyMeasurable

end Rhone.Coalescent
