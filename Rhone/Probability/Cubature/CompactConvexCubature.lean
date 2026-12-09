/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Exact finite cubature for continuous finite-dimensional observations -/

@[expose] public section

namespace Rhone.Probability

open Finset MeasureTheory
open scoped ENNReal NNReal

private theorem sum_eq_sum_embedding_of_zero_off {I J E : Type*} [Fintype I] [Fintype J]
    [AddCommMonoid E] (e : I ↪ J) (f : J → E) (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    _ = ∑ j ∈ univ.image e, f j := (sum_subset (subset_univ _) fun j _ hj =>
      hf j (fun ⟨i, hi⟩ => hj (mem_image.mpr ⟨i, mem_univ _, hi⟩))).symm
    _ = _ := sum_image e.injective.injOn

private def simplexWeights (m : ℕ) : Set (Fin m → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1}

private theorem isCompact_simplexWeights (m : ℕ) : IsCompact (simplexWeights m) := by
  have hclosed : IsClosed (simplexWeights m) := by
    have he : simplexWeights m =
        (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w
      simp [simplexWeights]
    rw [he]
    apply (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  refine (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  intro w hw
  exact ⟨hw.1, fun i =>
    (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩

variable {X E : Type*} [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "N" => Module.finrank ℝ E + 1

private theorem mem_range_fixed_barycenter_of_mem_convexHull (f : X → E) {y : E}
    (hy : y ∈ convexHull ℝ (Set.range f)) :
    y ∈ Set.range (fun z : (Fin N → X) × simplexWeights N =>
      ∑ i, z.2.val i • f (z.1 i)) := by
  classical
  obtain ⟨I, hI, z, w, hz, hInd, hw, hsum, hval⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let := hI
  have hcard : Fintype.card I ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact hInd.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose g hg using fun i => hz (Set.mem_range_self i)
  let z' : Fin N → X := Function.extend e g (fun _ => Classical.choice inferInstance)
  let w' : Fin N → ℝ := Function.extend e w (fun _ => 0)
  have hzero (j : Fin N) (hj : j ∉ Set.range e) : w' j = 0 :=
    Function.extend_apply' _ _ _ hj
  have hw' (j : Fin N) : 0 ≤ w' j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [show w' (e i) = w i from e.injective.extend_apply _ _ _]
      exact (hw i).le
    · simp only [hzero j hj, le_refl]
  have hs : ∑ i, w' i = 1 := by
    rw [sum_eq_sum_embedding_of_zero_off e w' hzero]
    simpa only [w', e.injective.extend_apply] using hsum
  refine ⟨⟨z', ⟨w', hw', hs⟩⟩, ?_⟩
  change (∑ j, w' j • f (z' j)) = y
  rw [sum_eq_sum_embedding_of_zero_off e _ (fun j hj => by rw [hzero j hj, zero_smul])]
  simpa only [w', z', e.injective.extend_apply, hg] using hval

theorem isCompact_convexHull_range_of_continuous [TopologicalSpace X] [CompactSpace X]
    (f : X → E) (hf : Continuous f) : IsCompact (convexHull ℝ (Set.range f)) := by
  let : CompactSpace (simplexWeights N) :=
    isCompact_iff_compactSpace.mp (isCompact_simplexWeights N)
  let G (z : (Fin N → X) × simplexWeights N) := ∑ i, z.2.val i • f (z.1 i)
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      (hf.comp ((continuous_apply i).comp continuous_fst))
  have he : Set.range G = convexHull ℝ (Set.range f) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x, w⟩, rfl⟩
      exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun i _ => w.property.1 i) w.property.2
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self (x i)))
    · exact fun _ hy => mem_range_fixed_barycenter_of_mem_convexHull f hy
  rw [← he]
  exact isCompact_range hG

theorem exists_finite_cubature_of_continuous [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompleteSpace E] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → E) (hf : Continuous f) :
    ∃ (x : Fin N → X) (w : Fin N → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • f (x i)) = ∫ p, f p ∂μ := by
  have hI : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hmem : (∫ p, f p ∂μ) ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull ℝ _).integral_mem (isCompact_convexHull_range_of_continuous f hf).isClosed
      (ae_of_all _ fun p => subset_convexHull ℝ _ (Set.mem_range_self p)) hI
  obtain ⟨⟨x, w⟩, hw⟩ := mem_range_fixed_barycenter_of_mem_convexHull f hmem
  exact ⟨x, w.val, w.property.1, w.property.2, hw⟩

theorem exists_finite_measure_cubature_of_continuous [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompleteSpace E] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → E) (hf : Continuous f) :
    ∃ (x : Fin N → X) (w : Fin N → ℝ≥0), (∑ i, (w i : ℝ)) = μ.real Set.univ ∧
      (∑ i, (w i : ℝ) • f (x i)) = ∫ p, f p ∂μ := by
  classical
  by_cases hzero : μ Set.univ = 0
  · have hz := Measure.measure_univ_eq_zero.mp hzero
    exact ⟨fun _ => Classical.choice inferInstance, 0, by simp [hz], by simp [hz]⟩
  let c := μ Set.univ
  let P := c⁻¹ • μ
  let : IsProbabilityMeasure P := ⟨by
    change (c⁻¹ • μ) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hzero (measure_ne_top _ _)⟩
  obtain ⟨x, w, hw, hsum, he⟩ := exists_finite_cubature_of_continuous P f hf
  let z (i : Fin N) : ℝ≥0 := ⟨c.toReal * w i, mul_nonneg ENNReal.toReal_nonneg (hw i)⟩
  refine ⟨x, z, ?_, ?_⟩
  · change (∑ i, c.toReal * w i) = c.toReal
    rw [← mul_sum, hsum, mul_one]
  · have hcR : c.toReal ≠ 0 := (ENNReal.toReal_pos hzero (measure_ne_top _ _)).ne'
    have hscale : c.toReal • (∫ p, f p ∂P) = ∫ p, f p ∂μ := by
      simp only [P, integral_smul_measure, ENNReal.toReal_inv, smul_smul,
        mul_inv_cancel₀ hcR, one_smul]
    change (∑ i, (c.toReal * w i) • f (x i)) = _
    simp only [← smul_smul, ← smul_sum, he, hscale]

end Rhone.Probability
