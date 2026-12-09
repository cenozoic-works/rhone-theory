/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Entropy bounds from matching probabilities in finite traces -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

private theorem finite_measure_null_of_singletons
    {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (A : Set X) (h : ∀ x ∈ A, μ {x} = 0) : μ A = 0 := by
  classical
  let s := (Set.toFinite A).toFinset
  have hs : (s : Set X) = A := (Set.toFinite A).coe_toFinset
  rw [← hs, ← sum_measure_singleton]
  apply Finset.sum_eq_zero
  intro x hx
  exact h x (hs ▸ hx)

theorem klDiv_graph_map_le_of_atom_bound
    {I X : Type*} [Finite I] [Finite X] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (ω : Measure I) [IsProbabilityMeasure ω]
    (Q : Measure (I × X)) [IsProbabilityMeasure Q] (f : I → X) (L : I → ℝ)
    (hL : ∀ i, 0 ≤ L i)
    (hAtom : ∀ i, ω {i} ≤ ENNReal.ofReal (Real.exp (L i)) * Q {(i, f i)}) :
    klDiv (ω.map f) (Q.map Prod.snd) ≤ ENNReal.ofReal (∫ i, L i ∂ω) := by
  classical
  let g (i : I) : I × X := (i, f i)
  let P := ω.map g
  have hg : Measurable g := Measurable.of_discrete
  have hf : Measurable f := Measurable.of_discrete
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  have hsingleton (i : I) : P {g i} = ω {i} := by
    rw [Measure.map_apply hg (MeasurableSet.singleton _)]
    congr 1
    ext a
    simp [g, and_iff_left_of_imp (congrArg f)]
  have hAC : P ≪ Q := by
    intro A hA
    have hAm : MeasurableSet A := MeasurableSet.of_discrete
    rw [Measure.map_apply hg hAm]
    apply finite_measure_null_of_singletons
    intro i hi
    have h0 : Q {g i} = 0 := measure_mono_null (singleton_subset_iff.mpr hi) hA
    exact le_antisymm ((hAtom i).trans_eq (by rw [h0, mul_zero])) bot_le
  have hpos : ∀ᵐ i ∂ω, Q {g i} ≠ 0 := by
    apply ae_iff.mpr
    apply finite_measure_null_of_singletons
    intro i hi
    have h0 : Q {g i} = 0 := not_ne_iff.mp hi
    exact le_antisymm ((hAtom i).trans_eq (by rw [h0, mul_zero])) bot_le
  have hllr : ∀ᵐ i ∂ω, llr P Q (g i) ≤ L i := by
    filter_upwards [hpos] with i hi
    have hR : P {g i} = (P.rnDeriv Q (g i)) * Q {g i} := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hAC]
      rw [withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton]
    have hQfin : Q {g i} ≠ ∞ := measure_ne_top _ _
    have hBound : P.rnDeriv Q (g i) ≤ ENNReal.ofReal (Real.exp (L i)) := by
      have h := hAtom i
      change ω {i} ≤ ENNReal.ofReal (Real.exp (L i)) * Q {g i} at h
      rw [← hsingleton i, hR] at h
      have h' := mul_le_mul_of_nonneg_right h (bot_le (α := ℝ≥0∞) (a := (Q {g i})⁻¹))
      simpa only [mul_assoc, ENNReal.mul_inv_cancel hi hQfin, mul_one] using h'
    have hRnFin : P.rnDeriv Q (g i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound
    by_cases hRn : P.rnDeriv Q (g i) = 0
    · simpa only [llr, hRn, ENNReal.toReal_zero, Real.log_zero] using hL i
    · have hreal := (ENNReal.toReal_le_toReal hRnFin ENNReal.ofReal_ne_top).2 hBound
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
      unfold llr
      rw [← Real.log_exp (L i)]
      exact Real.log_le_log (ENNReal.toReal_pos hRn hRnFin) hreal
  have hInt : Integrable (llr P Q) P := Integrable.of_finite
  have he :
      klDiv P Q = ENNReal.ofReal (∫ y, llr P Q y ∂P) := by
    rw [klDiv_of_ac_of_integrable hAC hInt]
    simp
  have hi : (∫ y, llr P Q y ∂P) = ∫ i, llr P Q (g i) ∂ω :=
    integral_map hg.aemeasurable (Measurable.of_discrete (f := llr P Q)).aestronglyMeasurable
  have hfinal : klDiv P Q ≤ ENNReal.ofReal (∫ i, L i ∂ω) := by
    rw [he, hi]
    apply ENNReal.ofReal_le_ofReal
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite hllr
  have hmap : P.map Prod.snd = ω.map f := Measure.map_map measurable_snd hg
  rw [← hmap]
  exact (klDiv_map_le P Q measurable_snd).trans hfinal

end Rhone.Probability
