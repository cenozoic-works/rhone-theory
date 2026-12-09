/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Coupling bounds for the Lévy–Prokhorov distance -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal

namespace Rhone.Probability

variable {A S : Type*} [MeasurableSpace A] [PseudoEMetricSpace S] [MeasurableSpace S]
  [BorelSpace S] [SecondCountableTopology S]

theorem levyProkhorovEDist_map_le_of_lintegral_edist (L : Measure A) [IsProbabilityMeasure L]
    {f g : A → S} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ≥0∞} (hpos : 0 < δ)
    (h : (∫⁻ a, edist (f a) (g a) ∂L) ≤ δ * δ) :
    levyProkhorovEDist (L.map f) (L.map g) ≤ δ := by
  let _ : IsProbabilityMeasure (L.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (L.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  apply levyProkhorovEDist_le_of_forall_le _ _ δ
  intro ε B hε hεfin hB
  have hεpos : 0 < ε := hpos.trans hε
  let D := {a | ε ≤ edist (f a) (g a)}
  have hm : Measurable (fun a ↦ edist (f a) (g a)) := hf.edist hg
  have htail : L D ≤ ε := by
    have hh := mul_meas_ge_le_lintegral (μ := L) hm ε
    have hb : ε * L D ≤ ε * ε := hh.trans (h.trans
      (mul_le_mul_of_nonneg' hε.le hε.le bot_le bot_le))
    have he := mul_le_mul_of_nonneg_left hb (bot_le : (0 : ℝ≥0∞) ≤ ε⁻¹)
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hεpos.ne' hεfin.ne, one_mul] using he
  have hT : MeasurableSet (thickening ε.toReal B) := isOpen_thickening.measurableSet
  rw [Measure.map_apply hf hB, Measure.map_apply hg hT]
  have hs : f ⁻¹' B ⊆ (g ⁻¹' thickening ε.toReal B) ∪ D := by
    intro a ha
    by_cases hd : ε ≤ edist (f a) (g a)
    · exact Or.inr hd
    · left
      apply (mem_thickening_iff_exists_edist_lt B (g a)).mpr
      refine ⟨f a, ha, ?_⟩
      rw [edist_comm (g a), ENNReal.ofReal_toReal hεfin.ne]
      exact lt_of_not_ge hd
  exact (measure_mono hs).trans (measure_union_le _ _ |>.trans (add_le_add_right htail _))

end Rhone.Probability
