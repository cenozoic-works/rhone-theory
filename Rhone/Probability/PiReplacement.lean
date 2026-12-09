/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent replacement in a finite spatial sample -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Rhone.Probability

variable {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem measurable_replaceProductCoordinate (i : I) :
    Measurable (fun q : (I → X) × X ↦ Function.update q.1 i q.2) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd : (I → X) × X → X))
  · simpa only [Function.update_of_ne hj, Function.comp_def] using
      ((measurable_pi_apply j).comp (measurable_fst : Measurable (Prod.fst : (I → X) × X → I → X)))

theorem measurePreserving_replaceProductCoordinate (μ : Measure X) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun q : (I → X) × X ↦ Function.update q.1 i q.2)
      ((Measure.pi (fun _ : I ↦ μ)).prod μ) (Measure.pi (fun _ : I ↦ μ)) := by
  refine ⟨measurable_replaceProductCoordinate i, ?_⟩
  symm
  apply Measure.pi_eq
  intro A hA
  have hpi := MeasurableSet.pi Set.countable_univ (fun j _ ↦ hA j)
  have hpre :
      (fun q : (I → X) × X ↦ Function.update q.1 i q.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi (Function.update A i Set.univ)) ×ˢ A i := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i
        · subst j
          simp
        · simpa only [Function.update_of_ne hj] using h j
      · simpa only [Function.update_self] using h i
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hi
      · simpa only [Function.update_of_ne hj] using h j
  rw [Measure.map_apply (measurable_replaceProductCoordinate i) hpi, hpre,
    Measure.prod_prod, Measure.pi_pi]
  have he (j : I) : μ (Function.update A i Set.univ j) = Function.update (fun j ↦ μ (A j)) i 1 j := by
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  simp_rw [he]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.sdiff_singleton_eq_erase]
  simpa only [mul_comm] using Finset.prod_erase_mul Finset.univ (fun j ↦ μ (A j)) (Finset.mem_univ i)

end Rhone.Probability
