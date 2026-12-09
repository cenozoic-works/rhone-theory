/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.FounderCapture
public import Rhone.Coalescent.Lambda.ExcursionLambdaRates

/-! # The one-atom excursion measure at zero limiting heredity -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.MarkovChain
open scoped ENNReal NNReal

private def singleFounderWord : ExcursionWord :=
  ⟨0, fun _ => ⟨1, Nat.one_ne_zero⟩⟩

private theorem founderWordLaw_eq_dirac (φ : ℝ) (hφ : 0 < φ) :
    ExcursionWord.law ((twoTypePoissonProcess φ 0 hφ le_rfl).pathLaw 1) =
      Measure.dirac singleFounderWord := by
  let P := ExcursionWord.law ((twoTypePoissonProcess φ 0 hφ le_rfl).pathLaw 1)
  let : IsProbabilityMeasure P := twoTypePoisson_founderWordLaw_isProbabilityMeasure φ 0 hφ le_rfl
  have hmR : P.real {singleFounderWord} = 1 := by
    have hl : singleFounderWord.length = 1 := rfl
    have ht : singleFounderWord.trajectory 0 = 1 := rfl
    unfold P
    rw [twoTypePoisson_founderWordLaw_zero_real_singleton]
    simp only [hl, ht, and_self, ite_true]
  have hm : P {singleFounderWord} = 1 := by
    have h := congrArg ENNReal.ofReal hmR
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_one] using h
  change P = _
  apply Measure.ext
  intro s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hx : singleFounderWord ∈ s
  · rw [Set.indicator_of_mem hx]
    change P s = 1
    have hu : P s ≤ P Set.univ := measure_mono (Set.subset_univ _)
    have hl : P {singleFounderWord} ≤ P s := measure_mono (Set.singleton_subset_iff.2 hx)
    rw [measure_univ] at hu
    rw [hm] at hl
    exact le_antisymm hu hl
  · rw [Set.indicator_of_notMem hx]
    have hnull : P ({singleFounderWord} : Set ExcursionWord)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton _), hm, tsub_self]
    refine measure_mono_null ?_ hnull
    intro v hv hv'
    have he : v = singleFounderWord := Set.mem_singleton_iff.1 hv'
    exact hx (he ▸ hv)

theorem founderCaptureLaw_zero_eq_dirac (φ : ℝ) (hφ : 0 < φ) :
    founderCaptureLaw φ 0 hφ le_rfl = Measure.dirac (φ / (1 + φ)) := by
  rw [founderCaptureLaw, founderWordLaw_eq_dirac φ hφ,
    Measure.map_dirac' (measurable_of_countable _)]
  have hcap : wordCaptureFraction φ singleFounderWord = φ / (1 + φ) := by
    have he : wordCaptureFraction φ singleFounderWord = 1 - (1 + φ)⁻¹ := by
      unfold wordCaptureFraction
      change 1 - (∏ _ : Fin 1, (1 + ((1 : ℕ) : ℝ) * φ)⁻¹) = _
      simp
    rw [he]
    field_simp [show 1 + φ ≠ 0 by positivity]
    ring
  rw [hcap]

theorem excursionLambda_founderCaptureLaw_zero (η : ℝ≥0) (φ : ℝ) (hφ : 0 < φ) :
    excursionLambda η (founderCaptureLaw φ 0 hφ le_rfl) =
      (η : ℝ≥0∞) • Measure.dirac 0 +
        ENNReal.ofReal ((φ / (1 + φ)) ^ 2) • Measure.dirac (φ / (1 + φ)) := by
  rw [founderCaptureLaw_zero_eq_dirac φ hφ, excursionLambda, dirac_withDensity]

end Rhone.Coalescent
