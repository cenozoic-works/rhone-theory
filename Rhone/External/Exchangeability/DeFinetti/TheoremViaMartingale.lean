/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/TheoremViaMartingale.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.deFinetti_equivalence <- Exchangeability.DeFinetti.deFinetti_equivalence, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/TheoremViaMartingale.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.deFinetti_RyllNardzewski_equivalence <- Exchangeability.DeFinetti.deFinetti_RyllNardzewski_equivalence, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/TheoremViaMartingale.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.conditionallyIID_of_contractable <- Exchangeability.DeFinetti.conditionallyIID_of_contractable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/TheoremViaMartingale.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.deFinetti <- Exchangeability.DeFinetti.deFinetti [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/TheoremViaMartingale.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/TheoremViaMartingale.lean”.
-/
module
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale
public import Rhone.External.Exchangeability.DeFinetti.CommonEnding
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.ConditionallyIID
/-! # Imported exchangeability: DeFinetti / TheoremViaMartingale -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped BigOperators _root_.MeasureTheory Topology
namespace Exchangeability.DeFinetti
open _root_.MeasureTheory _root_.ProbabilityTheory ViaMartingale
variable {Ω : Type*} [MeasurableSpace Ω]
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/TheoremViaMartingale.lean:
conditionallyIID_of_contractable”. -/
theorem conditionallyIID_of_contractable
    [StandardBorelSpace Ω]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (hX_meas : ∀ i, Measurable (X i))
    (hContract : Contractable μ X) :
    ConditionallyIID μ X := by
  let ν := directingMeasure (μ := μ) X hX_meas
  exact ⟨ν,
    directingMeasure_isProb X hX_meas,
    directingMeasure_measurable_eval X hX_meas,
    fun m k hk => finite_product_formula X hContract hX_meas ν
      (directingMeasure_isProb X hX_meas)
      (directingMeasure_measurable_eval X hX_meas)
      (fun n B hB => conditional_law_eq_directingMeasure X hContract hX_meas n B hB)
      m k hk⟩
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/TheoremViaMartingale.lean:
deFinetti”. -/
theorem deFinetti
    [StandardBorelSpace Ω]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (hX_meas : ∀ i, Measurable (X i))
    (hX_exch : Exchangeable μ X) :
    ConditionallyIID μ X :=
  conditionallyIID_of_contractable X hX_meas (contractable_of_exchangeable hX_exch hX_meas)
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/TheoremViaMartingale.lean:
deFinetti_equivalence”. -/
theorem deFinetti_equivalence
    [StandardBorelSpace Ω]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (hX_meas : ∀ i, Measurable (X i)) :
    Exchangeable μ X ↔ ConditionallyIID μ X := by
  constructor
  · exact deFinetti X hX_meas
  · exact exchangeable_of_conditionallyIID hX_meas
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/TheoremViaMartingale.lean:
deFinetti_RyllNardzewski_equivalence”. -/
theorem deFinetti_RyllNardzewski_equivalence
    [StandardBorelSpace Ω]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) (hX_meas : ∀ i, Measurable (X i)) :
    Contractable μ X ↔ Exchangeable μ X ∧ ConditionallyIID μ X := by
  constructor
  · intro hContract
    have hCIID := conditionallyIID_of_contractable X hX_meas hContract
    have hExch := exchangeable_of_conditionallyIID hX_meas hCIID
    exact ⟨hExch, hCIID⟩
  · intro ⟨hExch, _⟩
    exact contractable_of_exchangeable hExch hX_meas
end Exchangeability.DeFinetti
end
end Rhone.Coalescent.External
