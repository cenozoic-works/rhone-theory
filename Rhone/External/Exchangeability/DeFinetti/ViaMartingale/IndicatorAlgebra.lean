/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.indProd_integrable <- Exchangeability.DeFinetti.ViaMartingale.indProd_integrable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.indProd_as_indicator <- Exchangeability.DeFinetti.ViaMartingale.indProd_as_indicator, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.indProd <- Exchangeability.DeFinetti.ViaMartingale.indProd, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.indProd_eq_firstRCylinder_indicator <- Exchangeability.DeFinetti.ViaMartingale.indProd_eq_firstRCylinder_indicator, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.indProd_zero <- Exchangeability.DeFinetti.ViaMartingale.indProd_zero [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
public import Rhone.External.Exchangeability.PathSpace.CylinderHelpers
/-! # Imported exchangeability: DeFinetti / ViaMartingale / IndicatorAlgebra -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory
namespace Exchangeability.DeFinetti.ViaMartingale
open Exchangeability.PathSpace
variable {Ω α : Type*}
def indProd (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α) : Ω → ℝ :=
  fun ω => ∏ i : Fin r, Set.indicator (C i) (fun _ => (1 : ℝ)) (X i ω)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean: indProd_as_indicator”. -/
lemma indProd_as_indicator (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α) :
    indProd X r C
      = Set.indicator {ω | ∀ i : Fin r, X i ω ∈ C i} (fun _ => (1 : ℝ)) := by
  funext ω
  simp only [indProd, Set.indicator]
  split_ifs with h
  · calc ∏ i : Fin r, Set.indicator (C i) (fun _ => (1 : ℝ)) (X i ω)
        = ∏ i : Fin r, (1 : ℝ) := by congr 1; ext i; simp [Set.indicator, h i]
      _ = 1 := Finset.prod_const_one
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean:
indProd_eq_firstRCylinder_indicator”. -/
lemma indProd_eq_firstRCylinder_indicator (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α) :
    indProd X r C = (firstRCylinder X r C).indicator (fun _ => (1 : ℝ)) := by
  rw [indProd_as_indicator]; rfl
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean: indProd_integrable”. -/
lemma indProd_integrable [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : ℕ → Ω → α)
    (r : ℕ) (C : Fin r → Set α)
    (hX : ∀ n, Measurable (X n)) (hC : ∀ i, MeasurableSet (C i)) :
    Integrable (indProd X r C) μ := by
  rw [indProd_eq_firstRCylinder_indicator]
  exact Integrable.indicator (integrable_const 1) (firstRCylinder_measurable_ambient X r C hX hC)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/IndicatorAlgebra.lean: indProd_zero”. -/
@[simp] lemma indProd_zero (X : ℕ → Ω → α) (C : Fin 0 → Set α) :
    indProd X 0 C = fun _ => 1 := funext fun _ => by simp [indProd]
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
