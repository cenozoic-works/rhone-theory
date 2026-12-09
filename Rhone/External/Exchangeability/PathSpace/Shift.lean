/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/PathSpace/Shift.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.«_aux_Rhone_Coalescent_External_Exchangeability_PathSpace_Shift___macroRules_Rhone_Coalescent_External_termΩ[_]_1» <- «_aux_Exchangeability_PathSpace_Shift___macroRules_termΩ[_]_1», [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.«termΩ[_]» <- «termΩ[_]», [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.shift <- Exchangeability.PathSpace.shift, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.shift_measurable <- Exchangeability.PathSpace.shift_measurable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.IsShiftInvariant <- Exchangeability.PathSpace.IsShiftInvariant, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.isShiftInvariant_iff <- Exchangeability.PathSpace.isShiftInvariant_iff, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.PathSpace <- PathSpace, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.«_aux_Rhone_Coalescent_External_Exchangeability_PathSpace_Shift___delab_app_Rhone_Coalescent_External_termΩ[_]_1» <- «_aux_Exchangeability_PathSpace_Shift___delab_app_termΩ[_]_1», [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.shift_apply <- Exchangeability.PathSpace.shift_apply, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.measurable_shift <- Exchangeability.PathSpace.measurable_shift [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/Shift.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/Shift.lean”.
-/
module
public import Mathlib.MeasureTheory.Constructions.Pi
/-! # Imported exchangeability: PathSpace / Shift -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory
abbrev PathSpace (α : Type*) := ℕ → α
notation3 "Ω[" α "]" => PathSpace α
namespace Exchangeability.PathSpace
variable {α : Type*}
def shift : (ℕ → α) → (ℕ → α) := fun ξ n => ξ (n + 1)
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/Shift.lean: shift_apply”.
-/
@[simp]
lemma shift_apply (ξ : ℕ → α) (n : ℕ) : shift ξ n = ξ (n + 1) := rfl
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/Shift.lean:
shift_measurable”. -/
@[fun_prop]
lemma shift_measurable [MeasurableSpace α] : Measurable (@shift α) := by
  unfold shift; fun_prop
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/Shift.lean:
measurable_shift”. -/
@[fun_prop]
lemma measurable_shift [MeasurableSpace α] : Measurable (@shift α) := shift_measurable
def IsShiftInvariant (S : Set (ℕ → α)) : Prop :=
  shift ⁻¹' S = S
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/Shift.lean:
isShiftInvariant_iff”. -/
lemma isShiftInvariant_iff (S : Set (ℕ → α)) :
    IsShiftInvariant S ↔ ∀ ξ, ξ ∈ S ↔ shift ξ ∈ S := by
  unfold IsShiftInvariant
  constructor
  · intro h ξ
    have := congrArg (fun T : Set (ℕ → α) => ξ ∈ T) h
    simpa using this.symm
  · intro h
    ext ξ
    simpa using (h ξ).symm
end Exchangeability.PathSpace
end Rhone.Coalescent.External
