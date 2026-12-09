/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/PathSpace/CylinderHelpers.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: _private.Rhone.Coalescent.External.Exchangeability.PathSpace.CylinderHelpers.0.Rhone.Coalescent.External.Exchangeability.PathSpace.measurable_firstRMap <- _private.Exchangeability.PathSpace.CylinderHelpers.0.Exchangeability.PathSpace.measurable_firstRMap, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.firstRSigma_le_ambient <- Exchangeability.PathSpace.firstRSigma_le_ambient, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.cylinder <- Exchangeability.PathSpace.cylinder, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.firstRCylinder_measurable_ambient <- Exchangeability.PathSpace.firstRCylinder_measurable_ambient, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.firstRMap <- Exchangeability.PathSpace.firstRMap, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.firstRSigma <- Exchangeability.PathSpace.firstRSigma, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.firstRCylinder <- Exchangeability.PathSpace.firstRCylinder, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.cylinder_measurable <- Exchangeability.PathSpace.cylinder_measurable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.PathSpace.firstRCylinder_measurable_in_firstRSigma <- Exchangeability.PathSpace.firstRCylinder_measurable_in_firstRSigma [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/PathSpace/CylinderHelpers.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/CylinderHelpers.lean”.
-/
module
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Rhone.External.Exchangeability.PathSpace.Shift
/-! # Imported exchangeability: PathSpace / CylinderHelpers -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped _root_.MeasureTheory
namespace Exchangeability
namespace PathSpace
section FutureCylinders
variable {α : Type*}
def cylinder (r : ℕ) (C : Fin r → Set α) : Set (ℕ → α) :=
  {f | ∀ i : Fin r, f i ∈ C i}
variable [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/CylinderHelpers.lean:
cylinder_measurable”. -/
@[measurability]
lemma cylinder_measurable {r : ℕ} {C : Fin r → Set α}
    (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (cylinder (α := α) r C) := by
  classical
  simp only [cylinder, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hC i).preimage (measurable_pi_apply i.val)
end FutureCylinders
section FirstBlockCylinder
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
def firstRMap (X : ℕ → Ω → α) (r : ℕ) : Ω → (Fin r → α) :=
  fun ω i => X i ω
abbrev firstRSigma (X : ℕ → Ω → α) (r : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (firstRMap X r) inferInstance
def firstRCylinder (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α) : Set Ω :=
  {ω | ∀ i : Fin r, X i ω ∈ C i}
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/CylinderHelpers.lean:
firstRCylinder_measurable_in_firstRSigma”. -/
lemma firstRCylinder_measurable_in_firstRSigma
    (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α)
    (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet[firstRSigma X r] (firstRCylinder X r C) := by
  refine ⟨{f : Fin r → α | ∀ i, f i ∈ C i}, ?_, rfl⟩
  classical
  measurability
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/CylinderHelpers.lean:
firstRCylinder_measurable_ambient”. -/
@[measurability]
lemma firstRCylinder_measurable_ambient
    (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α)
    (hX : ∀ i, Measurable (X i)) (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (firstRCylinder X r C) := by
  classical
  simp only [firstRCylinder, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hX i) (hC i)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/CylinderHelpers.lean:
measurable_firstRMap”. -/
@[fun_prop]
private lemma measurable_firstRMap
    (X : ℕ → Ω → α) (r : ℕ) (hX : ∀ i, Measurable (X i)) :
    Measurable (firstRMap X r) := by
  unfold firstRMap; fun_prop
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/PathSpace/CylinderHelpers.lean:
firstRSigma_le_ambient”. -/
lemma firstRSigma_le_ambient
    (X : ℕ → Ω → α) (r : ℕ) (hX : ∀ i, Measurable (X i)) :
    firstRSigma X r ≤ (inferInstance : MeasurableSpace Ω) := by
  simp only [firstRSigma]
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact (measurable_firstRMap X r hX) ht
end FirstBlockCylinder
end PathSpace
end Exchangeability
end
end Rhone.Coalescent.External
