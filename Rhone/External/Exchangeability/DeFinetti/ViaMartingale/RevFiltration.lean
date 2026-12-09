/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.revFiltration_le <- Exchangeability.DeFinetti.ViaMartingale.revFiltration_le, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigma <- Exchangeability.DeFinetti.ViaMartingale.tailSigma, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigma_eq_canonical <- Exchangeability.DeFinetti.ViaMartingale.tailSigma_eq_canonical, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.revFiltration <- Exchangeability.DeFinetti.ViaMartingale.revFiltration, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.revFiltration_eq_tailFamily <- Exchangeability.DeFinetti.ViaMartingale.revFiltration_eq_tailFamily, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.revFiltration_antitone <- Exchangeability.DeFinetti.ViaMartingale.revFiltration_antitone [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Tail.TailSigma
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
/-! # Imported exchangeability: DeFinetti / ViaMartingale / RevFiltration -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
open MartingaleHelpers
abbrev revFiltration (X : ℕ → Ω → α) (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (shiftRV X m) inferInstance
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean: revFiltration_le”. -/
lemma revFiltration_le (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) (m : ℕ) :
    revFiltration X m ≤ (inferInstance : MeasurableSpace Ω) :=
  by
    simpa [revFiltration] using
      (measurable_iff_comap_le.mp (measurable_shiftRV (X := X) hX (m := m)))
@[reducible] def tailSigma (X : ℕ → Ω → α) : MeasurableSpace Ω :=
  ⨅ m, revFiltration X m
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean: revFiltration_eq_tailFamily”. -/
lemma revFiltration_eq_tailFamily (X : ℕ → Ω → α) (m : ℕ) :
    revFiltration X m =
    ⨆ k : ℕ, MeasurableSpace.comap (fun ω => X (m + k) ω) inferInstance := by
  simp only [revFiltration]
  conv_lhs => rw [show (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.pi from rfl]
  rw [show MeasurableSpace.pi =
    ⨆ k, MeasurableSpace.comap (fun f : ℕ → α => f k) inferInstance from rfl]
  rw [MeasurableSpace.comap_iSup]
  congr 1; funext k; rw [MeasurableSpace.comap_comp]; rfl
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean: tailSigma_eq_canonical”. -/
lemma tailSigma_eq_canonical (X : ℕ → Ω → α) :
    tailSigma X = Exchangeability.Tail.tailProcess X := by
  unfold tailSigma
  exact (Exchangeability.Tail.tailProcess_eq_iInf_revFiltration X revFiltration
    (revFiltration_eq_tailFamily X)).symm
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/RevFiltration.lean: revFiltration_antitone”. -/
lemma revFiltration_antitone (X : ℕ → Ω → α) :
    Antitone (revFiltration X) := by
  intro m n hmn
  simp only [revFiltration]
  have h_comp : shiftRV X n = shiftSeq (n - m) ∘ shiftRV X m := by
    funext ω i
    simp only [shiftRV, shiftSeq, Function.comp_apply]
    congr 1
    omega
  rw [h_comp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_shiftSeq.comap_le
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
