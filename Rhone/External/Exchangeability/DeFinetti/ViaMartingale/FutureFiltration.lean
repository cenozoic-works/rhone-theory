/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigma_le <- Exchangeability.DeFinetti.ViaMartingale.tailSigma_le, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.futureFiltration <- Exchangeability.DeFinetti.ViaMartingale.futureFiltration, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigmaFuture <- Exchangeability.DeFinetti.ViaMartingale.tailSigmaFuture, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigmaFuture_eq_iInf <- Exchangeability.DeFinetti.ViaMartingale.tailSigmaFuture_eq_iInf, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.futureFiltration_eq_rev_succ <- Exchangeability.DeFinetti.ViaMartingale.futureFiltration_eq_rev_succ, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.futureFiltration_le <- Exchangeability.DeFinetti.ViaMartingale.futureFiltration_le, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigma_le_futureFiltration <- Exchangeability.DeFinetti.ViaMartingale.tailSigma_le_futureFiltration, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailSigmaFuture_eq_tailSigma <- Exchangeability.DeFinetti.ViaMartingale.tailSigmaFuture_eq_tailSigma, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.futureFiltration_antitone <- Exchangeability.DeFinetti.ViaMartingale.futureFiltration_antitone [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.RevFiltration
/-! # Imported exchangeability: DeFinetti / ViaMartingale / FutureFiltration -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
abbrev futureFiltration (X : ℕ → Ω → α) (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (shiftRV X (m + 1)) inferInstance
section FutureFiltration
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: futureFiltration_antitone”. -/
lemma futureFiltration_antitone (X : ℕ → Ω → α) :
    Antitone (futureFiltration X) := fun _ _ hmn =>
  revFiltration_antitone X (Nat.succ_le_succ hmn)
@[reducible] def tailSigmaFuture (X : ℕ → Ω → α) : MeasurableSpace Ω :=
  ⨅ m, futureFiltration X m
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: tailSigmaFuture_eq_iInf”. -/
@[simp] lemma tailSigmaFuture_eq_iInf (X : ℕ → Ω → α) :
    tailSigmaFuture X = ⨅ m, futureFiltration X m := rfl
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: futureFiltration_eq_rev_succ”. -/
@[simp] lemma futureFiltration_eq_rev_succ (X : ℕ → Ω → α) (m : ℕ) :
    futureFiltration X m = revFiltration X (m + 1) := rfl
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: tailSigmaFuture_eq_tailSigma”. -/
lemma tailSigmaFuture_eq_tailSigma (X : ℕ → Ω → α) :
    tailSigmaFuture X = tailSigma X := by
  simp only [tailSigmaFuture, tailSigma, futureFiltration_eq_rev_succ]
  exact le_antisymm (iInf_mono fun n => revFiltration_antitone X (Nat.le_succ n))
    (le_iInf fun n => iInf_le _ (n + 1))
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: tailSigma_le”. -/
lemma tailSigma_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) :
    tailSigma X ≤ (inferInstance : MeasurableSpace Ω) :=
  iInf_le_of_le 0 (revFiltration_le X hX 0)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: tailSigma_le_futureFiltration”. -/
lemma tailSigma_le_futureFiltration {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (m : ℕ) :
    tailSigma X ≤ futureFiltration X m :=
  iInf_le_of_le (m + 1) le_rfl
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/FutureFiltration.lean: futureFiltration_le”. -/
lemma futureFiltration_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) (m : ℕ) (hX : ∀ n, Measurable (X n)) :
    futureFiltration X m ≤ (inferInstance : MeasurableSpace Ω) :=
  revFiltration_le X hX (m + 1)
end FutureFiltration
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
