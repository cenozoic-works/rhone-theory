/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.consRV <- Exchangeability.DeFinetti.ViaMartingale.consRV, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.measurable_consRV <- Exchangeability.DeFinetti.ViaMartingale.measurable_consRV, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.measurable_shiftRV <- Exchangeability.DeFinetti.ViaMartingale.measurable_shiftRV, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.measurable_path <- Exchangeability.DeFinetti.ViaMartingale.measurable_path, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.comap_tailRV_le <- Exchangeability.DeFinetti.ViaMartingale.comap_tailRV_le, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailRV_consRV <- Exchangeability.DeFinetti.ViaMartingale.tailRV_consRV, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.tailRV <- Exchangeability.DeFinetti.ViaMartingale.tailRV, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.comap_le_comap_consRV <- Exchangeability.DeFinetti.ViaMartingale.comap_le_comap_consRV, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.path <- Exchangeability.DeFinetti.ViaMartingale.path, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.shiftRV <- Exchangeability.DeFinetti.ViaMartingale.shiftRV [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.Tail.TailSigma
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
/-! # Imported exchangeability: DeFinetti / ViaMartingale / ShiftOperations -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
def path (X : ℕ → Ω → α) : Ω → (ℕ → α) := fun ω n => X n ω
def shiftRV (X : ℕ → Ω → α) (m : ℕ) : Ω → (ℕ → α) :=
  fun ω n => X (m + n) ω
def consRV (x : Ω → α) (t : Ω → ℕ → α) : Ω → ℕ → α
| ω, 0 => x ω
| ω, (n+1) => t ω n
def tailRV (t : Ω → ℕ → α) : Ω → ℕ → α := fun ω n => t ω (n+1)
omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean: tailRV_consRV”. -/
@[simp]
lemma tailRV_consRV (x : Ω → α) (t : Ω → ℕ → α) : tailRV (consRV x t) = t := rfl
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean: measurable_path”. -/
@[fun_prop]
lemma measurable_path {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n)) : Measurable (path X) := by
  unfold path; fun_prop
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean: measurable_consRV”. -/
@[fun_prop]
lemma measurable_consRV (x : Ω → α) (t : Ω → ℕ → α) :
    Measurable x → Measurable t → Measurable (consRV x t) := by
  intro hx ht
  apply measurable_pi_iff.mpr
  intro n; cases n <;> dsimp only [consRV] <;> fun_prop
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean: comap_tailRV_le”. -/
lemma comap_tailRV_le {t : Ω → ℕ → α} :
    MeasurableSpace.comap (tailRV t) inferInstance ≤
    MeasurableSpace.comap t inferInstance := by
  have hShift : Measurable (fun s : ℕ → α => (fun n => s (n + 1))) := by
    fun_prop
  intro S hS
  obtain ⟨A, hA, rfl⟩ := hS
  exact ⟨(fun s : ℕ → α => (fun n => s (n + 1)) ) ⁻¹' A, hA.preimage hShift, rfl⟩
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean: comap_le_comap_consRV”. -/
lemma comap_le_comap_consRV (x : Ω → α) (t : Ω → ℕ → α) :
    MeasurableSpace.comap t inferInstance ≤
    MeasurableSpace.comap (consRV x t) inferInstance := by
  calc MeasurableSpace.comap t inferInstance
      = MeasurableSpace.comap (tailRV (consRV x t)) inferInstance := by
        simp only [tailRV_consRV]
    _ ≤ MeasurableSpace.comap (consRV x t) inferInstance := comap_tailRV_le
variable {X : ℕ → Ω → α}
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/ShiftOperations.lean: measurable_shiftRV”. -/
@[fun_prop]
lemma measurable_shiftRV (hX : ∀ n, Measurable (X n)) {m : ℕ} :
    Measurable (shiftRV X m) := by
  change Measurable (fun ω n => X (m + n) ω)
  exact measurable_pi_iff.mpr (fun n => hX (m + n))
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
