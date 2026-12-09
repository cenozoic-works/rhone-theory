/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/MartingaleHelpers.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.strictMono_fin_cases <- Exchangeability.DeFinetti.MartingaleHelpers.strictMono_fin_cases, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.shiftSeq <- Exchangeability.DeFinetti.MartingaleHelpers.shiftSeq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.indicator_mul_indicator_eq_indicator_inter <- Exchangeability.DeFinetti.MartingaleHelpers.indicator_mul_indicator_eq_indicator_inter, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.measurable_shiftSeq <- Exchangeability.DeFinetti.MartingaleHelpers.measurable_shiftSeq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.indicator_nonneg <- Exchangeability.DeFinetti.MartingaleHelpers.indicator_nonneg, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.indicator_comp_preimage <- Exchangeability.DeFinetti.MartingaleHelpers.indicator_comp_preimage, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.MartingaleHelpers.orderEmbOfFin_mem <- Exchangeability.DeFinetti.MartingaleHelpers.orderEmbOfFin_mem [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/MartingaleHelpers.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean”.
-/
module
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Basic
public import Mathlib.Basic.Real.Basic
public import Rhone.External.Exchangeability.PathSpace.CylinderHelpers
/-! # Imported exchangeability: DeFinetti / MartingaleHelpers -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
namespace Exchangeability
namespace DeFinetti
namespace MartingaleHelpers
open _root_.MeasureTheory
section SequenceShift
variable {β : Type*} [MeasurableSpace β]
def shiftSeq (d : ℕ) (f : ℕ → β) : ℕ → β := fun n => f (n + d)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean:
measurable_shiftSeq”. -/
@[fun_prop]
lemma measurable_shiftSeq {d : ℕ} :
    Measurable (shiftSeq (β := β) d) := by
  unfold shiftSeq; fun_prop
end SequenceShift
section FinsetOrder
open Finset
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean:
orderEmbOfFin_mem”. -/
lemma orderEmbOfFin_mem {s : Finset ℕ} {i : Fin s.card} :
    s.orderEmbOfFin rfl i ∈ s := by
  classical
  simp [Finset.orderEmbOfFin_mem (s := s) (h := rfl) i]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean:
strictMono_fin_cases”. -/
lemma strictMono_fin_cases
    {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) {a : ℕ}
    (ha : ∀ i, a < f i) :
    StrictMono (Fin.cases a (fun i => f i)) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => simpa using ha j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have : (Fin.succ i : Fin (n + 1)).1 < 0 := Fin.lt_def.mp hij
      exact absurd this (Nat.not_lt.mpr (Nat.zero_le _))
    | succ j =>
      have hij' : i < j := (Fin.succ_lt_succ_iff).1 hij
      simpa using hf hij'
end FinsetOrder
section IndicatorAlgebra
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean:
indicator_mul_indicator_eq_indicator_inter”. -/
lemma indicator_mul_indicator_eq_indicator_inter
    {Ω : Type*} [MeasurableSpace Ω]
    (A B : Set Ω) (c d : ℝ) :
    (A.indicator (fun _ => c)) * (B.indicator (fun _ => d))
      = (A ∩ B).indicator (fun _ => c * d) := by
  ext ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;>
    simp [Set.indicator, hA, hB, Set.mem_inter_iff]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean:
indicator_comp_preimage”. -/
lemma indicator_comp_preimage
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (f : Ω → α) (B : Set α) (c : ℝ) :
    (B.indicator (fun _ => c)) ∘ f = (f ⁻¹' B).indicator (fun _ => c) := by
  ext ω
  simp only [Function.comp_apply, Set.indicator, Set.mem_preimage]
  rfl
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/MartingaleHelpers.lean:
indicator_nonneg”. -/
lemma indicator_nonneg
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Set Ω) (c : ℝ) (hc : 0 ≤ c) (ω : Ω) :
    0 ≤ A.indicator (fun _ => c) ω := by
  by_cases h : ω ∈ A
  · simp [Set.indicator, h, hc]
  · simp [Set.indicator, h]
end IndicatorAlgebra
end MartingaleHelpers
end DeFinetti
end Exchangeability
end
end Rhone.Coalescent.External
