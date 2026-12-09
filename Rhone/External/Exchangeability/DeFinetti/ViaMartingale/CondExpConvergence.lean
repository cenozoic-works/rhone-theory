/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.M <- Exchangeability.DeFinetti.ViaMartingale.M, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.extreme_members_equal_on_tail <- Exchangeability.DeFinetti.ViaMartingale.extreme_members_equal_on_tail, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.𝔽 <- Exchangeability.DeFinetti.ViaMartingale.𝔽, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.condexp_convergence <- Exchangeability.DeFinetti.ViaMartingale.condexp_convergence, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean]
    Rhone.Coalescent.External.Exchangeability.DeFinetti.ViaMartingale.extreme_members_equal_on_tail_via_tower <- Exchangeability.DeFinetti.ViaMartingale.extreme_members_equal_on_tail_via_tower [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureRectangles
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.KallenbergChain
/-! # Imported exchangeability: DeFinetti / ViaMartingale / CondExpConvergence -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped MeasureTheory
open _root_.MeasureTheory
namespace Exchangeability.DeFinetti.ViaMartingale
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean: condexp_convergence”. -/
lemma condexp_convergence
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (k m : ℕ) (hk : k ≤ m)
    (B : Set α) (hB : MeasurableSet B) :
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X m) | futureFiltration X m]
      =ᵐ[μ]
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X k) | futureFiltration X m] := by
  have hmeas_eq := contractable_dist_eq hX hX_meas k m hk
  have h := Exchangeability.Probability.condexp_indicator_eq_of_pair_law_eq
    (X m) (X k) (shiftRV X (m + 1))
    (hX_meas m) (hX_meas k) (measurable_shiftRV hX_meas)
    hmeas_eq hB
  simpa [futureFiltration] using h
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean:
extreme_members_equal_on_tail_via_tower”. -/
lemma extreme_members_equal_on_tail_via_tower
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α}
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (m : ℕ) (B : Set α) (hB : MeasurableSet B) :
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X m) | tailSigma X]
      =ᵐ[μ]
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] := by
  classical
  set f_m : Ω → ℝ := (Set.indicator B (fun _ => (1 : ℝ))) ∘ X m
  set f_0 : Ω → ℝ := (Set.indicator B (fun _ => (1 : ℝ))) ∘ X 0
  have h_eq_m :
      μ[f_m | futureFiltration X m] =ᵐ[μ] μ[f_0 | futureFiltration X m] := by
    exact condexp_convergence hX hX_meas 0 m (Nat.zero_le m) B hB
  have h_cond_on_tail :
      μ[μ[f_m | futureFiltration X m] | tailSigma X]
        =ᵐ[μ]
      μ[μ[f_0 | futureFiltration X m] | tailSigma X] :=
    condExp_congr_ae h_eq_m
  have h_tower (f : Ω → ℝ) :
      μ[μ[f | futureFiltration X m] | tailSigma X] =ᵐ[μ] μ[f | tailSigma X] :=
    condExp_condExp_of_le (tailSigma_le_futureFiltration X m) (futureFiltration_le X m hX_meas)
  exact (h_tower f_m).symm.trans (h_cond_on_tail.trans (h_tower f_0))
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/DeFinetti/ViaMartingale/CondExpConvergence.lean: extreme_members_equal_on_tail”. -/
lemma extreme_members_equal_on_tail
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α}
    (hX : Contractable μ X)
    (hX_meas : ∀ n, Measurable (X n))
    (m : ℕ) (B : Set α) (hB : MeasurableSet B) :
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X m) | tailSigma X]
      =ᵐ[μ]
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ (X 0) | tailSigma X] := by
  have h_pre : ∀ n, Set.indicator B (fun _ => (1 : ℝ)) ∘ X n =
      Set.indicator (X n ⁻¹' B) (fun _ => (1 : ℝ)) := fun n => by
    ext ω; simp only [Function.comp_apply, Set.indicator]; rfl
  simp only [h_pre]
  have h_m := condExp_indicator_revFiltration_eq_tail hX hX_meas (Nat.lt_succ_self m) hB
  have h_0 := condExp_indicator_revFiltration_eq_tail hX hX_meas (Nat.zero_lt_succ m) hB
  have h_eq : μ[Set.indicator (X m ⁻¹' B) (fun _ => (1 : ℝ)) | revFiltration X (m + 1)]
      =ᵐ[μ] μ[Set.indicator (X 0 ⁻¹' B) (fun _ => (1 : ℝ)) | revFiltration X (m + 1)] := by
    simpa only [h_pre] using
      condexp_convergence hX hX_meas 0 m (Nat.zero_le m) B hB
  exact h_m.symm.trans (h_eq.trans h_0)
section reverse_martingale
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → α}
abbrev 𝔽 (m : ℕ) : MeasurableSpace Ω := futureFiltration X m
noncomputable
def M (hX_meas : ∀ n, Measurable (X n)) (k : ℕ) (B : Set α) (_hB : MeasurableSet B) :
    ℕ → Ω → ℝ :=
  fun m => Exchangeability.Probability.condExpWith μ (futureFiltration X m)
    (futureFiltration_le X m hX_meas)
    (B.indicator (fun _ => (1 : ℝ)) ∘ X k)
end reverse_martingale
end Exchangeability.DeFinetti.ViaMartingale
end
end Rhone.Coalescent.External
