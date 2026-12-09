/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/TimeReversalCrossing.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.timeReversal_crossing_bound <- timeReversal_crossing_bound, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TimeReversalCrossing.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.TimeReversalCrossing.0.Rhone.Coalescent.External.lowerCrossingTime_lt_upperCrossingTime_succ' <- _private.Exchangeability.Probability.TimeReversalCrossing.0.lowerCrossingTime_lt_upperCrossingTime_succ', [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TimeReversalCrossing.lean]
    Rhone.Coalescent.External.revProcess <- revProcess, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TimeReversalCrossing.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.TimeReversalCrossing.0.Rhone.Coalescent.External.timeReversal_crossing_bound_strong <- _private.Exchangeability.Probability.TimeReversalCrossing.0.timeReversal_crossing_bound_strong, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TimeReversalCrossing.lean]
    Rhone.Coalescent.External.negProcess <- negProcess [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/TimeReversalCrossing.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/TimeReversalCrossing.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Mathlib.Probability.Martingale.Upcrossing
/-! # Imported exchangeability: Probability / TimeReversalCrossing -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory
open scoped ENNReal
def negProcess {Ω : Type*} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => -X n ω
def revProcess {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) : ℕ → Ω → ℝ :=
  fun n ω => X (N - n) ω
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/TimeReversalCrossing.lean:
lowerCrossingTime_lt_upperCrossingTime_succ'”. -/
private lemma lowerCrossingTime_lt_upperCrossingTime_succ' {Ω : Type*} {a b : ℝ} {f : ℕ → Ω → ℝ}
    {N n : ℕ} {ω : Ω} (hab : a < b)
    (h : upperCrossingTime a b f N (n + 1) ω < N) :
    lowerCrossingTime a b f N n ω < upperCrossingTime a b f N (n + 1) ω := by
  have h_neq : upperCrossingTime a b f N (n + 1) ω ≠ N := Nat.ne_of_lt h
  have h_le : lowerCrossingTime a b f N n ω ≤ upperCrossingTime a b f N (n + 1) ω :=
    lowerCrossingTime_le_upperCrossingTime_succ
  by_contra hge
  push Not at hge
  have h_eq : lowerCrossingTime a b f N n ω = upperCrossingTime a b f N (n + 1) ω :=
    le_antisymm h_le hge
  have h_neq' : lowerCrossingTime a b f N n ω ≠ N := h_eq ▸ h_neq
  have h_le_a := stoppedValue_lowerCrossingTime (f := f) h_neq'
  have h_ge_b := stoppedValue_upperCrossingTime (f := f) h_neq
  simp only [stoppedValue] at h_le_a h_ge_b
  rw [h_eq] at h_le_a
  linarith
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/TimeReversalCrossing.lean: timeReversal_crossing_bound_strong”. -/
private lemma timeReversal_crossing_bound_strong
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (hab : a < b) (N k m : ℕ) (ω : Ω)
    (hm : m ≤ k)
    (h_k : upperCrossingTime a b X N k ω < N) :
    upperCrossingTime (-b) (-a) (negProcess (revProcess X N)) (N+1) m ω
      ≤ N - lowerCrossingTime a b X N (k - m) ω := by
  set Y := negProcess (revProcess X N) with hY_def
  have h_j : ∀ j ≤ k, upperCrossingTime a b X N j ω < N := by
    intro j hj
    calc upperCrossingTime a b X N j ω
        ≤ upperCrossingTime a b X N k ω := upperCrossingTime_mono hj
      _ < N := h_k
  have h_τ_lt : ∀ j < k, lowerCrossingTime a b X N j ω < N := by
    intro j hj
    have h_j1 : j + 1 ≤ k := hj
    have h_uct : upperCrossingTime a b X N (j+1) ω < N := h_j (j+1) h_j1
    exact lt_trans (lowerCrossingTime_lt_upperCrossingTime_succ' hab h_uct) h_uct
  induction m with
  | zero =>
    simp only [upperCrossingTime_zero, Nat.sub_zero]
    exact Nat.zero_le _
  | succ m' ih =>
    have hm'_lt_k : m' < k := Nat.lt_of_succ_le hm
    have hm' : m' ≤ k := Nat.le_of_lt hm'_lt_k
    set j := k - m' with hj_def
    have hj_pos : 1 ≤ j := by omega
    have hj_le_k : j ≤ k := Nat.sub_le k m'
    have h_km1_eq : k - (m' + 1) = j - 1 := by omega
    have ih' := ih hm'
    set σ := upperCrossingTime a b X N j ω with hσ_def
    set τ := lowerCrossingTime a b X N (j-1) ω with hτ_def
    have hσ_lt_N : σ < N := h_j j hj_le_k
    have hτ_lt_N : τ < N := by
      have h : j - 1 < k := by omega
      exact h_τ_lt (j-1) h
    have hτ_lt_σ : τ < σ := by
      have h_j_eq : j = (j - 1) + 1 := by omega
      have h_uct_lt : upperCrossingTime a b X N ((j - 1) + 1) ω < N := by
        simp only [← h_j_eq]; exact hσ_lt_N
      have := lowerCrossingTime_lt_upperCrossingTime_succ' hab h_uct_lt
      simp only [← hτ_def, ← hσ_def, ← h_j_eq] at this
      exact this
    rw [h_km1_eq]
    have h_neq_σ : σ ≠ N := Nat.ne_of_lt hσ_lt_N
    have h_neq_τ : τ ≠ N := Nat.ne_of_lt hτ_lt_N
    have hX_σ_ge_b : b ≤ X σ ω := by
      have h_j_eq : j = (j - 1) + 1 := by omega
      have h_neq_σ' : upperCrossingTime a b X N ((j - 1) + 1) ω ≠ N := by
        simp only [← h_j_eq]
        exact h_neq_σ
      have := stoppedValue_upperCrossingTime (f := X) (n := j - 1) h_neq_σ'
      simp only [stoppedValue, ← h_j_eq] at this
      exact this
    have hX_τ_le_a : X τ ω ≤ a := by
      have hh := stoppedValue_lowerCrossingTime (f := X) (n := j - 1) h_neq_τ
      change X τ ω ≤ a at hh
      exact hh
    have hY_Nσ_le_negb : Y (N - σ) ω ≤ -b := by
      simp only [hY_def, negProcess, revProcess, Nat.sub_sub_self (Nat.le_of_lt hσ_lt_N)]
      linarith
    have hY_Nτ_ge_nega : Y (N - τ) ω ≥ -a := by
      simp only [hY_def, negProcess, revProcess, Nat.sub_sub_self (Nat.le_of_lt hτ_lt_N)]
      linarith
    have h_lct_ge : lowerCrossingTime a b X N j ω ≥ σ := by
      simpa [lowerCrossingTime, hσ_def] using le_hittingBtwn (Nat.le_of_lt hσ_lt_N) ω
    have h_uct_le_Nσ : upperCrossingTime (-b) (-a) Y (N+1) m' ω ≤ N - σ := by
      calc upperCrossingTime (-b) (-a) Y (N+1) m' ω
          ≤ N - lowerCrossingTime a b X N j ω := ih'
        _ ≤ N - σ := Nat.sub_le_sub_left h_lct_ge N
    have h_Nσ_le_N1 : N - σ ≤ N + 1 := Nat.le_succ_of_le (Nat.sub_le N σ)
    have hY_Nσ_in_Iic : Y (N - σ) ω ∈ Set.Iic (-b) := hY_Nσ_le_negb
    have h_lctY_le_Nσ : lowerCrossingTime (-b) (-a) Y (N+1) m' ω ≤ N - σ := by
      simpa [lowerCrossingTime] using
        hittingBtwn_le_of_mem h_uct_le_Nσ h_Nσ_le_N1 hY_Nσ_in_Iic
    have hNσ_lt_Nτ : N - σ < N - τ := Nat.sub_lt_sub_left hτ_lt_N hτ_lt_σ
    have h_lctY_le_Nτ : lowerCrossingTime (-b) (-a) Y (N+1) m' ω ≤ N - τ :=
      Nat.le_of_lt (lt_of_le_of_lt h_lctY_le_Nσ hNσ_lt_Nτ)
    have h_Nτ_le_N1 : N - τ ≤ N + 1 := Nat.le_succ_of_le (Nat.sub_le N τ)
    have hY_Nτ_in_Ici : Y (N - τ) ω ∈ Set.Ici (-a) := hY_Nτ_ge_nega
    calc upperCrossingTime (-b) (-a) Y (N+1) (m'+1) ω
        = hittingBtwn Y (Set.Ici (-a)) (lowerCrossingTime (-b) (-a) Y (N+1) m' ω) (N+1) ω := by
          simp only [upperCrossingTime, lowerCrossingTime]; rfl
      _ ≤ N - τ := hittingBtwn_le_of_mem h_lctY_le_Nτ h_Nτ_le_N1 hY_Nτ_in_Ici
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/TimeReversalCrossing.lean: timeReversal_crossing_bound”. -/
lemma timeReversal_crossing_bound
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (hab : a < b) (N k : ℕ) (ω : Ω)
    (h_k : upperCrossingTime a b X N k ω < N) :
    upperCrossingTime (-b) (-a) (negProcess (revProcess X N)) (N+1) k ω ≤ N := by
  have h := timeReversal_crossing_bound_strong X a b hab N k k ω le_rfl h_k
  exact le_trans (by simpa using h) (Nat.sub_le N _)
end Rhone.Coalescent.External
