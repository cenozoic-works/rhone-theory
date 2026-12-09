/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/Martingale/Crossings/Pathwise.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: _private.Rhone.Coalescent.External.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Rhone.Coalescent.External.Exchangeability.Probability.upperCrossingTime_lt_imp_index_lt <- _private.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Exchangeability.Probability.upperCrossingTime_lt_imp_index_lt, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.downcrossingsBefore <- Exchangeability.Probability.downcrossingsBefore, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.up_neg_flip_eq_down <- Exchangeability.Probability.up_neg_flip_eq_down, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Rhone.Coalescent.External.Exchangeability.Probability.upperCrossingTime_congr <- _private.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Exchangeability.Probability.upperCrossingTime_congr, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.upBefore_le_downBefore_rev_succ <- Exchangeability.Probability.upBefore_le_downBefore_rev_succ, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Rhone.Coalescent.External.Exchangeability.Probability.down_neg_flip_eq_up <- _private.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Exchangeability.Probability.down_neg_flip_eq_up, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.upcrossingsBefore_congr <- Exchangeability.Probability.upcrossingsBefore_congr, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Rhone.Coalescent.External.Exchangeability.Probability.hitting_congr <- _private.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Exchangeability.Probability.hitting_congr, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.downcrossings <- Exchangeability.Probability.downcrossings, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Rhone.Coalescent.External.Exchangeability.Probability.negProcess_negProcess <- _private.Exchangeability.Probability.Martingale.Crossings.Pathwise.0.Exchangeability.Probability.negProcess_negProcess [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Crossings/Pathwise.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/Martingale/Crossings/Pathwise.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Rhone.External.Exchangeability.Probability.TimeReversalCrossing
/-! # Imported exchangeability: Probability / Martingale / Crossings / Pathwise -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.Filter _root_.MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
open scoped _root_.MeasureTheory ProbabilityTheory Topology
open _root_.MeasureTheory _root_.Filter _root_.Set Function
namespace Exchangeability.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {𝔽 : ℕ → MeasurableSpace Ω}
noncomputable def downcrossingsBefore {Ω : Type*} (a b : ℝ) (X : ℕ → Ω → ℝ) (N : ℕ) : Ω → ℕ :=
  upcrossingsBefore (-b) (-a) (negProcess X) N
noncomputable def downcrossings {Ω : Type*} (a b : ℝ) (X : ℕ → Ω → ℝ) : Ω → ℝ≥0∞ :=
  fun ω => ⨆ N, ((downcrossingsBefore a b X N ω : ℕ) : ℝ≥0∞)
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: up_neg_flip_eq_down”. -/
lemma up_neg_flip_eq_down {Ω : Type*} (a b : ℝ) (X : ℕ → Ω → ℝ) :
  upcrossings (-b) (-a) (negProcess X) = downcrossings a b X := rfl
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: negProcess_negProcess”. -/
@[simp] private lemma negProcess_negProcess {Ω : Type*} (X : ℕ → Ω → ℝ) :
    negProcess (negProcess X) = X := by ext; simp [negProcess]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: down_neg_flip_eq_up”. -/
private lemma down_neg_flip_eq_up {Ω : Type*} (a b : ℝ) (X : ℕ → Ω → ℝ) :
  downcrossings (-b) (-a) (negProcess X) = upcrossings a b X := by
  unfold downcrossings downcrossingsBefore upcrossings; simp
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: hitting_congr”. -/
private lemma hitting_congr {Ω β : Type*} {u v : ℕ → Ω → β} {s : Set β} {n m : ℕ} {ω : Ω}
    (h : ∀ k, n ≤ k → k ≤ m → u k ω = v k ω) :
    MeasureTheory.hittingBtwn u s n m ω = MeasureTheory.hittingBtwn v s n m ω := by
  simp only [MeasureTheory.hittingBtwn]
  by_cases hex : ∃ j ∈ Set.Icc n m, u j ω ∈ s
  · have hex' : ∃ j ∈ Set.Icc n m, v j ω ∈ s := by
      obtain ⟨j, hj, hj_mem⟩ := hex
      refine ⟨j, hj, ?_⟩
      rw [← h j hj.1 hj.2]
      exact hj_mem
    simp only [ite_eq_left hex, ite_eq_left hex']
    congr 1
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ⟨hk_Icc, hk_mem⟩
      refine ⟨hk_Icc, ?_⟩
      rw [← h k hk_Icc.1 hk_Icc.2]
      exact hk_mem
    · intro ⟨hk_Icc, hk_mem⟩
      refine ⟨hk_Icc, ?_⟩
      rw [h k hk_Icc.1 hk_Icc.2]
      exact hk_mem
  · have hex' : ¬∃ j ∈ Set.Icc n m, v j ω ∈ s := by
      intro ⟨j, hj, hj_mem⟩
      apply hex
      refine ⟨j, hj, ?_⟩
      rw [h j hj.1 hj.2]
      exact hj_mem
    simp only [ite_eq_right hex, ite_eq_right hex']
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: upperCrossingTime_congr”. -/
private lemma upperCrossingTime_congr {Ω : Type*} {a b : ℝ} {f g : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (h : ∀ n ≤ N, f n ω = g n ω) :
    ∀ k, MeasureTheory.upperCrossingTime a b f N k ω = MeasureTheory.upperCrossingTime a b g N k
        ω := by
  intro k
  induction k with
  | zero =>
    simp [MeasureTheory.upperCrossingTime_zero]
  | succ n ih =>
    simp only [MeasureTheory.upperCrossingTime_succ_eq]
    have lct_eq : MeasureTheory.lowerCrossingTime a b f N n ω =
                  MeasureTheory.lowerCrossingTime a b g N n ω := by
      simp only [MeasureTheory.lowerCrossingTime]
      rw [ih]
      apply hitting_congr
      intros k hk_lb hk_ub
      exact h k hk_ub
    rw [lct_eq]
    apply hitting_congr
    intros k hk_lb hk_ub
    exact h k hk_ub
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: upcrossingsBefore_congr”. -/
lemma upcrossingsBefore_congr {Ω : Type*} {a b : ℝ} {f g : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (h : ∀ n ≤ N, f n ω = g n ω) :
    upcrossingsBefore a b f N ω = upcrossingsBefore a b g N ω := by
  simp [upcrossingsBefore, upperCrossingTime_congr h]
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: upperCrossingTime_lt_imp_index_lt”.
-/
private lemma upperCrossingTime_lt_imp_index_lt {Ω : Type*} {a b : ℝ} {f : ℕ → Ω → ℝ} {N : ℕ} {n
    : ℕ} {ω : Ω}
    (hab : a < b) (h : upperCrossingTime a b f N n ω < N) :
    n < N := by
  suffices h_le : n ≤ upperCrossingTime a b f N n ω by omega
  induction n with
  | zero =>
    simp only [upperCrossingTime_zero, Pi.bot_apply, bot_eq_zero', le_refl]
  | succ n ih =>
    have h_neN : upperCrossingTime a b f N (n + 1) ω ≠ N := ne_of_lt h
    have h_strict : upperCrossingTime a b f N n ω < upperCrossingTime a b f N (n + 1) ω :=
      upperCrossingTime_lt_succ hab h_neN
    have h_n_lt : upperCrossingTime a b f N n ω < N := lt_trans h_strict h
    have ih_n : n ≤ upperCrossingTime a b f N n ω := ih h_n_lt
    omega
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Crossings/Pathwise.lean: upBefore_le_downBefore_rev_succ”.
-/
lemma upBefore_le_downBefore_rev_succ
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (hab : a < b) (N : ℕ) :
    (fun ω => upcrossingsBefore a b X N ω)
      ≤ (fun ω => downcrossingsBefore a b (revProcess X N) (N + 1) ω) := by
  classical
  intro ω
  simp only [downcrossingsBefore, upcrossingsBefore]
  by_cases hN : N = 0
  · simp [hN]
  by_cases hemp : {n | upperCrossingTime a b X N n ω < N}.Nonempty
  · have hbdd1 : BddAbove {n | upperCrossingTime a b X N n ω < N} := by
      use N
      simp only [mem_upperBounds, Set.mem_ofPred_eq]
      intro n hn
      exact Nat.le_of_lt (upperCrossingTime_lt_imp_index_lt hab hn)
    have hbdd2 : BddAbove {n | upperCrossingTime (-b) (-a) (negProcess (revProcess X N)) (N+1) n
        ω < N+1} := by
      use N + 1
      simp only [mem_upperBounds, Set.mem_ofPred_eq]
      intro n hn
      exact Nat.le_of_lt (upperCrossingTime_lt_imp_index_lt (by linarith) hn)
    have hsub : {n | upperCrossingTime a b X N n ω < N} ⊆
                {n | upperCrossingTime (-b) (-a) (negProcess (revProcess X N)) (N+1) n ω < N+1}
                    := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn ⊢
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n with
        | 0 =>
          simp only [upperCrossingTime_zero]
          exact Nat.zero_lt_succ N
        | k + 1 =>
          have h_bound : upperCrossingTime (-b) (-a)
              (negProcess (revProcess X N)) (N+1) (k+1) ω ≤ N :=
            timeReversal_crossing_bound X a b hab N (k+1) ω hn
          exact Nat.lt_succ_of_le h_bound
    exact csSup_le_csSup hbdd2 hemp hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp]
end Exchangeability.Probability
end
end Rhone.Coalescent.External
