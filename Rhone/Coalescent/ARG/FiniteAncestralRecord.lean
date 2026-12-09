/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Chain
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite ancestral words from sampled terminal labels -/

@[expose] public section

open scoped BigOperators
namespace Rhone.Coalescent.FiniteAncestralRecord

open Rhone.Probability.FiniteDivergence

abbrev ParentMaps {T : ℕ} (N : Fin (T + 1) → ℕ) :=
  (t : Fin T) → Fin (N t.succ) → Fin (N t.castSucc)

abbrev Word {T : ℕ} (N : Fin (T + 1) → ℕ) (k : ℕ) :=
  (t : Fin (T + 1)) → Fin k → Fin (N t)

def trace {T k : ℕ} {N : Fin (T + 1) → ℕ} (P : ParentMaps N)
    (u : Fin k → Fin (N (Fin.last T))) : Word N k :=
  Fin.reverseInduction (motive := fun t => Fin k → Fin (N t)) u
    (fun t labels i => P t (labels i))

@[simp] theorem trace_last {T k : ℕ} {N : Fin (T + 1) → ℕ} (P : ParentMaps N)
    (u : Fin k → Fin (N (Fin.last T))) : trace P u (Fin.last T) = u := by
  simp [trace]

@[simp] theorem trace_castSucc {T k : ℕ} {N : Fin (T + 1) → ℕ} (P : ParentMaps N)
    (u : Fin k → Fin (N (Fin.last T))) (t : Fin T) (i : Fin k) :
    trace P u t.castSucc i = P t (trace P u t.succ i) := by
  simp [trace]

theorem trace_eq_of_links {T k : ℕ} {N : Fin (T + 1) → ℕ} (P : ParentMaps N)
    (w : Word N k) (hw : ∀ (t : Fin T) i, w t.castSucc i = P t (w t.succ i)) :
    trace P (w (Fin.last T)) = w := by
  funext t
  induction t using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    funext i
    rw [trace_castSucc, ih, hw]

def laterDistinct {T k : ℕ} {N : Fin (T + 1) → ℕ} (w : Word N k) : Prop :=
  ∀ t : Fin T, Function.Injective (w t.succ)

noncomputable def uniformEndpoints {n : ℕ} (hn : 0 < n) (k : ℕ) :
    FiniteLaw (Fin k → Fin n) where
  mass _ := (1 / (n : ℝ)) ^ k
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, one_div, inv_pow]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    exact mul_inv_cancel₀ (pow_ne_zero _ hn')

noncomputable def markedLaw {History : Type*} [Fintype History] {T : ℕ}
    {N : Fin (T + 1) → ℕ} (p : FiniteLaw History) (parents : History → ParentMaps N)
    (hn : 0 < N (Fin.last T)) (k : ℕ) : FiniteLaw (History × Word N k) := by
  classical
  exact push (fun a => (a.2, trace (parents a.2) a.1))
    (joinK p (fun _ => uniformEndpoints hn k))

theorem markedLaw_mass {History : Type*} [Fintype History] {T k : ℕ}
    {N : Fin (T + 1) → ℕ} (p : FiniteLaw History) (parents : History → ParentMaps N)
    (hn : 0 < N (Fin.last T)) (ω : History) (w : Word N k) :
    (markedLaw p parents hn k).mass (ω, w) =
      if trace (parents ω) (w (Fin.last T)) = w then
        p.mass ω * (1 / (N (Fin.last T) : ℝ)) ^ k else 0 := by
  classical
  let target := (w (Fin.last T), ω)
  have hpre (a : (Fin k → Fin (N (Fin.last T))) × History)
      (ha : (a.2, trace (parents a.2) a.1) = (ω, w)) : a = target := by
    have hh := (Prod.mk.inj ha).1
    have hw := (Prod.mk.inj ha).2
    have hu := congrFun hw (Fin.last T)
    rw [trace_last] at hu
    exact Prod.ext hu hh
  unfold markedLaw push
  change (∑ a : (Fin k → Fin (N (Fin.last T))) × History,
    if (a.2, trace (parents a.2) a.1) = (ω,w) then
      (joinK p fun _ => uniformEndpoints hn k).mass a else 0) = _
  rw [Finset.sum_eq_single target]
  · simp only [target, Prod.mk.injEq, true_and]
    rfl
  · intro a _ ha
    exact ite_eq_right fun h => ha (hpre a h)
  · simp

private theorem telescoping {T : ℕ} (a : Fin (T + 1) → ℝ) (ha : ∀ t, a t ≠ 0) :
    (∏ t : Fin T, a t.succ / a t.castSucc) = a (Fin.last T) / a 0 := by
  rw [Finset.prod_div_distrib, div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun t _ => ha _) (ha 0)]
  rw [mul_comm _ (a 0), mul_comm (a (Fin.last T)), ← Fin.prod_univ_succ a,
    ← Fin.prod_univ_castSucc a]

theorem spineFactor_eq {T k : ℕ} (n : Fin (T + 1) → ℝ)
    (z : Fin T → ℝ) (h : Fin (T + 1) → Fin k → ℝ) (avg : ℝ)
    (hn : ∀ t, n t ≠ 0) (hh : ∀ t i, h t i ≠ 0) (havg : avg ≠ 0)
    (hend : ∀ i, h (Fin.last T) i = 1) :
    (∏ i, h 0 i / (n 0 * avg)) *
        (∏ t : Fin T, ∏ i, (n t.castSucc * z t / n t.succ) *
          (h t.succ i / h t.castSucc i)) =
      ((∏ t, z t) / avg) ^ k * (1 / n (Fin.last T)) ^ k := by
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib, ← mul_pow]
  have line (i : Fin k) :
      h 0 i / (n 0 * avg) *
          (∏ t : Fin T, (n t.castSucc * z t / n t.succ) *
            (h t.succ i / h t.castSucc i)) =
        (∏ t, z t) / avg * (1 / n (Fin.last T)) := by
    have hc : (∏ t : Fin T, n t.castSucc * z t / n t.succ) =
        (n 0 / n (Fin.last T)) * ∏ t, z t := by
      conv_lhs => arg 2; intro t; rw [mul_div_right_comm]
      rw [Finset.prod_mul_distrib]
      have hi := telescoping (fun t => (n t)⁻¹) (fun t => inv_ne_zero (hn t))
      simp only [inv_div_inv] at hi
      rw [hi]
    rw [Finset.prod_mul_distrib, hc, telescoping (fun t => h t i) (fun t => hh t i), hend]
    field_simp [hn, hh, havg]
  simp_rw [line, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Rhone.Coalescent.FiniteAncestralRecord
