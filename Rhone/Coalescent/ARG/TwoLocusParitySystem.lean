/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The killed two-locus parity-count system -/

@[expose] public section

namespace Rhone.Coalescent.ParityCount

open Finset

abbrev State := ℕ × ℕ × ℕ

def leftCount (s : State) := s.1 + s.2.2

def rightCount (s : State) := s.2.1 + s.2.2

def inBox (N : ℕ) (s : State) : Prop :=
  leftCount s ≤ N ∧ rightCount s ≤ N ∧ Even (leftCount s) ∧ Even (rightCount s)

def transitions (s : State) (j : Fin 7) : State :=
  let (u,v,w) := s
  match j with
  | 0 => (u-2, v, w)
  | 1 => (u, v-2, w)
  | 2 => (u, v, w-2)
  | 3 => (u-1,v-1,w+1)
  | 4 => (u-1,v+1,w-1)
  | 5 => (u+1,v-1,w-1)
  | 6 => (u+1,v+1,w-1)

def active (s : State) (j : Fin 7) : Prop :=
  let (u,v,w) := s
  match j with
  | 0 => 2 ≤ u
  | 1 => 2 ≤ v
  | 2 => 2 ≤ w
  | 3 => 1 ≤ u ∧ 1 ≤ v
  | 4 => 1 ≤ u ∧ 1 ≤ w
  | 5 => 1 ≤ v ∧ 1 ≤ w
  | 6 => 1 ≤ w

noncomputable def rate (ρ : ℝ) (s : State) (j : Fin 7) : ℝ :=
  let (u,v,w) := s
  match j with
  | 0 => (u.choose 2 : ℝ)
  | 1 => (v.choose 2 : ℝ)
  | 2 => (w.choose 2 : ℝ)
  | 3 => (u : ℝ) * v
  | 4 => (u : ℝ) * w
  | 5 => (v : ℝ) * w
  | 6 => ρ * w / 2

noncomputable def cost (a b : ℝ) (s : State) : ℝ :=
  (a * leftCount s + b * rightCount s) / 2

theorem rate_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (s : State) (j : Fin 7) :
    0 ≤ rate ρ s j := by
  rcases s with ⟨u,v,w⟩
  fin_cases j <;> unfold rate <;> positivity

theorem active_of_rate_ne_zero {ρ : ℝ} {s : State} {j : Fin 7} (h : rate ρ s j ≠ 0) :
    active s j := by
  rcases s with ⟨u,v,w⟩
  fin_cases j <;> simp [active, rate, Nat.choose_eq_zero_iff] at h ⊢ <;> omega

theorem inBox_transitions {N : ℕ} {s : State} (h : inBox N s)
    {j : Fin 7} (ha : active s j) : inBox N (transitions s j) := by
  rcases s with ⟨u,v,w⟩
  fin_cases j <;>
    simp [active, transitions, inBox, leftCount, rightCount, Nat.even_iff] at h ha ⊢ <;> omega

theorem cost_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : State}
    (h : s ≠ (0, 0, 0)) : 0 < cost a b s := by
  rcases s with ⟨u,v,w⟩
  have hn : 0 < u + w ∨ 0 < v + w := by
    by_contra hn
    push Not at hn
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    have hw : w = 0 := by omega
    exact h (by simp [hu, hv, hw])
  unfold cost leftCount rightCount
  rcases hn with hn | hn
  · have hA : 0 < ((u + w : ℕ) : ℝ) := by exact_mod_cast hn
    positivity
  · have hB : 0 < ((v + w : ℕ) : ℝ) := by exact_mod_cast hn
    positivity

noncomputable def generator (ρ : ℝ) (f : State → ℝ) (s : State) : ℝ :=
  ∑ j : Fin 7, rate ρ s j * (f (transitions s j) - f s)

def IsSolution (N : ℕ) (ρ a b : ℝ) (f : State → ℝ) : Prop :=
  f (0, 0, 0) = 1 ∧ ∀ s, inBox N s → generator ρ f s = cost a b s * f s

theorem solution_unique {N : ℕ} {ρ a b : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) (hb : 0 < b)
    {f g : State → ℝ} (hf : IsSolution N ρ a b f) (hg : IsSolution N ρ a b g) :
    ∀ s, inBox N s → f s = g s := by
  classical
  let D : Finset State := ((range (N+1) ×ˢ range (N+1) ×ˢ range (N+1))).filter (inBox N)
  have hD (t : State) : t ∈ D ↔ inBox N t := by
    rcases t with ⟨u,v,w⟩
    simp only [D, mem_filter, mem_product, mem_range, and_iff_right_iff_imp, inBox,
      leftCount, rightCount]
    omega
  have h0 : (0, 0, 0) ∈ D := (hD _).mpr (by simp [inBox, leftCount, rightCount])
  let d (t : State) := f t - g t
  obtain ⟨s, hs, hmax⟩ := D.exists_max_image (fun t => |d t|) ⟨(0, 0, 0),h0⟩
  have hs' := (hD s).mp hs
  have hG : generator ρ d s = cost a b s * d s := by
    unfold generator d
    simp_rw [show ∀ j : Fin 7, rate ρ s j *
      (f (transitions s j) - g (transitions s j) - (f s - g s)) =
      rate ρ s j * (f (transitions s j) - f s) -
        rate ρ s j * (g (transitions s j) - g s) by intro j; ring]
    rw [sum_sub_distrib]
    change generator ρ f s - generator ρ g s = _
    rw [hf.2 s hs', hg.2 s hs']
    ring
  have hz : d s = 0 := by
    by_cases h0s : s = (0, 0, 0)
    · simp [d, h0s, hf.1, hg.1]
    have hcost := cost_pos ha hb h0s
    let Q := ∑ j : Fin 7, rate ρ s j
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => rate_nonneg hρ s j
    have hval : (Q + cost a b s) * d s = ∑ j : Fin 7, rate ρ s j * d (transitions s j) := by
      unfold generator at hG
      simp_rw [mul_sub] at hG
      rw [sum_sub_distrib, ← Finset.sum_mul] at hG
      change (∑ j : Fin 7, rate ρ s j * d (transitions s j)) - Q * d s = _ at hG
      linarith
    have hbound : (Q + cost a b s) * |d s| ≤ Q * |d s| := calc
      _ = |∑ j : Fin 7, rate ρ s j * d (transitions s j)| := by
        rw [← hval, abs_mul, abs_of_nonneg (add_nonneg hQ hcost.le)]
      _ ≤ ∑ j : Fin 7, |rate ρ s j * d (transitions s j)| := abs_sum_le_sum_abs _ _
      _ ≤ Q * |d s| := by
        unfold Q
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        have hr := rate_nonneg hρ s j
        rw [abs_mul, abs_of_nonneg hr]
        by_cases hne : rate ρ s j = 0
        · simp [hne]
        exact mul_le_mul_of_nonneg_left (hmax _ ((hD _).mpr
          (inBox_transitions hs' (active_of_rate_ne_zero hne)))) hr
    by_contra hne
    have hp := mul_pos hcost (abs_pos.mpr hne)
    linarith
  intro t ht
  have h := hmax t ((hD t).mpr ht)
  rw [hz, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Rhone.Coalescent.ParityCount
