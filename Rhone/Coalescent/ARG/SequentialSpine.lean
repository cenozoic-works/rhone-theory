/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.FiniteAncestralRecord
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Finite Doob rows and retained spine factors -/

@[expose] public section

open scoped BigOperators

namespace Rhone.Coalescent.SequentialSpine

open Rhone.Probability.FiniteDivergence

variable {L Y : Type*} [Fintype L] [Fintype Y]

noncomputable def retainedRow (labels : FiniteLaw L) (R : L → FiniteLaw Y)
    (keep : L → Prop) [DecidablePred keep] (out : L × Y) : ℝ :=
  if keep out.1 then labels.mass out.1 * (R out.1).mass out.2 else 0

theorem retainedRow_sum (labels : FiniteLaw L) (R : L → FiniteLaw Y)
    (keep : L → Prop) [DecidablePred keep] :
    (∑ out, retainedRow labels R keep out) = ∑ l, if keep l then labels.mass l else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : keep l
  · simp only [retainedRow, hl, ite_true, ← Finset.mul_sum, (R l).total, mul_one]
  · simp [retainedRow, hl]

theorem injectiveLabels_mass (n k : ℕ) :
    (∑ w : Fin k → Fin n, if Function.Injective w then (1 / (n : ℝ)) ^ k else 0) =
      (n.descFactorial k : ℝ) * (1 / (n : ℝ)) ^ k := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).card =
      n.descFactorial k := by
    rw [← Fintype.card_coe]
    calc
      Fintype.card ↥(Finset.univ.filter Function.Injective) =
          Fintype.card {w : Fin k → Fin n // Function.Injective w} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight fun w => by simp
      _ = Fintype.card (Fin k ↪ Fin n) :=
        Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
      _ = n.descFactorial k := by simp [Fintype.card_embedding_eq]
  rw [hcard]

section Slots

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def slotProduct (P : J → FiniteLaw Y) : FiniteLaw (J → Y) where
  mass w := ∏ j, (P j).mass (w j)
  nonneg w := Finset.prod_nonneg fun j _ => (P j).nonneg (w j)
  total := by
    classical
    have h := Finset.sum_prod_piFinset (Finset.univ : Finset Y)
      (fun j : J => (P j).mass)
    simpa only [Fintype.piFinset_univ, (P _).total, Finset.prod_const_one] using h

noncomputable def doobRow (K h : Y → ℝ) (den : ℝ) (hden : 0 < den)
    (hk : ∀ y, 0 ≤ K y) (hh : ∀ y, 0 ≤ h y)
    (hrec : den = ∑ y, K y * h y) : FiniteLaw Y where
  mass y := K y * h y / den
  nonneg y := div_nonneg (mul_nonneg (hk y) (hh y)) hden.le
  total := by rw [← Finset.sum_div, ← hrec, div_self hden.ne']

noncomputable def forcedTrace [DecidableEq L] [DecidableEq Y] (j : L)
    (K h : Y → ℝ) (den : ℝ) (hden : 0 < den)
    (hk : ∀ y, 0 ≤ K y) (hh : ∀ y, 0 ≤ h y)
    (hrec : den = ∑ y, K y * h y) : FiniteLaw (L × Y) :=
  push (fun y => (j, y)) (doobRow K h den hden hk hh hrec)

theorem forcedTrace_mass [DecidableEq L] [DecidableEq Y] (j : L)
    (K h : Y → ℝ) (den : ℝ) (hden : 0 < den)
    (hk : ∀ y, 0 ≤ K y) (hh : ∀ y, 0 ≤ h y)
    (hrec : den = ∑ y, K y * h y) (z : L × Y) :
    (forcedTrace j K h den hden hk hh hrec).mass z =
      if z.1 = j then K z.2 * h z.2 / den else 0 := by
  simp only [forcedTrace, push]
  by_cases hj : z.1 = j
  · have heq (y : Y) : (j,y) = z ↔ y = z.2 := by
      rcases z with ⟨l, y'⟩
      simp_all
    simp [heq, hj, doobRow]
  · have hn (y : Y) : (j,y) ≠ z := fun hz => hj (congrArg Prod.fst hz).symm
    simp [hn, hj]

theorem forcedTrace_rn [DecidableEq L] [DecidableEq Y] (j : L)
    (B : FiniteLaw (L × Y)) (K : L → Y → ℝ) (h : Y → ℝ)
    (d den : ℝ) (hd : d ≠ 0) (hden : 0 < den)
    (hk : ∀ y, 0 ≤ K j y) (hh : ∀ y, 0 ≤ h y)
    (hrec : den = ∑ y, K j y * h y)
    (hB : ∀ z, B.mass z = K z.1 z.2 / d) (z : L × Y) :
    (forcedTrace j (K j) h den hden hk hh hrec).mass z =
      B.mass z * (if z.1 = j then d * h z.2 / den else 0) := by
  rw [forcedTrace_mass, hB]
  split
  · rename_i hj
    rw [hj]
    field_simp [hd, hden.ne']
  · rw [mul_zero]

end Slots

theorem forcedWord_mass_eq {T k : ℕ} (n : Fin (T + 1) → ℝ) (z : Fin T → ℝ)
    (h : Fin (T + 1) → Fin k → ℝ) (avg : ℝ)
    (hn : ∀ t, n t ≠ 0) (hh : ∀ t i, h t i ≠ 0) (havg : avg ≠ 0)
    (hend : ∀ i, h (Fin.last T) i = 1)
    (p₀ q₀ : ℝ) (p q : Fin T → ℝ) (keep : Fin T → Prop) [DecidablePred keep]
    (h₀ : q₀ = p₀ * ∏ i, h 0 i / (n 0 * avg))
    (hstep : ∀ t, q t = if keep t then
       p t * ∏ i, (n t.castSucc * z t / n t.succ) * (h t.succ i / h t.castSucc i)
       else 0) :
    q₀ * (∏ t, q t) = if ∀ t, keep t then
      ((∏ t, z t) / avg) ^ k * ((p₀ * ∏ t, p t) * (1 / n (Fin.last T)) ^ k)
      else 0 := by
  classical
  let F : Fin T → ℝ := fun t =>
    ∏ i, (n t.castSucc * z t / n t.succ) * (h t.succ i / h t.castSucc i)
  by_cases hk : ∀ t, keep t
  · have hq : (∏ t, q t) = (∏ t, p t) * ∏ t, F t := by
      simp_rw [hstep, hk, ite_true, ← Finset.prod_mul_distrib, F]
    rw [ite_eq_left hk, h₀, hq]
    calc
      _ = (p₀ * ∏ t, p t) *
          ((∏ i, h 0 i / (n 0 * avg)) * ∏ t, F t) := by ring
      _ = _ := by
        dsimp only [F]
        rw [FiniteAncestralRecord.spineFactor_eq n z h avg hn hh havg hend]
        ring
  · obtain ⟨t, ht⟩ := not_forall.mp hk
    have hzero : (∏ t, q t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hstep, ht])
    simp [hk, hzero]

end Rhone.Coalescent.SequentialSpine
