/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic

/-! # Le Cam's inequality -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

/-- Source: tsybakov2009, ch. 2. -/
theorem le_cam {α : Type*} [Fintype α] (q p : FiniteLaw α) :
    tv q p ≤ Real.sqrt (1 - bc q p ^ 2) := by
  classical
  set f : α → ℝ := fun x => |Real.sqrt (q.mass x) - Real.sqrt (p.mass x)| with hf
  set g : α → ℝ := fun x => Real.sqrt (q.mass x) + Real.sqrt (p.mass x) with hg
  have hgnn : ∀ x, 0 ≤ g x := fun x => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfg : ∀ x, f x * g x = |q.mass x - p.mass x| := by
    intro x
    have h1 : Real.sqrt (q.mass x) ^ 2 = q.mass x := Real.sq_sqrt (q.nonneg x)
    have h2 : Real.sqrt (p.mass x) ^ 2 = p.mass x := Real.sq_sqrt (p.nonneg x)
    have hdiff : (Real.sqrt (q.mass x) - Real.sqrt (p.mass x)) * (Real.sqrt (q.mass x) + Real.sqrt
        (p.mass x))
        = q.mass x - p.mass x := by nlinarith [h1, h2]
    rw [hf, hg, ← hdiff, abs_mul, abs_of_nonneg (hgnn x)]
  have hCS : (∑ x, f x * g x) ^ 2 ≤ (∑ x, f x ^ 2) * ∑ x, g x ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hf2 : ∀ x, f x ^ 2 = q.mass x - 2 * Real.sqrt (q.mass x * p.mass x) + p.mass x := by
    intro x
    have h1 : Real.sqrt (q.mass x) ^ 2 = q.mass x := Real.sq_sqrt (q.nonneg x)
    have h2 : Real.sqrt (p.mass x) ^ 2 = p.mass x := Real.sq_sqrt (p.nonneg x)
    have h3 : Real.sqrt (q.mass x * p.mass x) = Real.sqrt (q.mass x) * Real.sqrt (p.mass x) :=
      Real.sqrt_mul (q.nonneg x) (p.mass x)
    rw [hf, sq_abs]
    nlinarith [h1, h2, h3]
  have hg2 : ∀ x, g x ^ 2 = q.mass x + 2 * Real.sqrt (q.mass x * p.mass x) + p.mass x := by
    intro x
    have h1 : Real.sqrt (q.mass x) ^ 2 = q.mass x := Real.sq_sqrt (q.nonneg x)
    have h2 : Real.sqrt (p.mass x) ^ 2 = p.mass x := Real.sq_sqrt (p.nonneg x)
    have h3 : Real.sqrt (q.mass x * p.mass x) = Real.sqrt (q.mass x) * Real.sqrt (p.mass x) :=
      Real.sqrt_mul (q.nonneg x) (p.mass x)
    rw [hg]
    nlinarith [h1, h2, h3]
  have hsumf2 : (∑ x, f x ^ 2) = 2 - 2 * bc q p := by
    simp_rw [hf2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, q.total, p.total]
    unfold bc
    ring
  have hsumg2 : (∑ x, g x ^ 2) = 2 + 2 * bc q p := by
    simp_rw [hg2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      q.total, p.total]
    unfold bc
    ring
  have hsumfg : (∑ x, f x * g x) = 2 * tv q p := by
    simp_rw [hfg]
    unfold tv
    ring
  rw [hsumfg, hsumf2, hsumg2] at hCS
  have hfactor : (2 - 2 * bc q p) * (2 + 2 * bc q p) = 4 * (1 - bc q p ^ 2) := by ring
  rw [hfactor] at hCS
  have htv2 : tv q p ^ 2 ≤ 1 - bc q p ^ 2 := by nlinarith [hCS]
  have htvnn : 0 ≤ tv q p := by
    unfold tv
    have : 0 ≤ ∑ x, |q.mass x - p.mass x| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
    linarith
  calc tv q p = Real.sqrt (tv q p ^ 2) := (Real.sqrt_sq htvnn).symm
    _ ≤ Real.sqrt (1 - bc q p ^ 2) := Real.sqrt_le_sqrt htv2

end Rhone.Probability.FiniteDivergence
