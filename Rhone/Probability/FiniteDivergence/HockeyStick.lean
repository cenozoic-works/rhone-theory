/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic

/-! # Hockey-stick divergence bound on a test -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α : Type*} [Fintype α]

theorem hockey_stick (q p : FiniteLaw α) (ε : ℝ) (φ : α → ℝ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    ∑ x, φ x * q.mass x
      ≤ Real.exp ε * ∑ x, φ x * p.mass x + ∑ x, max (q.mass x - Real.exp ε * p.mass x) 0 := by
  have hpt : ∀ x, φ x * q.mass x
      ≤ Real.exp ε * (φ x * p.mass x) + max (q.mass x - Real.exp ε * p.mass x) 0 := by
    intro x
    have hmax : φ x * (q.mass x - Real.exp ε * p.mass x) ≤ max (q.mass x - Real.exp ε * p.mass x) 0
        := by
      rcases le_total 0 (q.mass x - Real.exp ε * p.mass x) with hd | hd
      · rw [max_eq_left hd]
        calc φ x * (q.mass x - Real.exp ε * p.mass x) ≤ 1 * (q.mass x - Real.exp ε * p.mass x) :=
              mul_le_mul_of_nonneg_right (h1 x) hd
          _ = q.mass x - Real.exp ε * p.mass x := one_mul _
      · rw [max_eq_right hd]
        exact mul_nonpos_of_nonneg_of_nonpos (h0 x) hd
    have hexp : φ x * (q.mass x - Real.exp ε * p.mass x)
        = φ x * q.mass x - Real.exp ε * (φ x * p.mass x) := by ring
    linarith
  calc ∑ x, φ x * q.mass x
      ≤ ∑ x, (Real.exp ε * (φ x * p.mass x) + max (q.mass x - Real.exp ε * p.mass x) 0) :=
        Finset.sum_le_sum (fun x _ => hpt x)
    _ = Real.exp ε * ∑ x, φ x * p.mass x + ∑ x, max (q.mass x - Real.exp ε * p.mass x) 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

end Rhone.Probability.FiniteDivergence
