/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic

/-! # Gibbs' inequality -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

theorem gibbs {α : Type*} [Fintype α] (q p : FiniteLaw α) (hac : AbsCont q p) :
    0 ≤ kl q p := by
  have hterm : ∀ x ∈ (Finset.univ : Finset α),
      q.mass x - p.mass x ≤ q.mass x * Real.log (q.mass x / p.mass x) := by
    intro x _
    rcases (p.nonneg x).lt_or_eq with hppos | hp0
    · rcases (q.nonneg x).lt_or_eq with hqpos | hq0
      · have htpos : 0 < p.mass x / q.mass x := div_pos hppos hqpos
        have hlog : Real.log (p.mass x / q.mass x) ≤ p.mass x / q.mass x - 1 :=
          Real.log_le_sub_one_of_pos htpos
        have hlog' : Real.log (q.mass x / p.mass x) = - Real.log (p.mass x / q.mass x) := by
          rw [← Real.log_inv, inv_div]
        have hmul : q.mass x * Real.log (p.mass x / q.mass x) ≤ q.mass x * (p.mass x / q.mass x -
            1) :=
          mul_le_mul_of_nonneg_left hlog hqpos.le
        have hqdiv : q.mass x * (p.mass x / q.mass x) = p.mass x := by
          field_simp
        have hexpand : q.mass x * (p.mass x / q.mass x - 1) = p.mass x - q.mass x := by
          rw [mul_sub, hqdiv, mul_one]
        rw [hlog', mul_neg]
        rw [hexpand] at hmul
        linarith
      · simp only [← hq0, zero_mul, zero_sub]
        linarith [hppos]
    · have hq0 : q.mass x = 0 := hac x hp0.symm
      simp [hq0, hp0.symm]
  calc (0:ℝ) = (∑ x, q.mass x) - (∑ x, p.mass x) := by rw [q.total, p.total]; ring
    _ = ∑ x, (q.mass x - p.mass x) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ x, q.mass x * Real.log (q.mass x / p.mass x) := Finset.sum_le_sum hterm
    _ = kl q p := rfl

end Rhone.Probability.FiniteDivergence
