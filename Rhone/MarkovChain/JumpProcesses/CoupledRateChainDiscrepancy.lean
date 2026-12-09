/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CoupledRateChain

/-! # Exact disagreement rate at equal states of coupled chains -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem coupled_disagreement_rate_eq (A B : RateChain S) (a : S) :
    (∑ q with q.1 ≠ q.2, (A.coupled B).Q (a, a) q) =
      ∑ y ∈ univ.erase a, |A.Q a y - B.Q a y| := by
  classical
  let L (y : S) := A.Q a y - min (A.Q a y) (B.Q a y)
  let R (y : S) := B.Q a y - min (A.Q a y) (B.Q a y)
  have hterm (x y : S) :
      (if x ≠ y then (A.coupled B).Q (a, a) (x, y) else 0) =
        (if y = a ∧ x ≠ a then L x else 0) + (if x = a ∧ y ≠ a then R y else 0) := by
    by_cases hxy : x = y
    · subst y
      simp
    · have hp : (a, a) ≠ (x, y) := fun he =>
        hxy ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
      rw [ite_eq_left hxy, coupled_Q_offdiag A B hp]
      simp [coupledOffDiag, coupledSharedRate, hxy, L, R]
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [hterm, sum_add_distrib]
  have hleft (x : S) : (∑ y, if y = a ∧ x ≠ a then L x else 0) =
      if x ≠ a then L x else 0 := by
    by_cases hx : x = a <;> simp [hx]
  have hright (x : S) : (∑ y, if x = a ∧ y ≠ a then R y else 0) =
      if x = a then ∑ y ∈ univ.erase a, R y else 0 := by
    by_cases hx : x = a
    · rw [ite_eq_left hx, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp [hx, mem_erase]
    · simp [hx]
  simp only [hleft, hright, sum_ite_eq', mem_univ, ite_true]
  have he : univ.filter (fun x : S => x ≠ a) = univ.erase a := by ext x; simp
  rw [← sum_filter, he, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  dsimp [L, R]
  rcases le_total (A.Q a y) (B.Q a y) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end Rhone.MarkovChain.RateChain
