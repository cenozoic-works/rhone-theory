/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.InbreedingWindow

/-! # Distinct ancestors of a sampled pair across a changing Wright–Fisher census -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.WrightFisherInbreedingWindow

open Finset

/-- Survival of two specified terminal copies through the actual backward parent
draws. Two different children have independent uniform parents. Once the labels
coincide there is just one ancestral copy. -/
def pedigreeSurvival (M : ℕ → ℕ) :
    (t : ℕ) → Fin (M t) → Fin (M t) → ℝ
  | 0, i, j => if i = j then 0 else 1
  | t + 1, i, j => if i = j then 0 else
      (∑ a : Fin (M t), ∑ b : Fin (M t), pedigreeSurvival M t a b) / (M t : ℝ) ^ 2

private theorem uniform_distinct_parent_average {k : ℕ} (hk : 0 < k) (v : ℝ) :
    (∑ a : Fin k, ∑ b : Fin k, if a = b then (0 : ℝ) else v) / (k : ℝ)^2 =
      v * (1 - 1 / (k : ℝ)) := by
  have row (a : Fin k) :
      (∑ b : Fin k, if a = b then (0 : ℝ) else v) = (k : ℝ) * v - v := by
    calc
      _ = ∑ b : Fin k, (v - if a = b then v else 0) := by
        apply sum_congr rfl
        intro b _
        by_cases hab : a = b <;> simp [hab]
      _ = _ := by simp [sum_sub_distrib, nsmul_eq_mul]
  simp_rw [row]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

/-- The product applies even when a parental census consists of one copy. Only
the two sampled terminal positions must be different to get the distinct-pair formula. -/
theorem pedigreeSurvival_eq (M : ℕ → ℕ) (hM : ∀ t, 0 < M t) (t : ℕ)
    (i j : Fin (M t)) :
    pedigreeSurvival M t i j = if i = j then 0 else windowSurvival M t := by
  induction t with
  | zero => simp [pedigreeSurvival, windowSurvival]
  | succ t ih =>
    by_cases hij : i = j
    · simp [pedigreeSurvival, hij]
    · simp only [pedigreeSurvival, ite_eq_right hij]
      simp_rw [ih]
      rw [uniform_distinct_parent_average (hM t)]
      simp only [windowSurvival, prod_range_succ, parentPairCollision_eq (hM t)]

theorem distinct_terminal_pair_survival (M : ℕ → ℕ) (hM : ∀ t, 0 < M t)
    (t : ℕ) {i j : Fin (M t)} (hij : i ≠ j) :
    pedigreeSurvival M t i j = ∏ k ∈ range t, (1 - 1 / (M k : ℝ)) := by
  rw [pedigreeSurvival_eq M hM, ite_eq_right hij, windowSurvival_eq M hM]

end Rhone.MarkovChain.WrightFisherInbreedingWindow
