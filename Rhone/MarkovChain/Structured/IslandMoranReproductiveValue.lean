/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandMoranFixation

/-! # Reproductive-value weights for a neutral Moran event in unequal demes

One event samples a uniform victim from the total population. Conditional on
its deme k, the parent deme is j with probability m k j and the parent copy
is uniform in deme j. Counts and parental frequencies refer to the pre-event
state. Time includes self-replacement events.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {D : Type*} [Fintype D]

/-- Expected change of a weighted sum of deme frequencies, calculated by
enumerating gains and losses at the victim deme. -/
def islandMoranFrequencyDrift (sizes : D → ℕ) (m : D → D → ℝ)
    (w p : D → ℝ) : ℝ :=
  ∑ k, ((sizes k : ℝ) / (∑ j, (sizes j : ℝ))) * (w k / (sizes k : ℝ)) *
    (∑ j, m k j * ((1 - p k) * p j - p k * (1 - p j)))

/-- A stationary distribution of backward deme migration gives a harmonic
linear frequency observable for positive, possibly unequal deme sizes. -/
theorem islandMoranFrequencyDrift_stationary (sizes : D → ℕ) (hs : ∀ k, 0 < sizes k)
    (m : D → D → ℝ) (hm : ∀ k, ∑ j, m k j = 1) (w : D → ℝ)
    (hw : ∀ j, ∑ k, w k * m k j = w j) (p : D → ℝ) :
    islandMoranFrequencyDrift sizes m w p = 0 := by
  let T : ℝ := ∑ j, (sizes j : ℝ)
  have balanced (k : D) :
      ∑ j, m k j * ((1 - p k) * p j - p k * (1 - p j)) =
        (∑ j, m k j * p j) - p k := by
    calc
      _ = ∑ j, (m k j * p j - m k j * p k) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, hm, one_mul]
  have multiplier (k : D) : ((sizes k : ℝ) / T) * (w k / (sizes k : ℝ)) =
      T⁻¹ * w k := by
    have h : (sizes k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hs k))
    simp only [div_eq_mul_inv]
    calc
      _ = ((sizes k : ℝ) * (sizes k : ℝ)⁻¹) * (T⁻¹ * w k) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h, one_mul]
  have hsum : (∑ k, w k * ∑ j, m k j * p j) = ∑ j, w j * p j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ k, (w k * m k j) * p j := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [← sum_mul, hw]
  change (∑ k, (((sizes k : ℝ) / T) * (w k / (sizes k : ℝ))) * _) = _
  simp_rw [balanced, multiplier, mul_assoc]
  rw [← mul_sum]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hsum, sub_self, mul_zero]

end Rhone.MarkovChain
