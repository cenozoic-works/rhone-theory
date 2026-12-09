/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic

/-! # Finite-ticket and rejection laws for exact samplers -/

@[expose] public section
namespace Rhone.Computation.Samplers
open Finset

def thresholdTickets (bound numerator : ℕ) : Finset ℕ :=
  (range bound).filter (fun ticket => ticket < numerator)

theorem thresholdTickets_eq_range {bound numerator : ℕ} (_hbound : 0 < bound)
    (hn : numerator ≤ bound) : thresholdTickets bound numerator = range numerator := by
  ext ticket
  simp only [thresholdTickets, mem_filter, mem_range]
  omega

theorem threshold_mass {bound numerator : ℕ} (hbound : 0 < bound)
    (hn : numerator ≤ bound) :
    ((thresholdTickets bound numerator).card : ℚ) / bound = (numerator : ℚ) / bound := by
  rw [thresholdTickets_eq_range hbound hn, card_range]

def ambiguousTickets (bound : ℕ) (p : ℚ) : Finset ℕ :=
  (range bound).filter (fun ticket => (ticket : ℚ) < p * bound ∧ p * bound < ticket + 1)

theorem ambiguousTickets_card_le_one (bound : ℕ) (p : ℚ) :
    (ambiguousTickets bound p).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hcast : (a : ℚ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [ha'.2, hb'.1]
  · have hcast : (b : ℚ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hb'.2, ha'.1]

def ambiguousMass (bits : ℕ) (p : ℚ) : ℚ :=
  ((ambiguousTickets (2 ^ bits) p).card : ℚ) / (2 : ℚ) ^ bits

theorem ambiguousMass_le (bits : ℕ) (p : ℚ) :
    ambiguousMass bits p ≤ (1 / 2 : ℚ) ^ bits := by
  have hcard : ((ambiguousTickets (2 ^ bits) p).card : ℚ) ≤ 1 := by
    exact_mod_cast ambiguousTickets_card_le_one (2 ^ bits) p
  have hden : (0 : ℚ) < 2 ^ bits := by positivity
  unfold ambiguousMass
  calc
    _ ≤ 1 / (2 : ℚ) ^ bits := div_le_div_of_nonneg_right hcard hden.le
    _ = (1 / 2 : ℚ) ^ bits := by rw [div_pow]; simp

def truncatedComparisonCost (depth : ℕ) (p : ℚ) : ℚ :=
  ∑ bits ∈ range depth, ambiguousMass bits p

theorem half_series (depth : ℕ) :
    ∑ bits ∈ range depth, (1 / 2 : ℚ) ^ bits = 2 - 2 * (1 / 2 : ℚ) ^ depth := by
  induction depth with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem truncatedComparisonCost_le_two (depth : ℕ) (p : ℚ) :
    truncatedComparisonCost depth p ≤ 2 := by
  unfold truncatedComparisonCost
  calc
    _ ≤ ∑ bits ∈ range depth, (1 / 2 : ℚ) ^ bits := by
      exact sum_le_sum fun bits _ => ambiguousMass_le bits p
    _ = 2 - 2 * (1 / 2 : ℚ) ^ depth := half_series depth
    _ ≤ 2 := by
      have hnonneg : (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ depth := by positivity
      linarith

theorem rejection_ticket_hasSum {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    HasSum (fun failures : ℕ => (((m : ℝ) - n) / m) ^ failures / m) (1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hn' hm'
  have hnonneg : (0 : ℝ) ≤ ((m : ℝ) - n) / m := div_nonneg (sub_nonneg.mpr hm') hmpos.le
  have hlt : ((m : ℝ) - n) / m < 1 := (div_lt_one hmpos).mpr (by linarith)
  have hsum := (hasSum_geometric_of_lt_one hnonneg hlt).div_const (m : ℝ)
  convert hsum using 1
  field_simp [ne_of_gt hn', ne_of_gt hmpos]
  ring

end Rhone.Computation.Samplers
