/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.OverlappingGenerations.GlobalPartialReplacement
public import Rhone.Coalescent.CanningsInbreedingEffective

/-! # Founder identity with overlapping Cannings generations -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.GlobalPartialReplacement

open Finset EffectiveSize
open Rhone.Coalescent.EffectiveSize

variable {M B : ℕ} {A : Type*} [DecidableEq A]

theorem sum_parent_apply_eq_offspring (hB : B ≤ M) (e : Event M B) (f : Fin M → ℝ) :
    (∑ j, f (parent hB e j)) = ∑ a, (offspring e a : ℝ) * f a := by
  rw [sum_parent_apply hB e]
  simp only [offspring, Nat.cast_add, add_mul, sum_add_distrib]
  congr 1
  · simp only [stays, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext i
    simp
  · simp only [born, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul,
      one_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp

theorem physicalLabelIbd_eq_offspringLabelIbd (hM : 0 < M) (hB : B ≤ M)
    (g : Fin M → A) (e : Event M B) :
    distinctCopyIbd M (fun j => g (parent hB e j)) =
      distinctCopyIbd M ((model hM hB).offspringLabel g e) := by
  rw [distinctCopyIbd_eq_sum_sub, distinctCopyIbd_eq_sum_sub, (model hM hB).sum_offspringLabel_eq]
  have hinner (a : Fin M) :
      (∑ y, if g a = g (parent hB e y) then (1 : ℝ) else 0) =
        ∑ b, (offspring e b : ℝ) * if g a = g b then 1 else 0 :=
    sum_parent_apply_eq_offspring hB e (fun b => if g a = g b then 1 else 0)
  have hsum :
      (∑ x, ∑ y, if g (parent hB e x) = g (parent hB e y) then (1 : ℝ) else 0) =
        ∑ a, ∑ b, if g a = g b then (offspring e a : ℝ) * (offspring e b : ℝ) else 0 := by
    simp_rw [hinner]
    rw [sum_parent_apply_eq_offspring hB e
      (fun a => ∑ b, (offspring e b : ℝ) * if g a = g b then 1 else 0)]
    simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [hsum]
  rfl

variable [Fintype A]

def physicalFounderChain (hM : 0 < M) (hB : B ≤ M) : FinChain (Fin M → A) :=
  FinChain.ofWeightedUpdate (model hM hB).w (model hM hB).w_nonneg (model hM hB).sum_w
    (fun g e j => g (parent hB e j))

theorem physicalFounderChain_bool (hM : 0 < M) (hB : B ≤ M) :
    (physicalFounderChain (A := Bool) hM hB) = rosterChain hM hB := rfl

theorem physicalFounderChain_expect_ibd (hM : 2 ≤ M) (hB : B ≤ M) (g : Fin M → A) :
    (physicalFounderChain (by omega : 0 < M) hB).expect (distinctCopyIbd M) g =
      EffectiveSpectrum.prC M B + (1 - EffectiveSpectrum.prC M B) * distinctCopyIbd M g := by
  let hpos : 0 < M := by omega
  rw [physicalFounderChain, FinChain.expect_ofWeightedUpdate]
  simp_rw [physicalLabelIbd_eq_offspringLabelIbd hpos hB]
  exact ((model hpos hB).offspringDistinctIbd_eq_pairCoalProb hM g).trans (by rw [pair_clock hM hB])

omit [Fintype A] [DecidableEq A] in
theorem partialReplacement_inbreeding_clock (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    1 / (model (by omega : 0 < M) hB.2).pairCoalProb =
      (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) := by
  rw [pair_clock hM hB.2]
  exact EffectiveSpectrum.pr_Ne M B hM hB

omit [Fintype A] [DecidableEq A] in
theorem partialReplacement_pairClock_endpoints (hM : 2 ≤ M) :
    (model (by omega : 0 < M) (le_refl M)).pairCoalProb = 1 / (M : ℝ) ∧
      (model (by omega : 0 < M) (show 1 ≤ M by omega)).pairCoalProb = 2 / (M : ℝ) ^ 2 := by
  rw [pair_clock hM (le_refl M), pair_clock hM (show 1 ≤ M by omega)]
  have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (2 : ℝ) ≤ M := by exact_mod_cast hM
  constructor <;> unfold EffectiveSpectrum.prC <;> push_cast <;> field_simp [show (M : ℝ) - 1 ≠ 0 by linarith] <;> ring

end Rhone.MarkovChain.GlobalPartialReplacement
