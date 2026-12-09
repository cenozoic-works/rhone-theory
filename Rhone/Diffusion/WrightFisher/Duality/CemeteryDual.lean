/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.KilledDualSemigroup

/-! # An absorbing cemetery for the countable selected moment chain -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

local notation "L" => wfUnboundedExpectation b a d hb ha hd
local notation "P" => wfKilledTransition b a d hb ha hd

noncomputable def wfCemeteryTransition (t : ℝ) : Option ℕ → Option ℕ → ℝ
  | none, j => if j = none then 1 else 0
  | some n, none => 1 - L (fun _ => 1) n t
  | some n, some m => P t n m

local notation "Pc" => wfCemeteryTransition b a d hb ha hd

theorem wfCemeteryTransition_nonneg {t : ℝ} (ht : 0 ≤ t) (n m : Option ℕ) :
    0 ≤ Pc t n m := by
  cases n with
  | none => cases m <;> simp [wfCemeteryTransition]
  | some n =>
    cases m with
    | none =>
      exact sub_nonneg.mpr ((le_abs_self _).trans (abs_wfKilledExpectation_le b a d hb ha hd
        (fun _ => 1) zero_le_one (fun _ => by norm_num) n ht))
    | some m => exact wfKilledTransition_nonneg b a d hb ha hd ht n m

theorem wfCemeteryTransition_zero (n m : Option ℕ) :
    Pc 0 n m = if n = m then 1 else 0 := by
  cases n with
  | none => simp only [wfCemeteryTransition, eq_comm]
  | some n =>
    cases m with
    | none =>
      simp [wfCemeteryTransition, wfKilledExpectation_zero_time b a d hb ha hd
        (fun _ => 1) zero_le_one (fun _ => by norm_num) n]
    | some m => simpa [wfCemeteryTransition] using wfKilledTransition_zero b a d hb ha hd n m

private theorem hasSum_option_of_hasSum {f : Option ℕ → ℝ} {r : ℝ}
    (h : HasSum (fun n => f (some n)) r) : HasSum f (f none + r) := by
  let e := (Equiv.optionEquivSumPUnit.{0} ℕ).symm
  apply (e.hasSum_iff).mp
  rw [add_comm]
  refine HasSum.sum h ?_
  exact hasSum_unique _

theorem hasSum_wfCemeteryTransition {t : ℝ} (ht : 0 ≤ t) (n : Option ℕ) :
    HasSum (Pc t n) 1 := by
  cases n with
  | none => exact (hasSum_ite_eq (none : Option ℕ) (1 : ℝ)).congr (fun _ => rfl)
  | some n =>
    have h := hasSum_option_of_hasSum (f := Pc t (some n))
      (hasSum_wfKilledTransition b a d hb ha hd n ht)
    simpa [wfCemeteryTransition] using h

theorem hasSum_wfCemeteryTransition_mul (v : Option ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ m, |v m| ≤ B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m => Pc t (some n) m * v m)
      (Pc t (some n) none * v none + L (fun m => v (some m)) n t) :=
  hasSum_option_of_hasSum
    (hasSum_wfKilledTransition_mul b a d hb ha hd _ hB (fun m => hv (some m)) n ht)

theorem wfCemeteryTransition_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (n m : Option ℕ) :
    Pc (s + t) n m = ∑' j, Pc s n j * Pc t j m := by
  cases n with
  | none =>
    have h : HasSum (fun j => Pc s none j * Pc t j m) (Pc t none m) := by
      refine (hasSum_ite_eq (none : Option ℕ) (Pc t none m)).congr_fun ?_
      intro j
      by_cases hj : j = none <;> simp [wfCemeteryTransition, hj]
    exact h.tsum_eq.symm
  | some n =>
    cases m with
    | some m =>
      have h := hasSum_option_of_hasSum (f := fun j => Pc s (some n) j * Pc t j (some m))
        (hasSum_wfKilledTransition_mul b a d hb ha hd (fun j => P t j m) zero_le_one
          (fun j => abs_wfKilledExpectation_le b a d hb ha hd
            (fun j => if j = m then 1 else 0) zero_le_one (fun _ => by split <;> norm_num)
            j ht) n hs)
      have hC := wfKilledExpectation_add_time b a d hb ha hd
        (fun j => if j = m then 1 else 0) zero_le_one (fun _ => by split <;> norm_num) n hs ht
      simpa [wfCemeteryTransition, ← hC, wfKilledTransition] using h.tsum_eq.symm
    | none =>
      have h := hasSum_option_of_hasSum (f := fun j => Pc s (some n) j * Pc t j none)
        (((hasSum_wfKilledTransition b a d hb ha hd n hs).sub
          (hasSum_wfKilledTransition_mul b a d hb ha hd (fun j => L (fun _ => 1) j t)
            zero_le_one (fun j => abs_wfKilledExpectation_le b a d hb ha hd (fun _ => 1)
              zero_le_one (fun _ => by norm_num) j ht) n hs)).congr_fun fun j => by
                simp [wfCemeteryTransition, mul_sub])
      have hC := wfKilledExpectation_add_time b a d hb ha hd
        (fun _ => 1) zero_le_one (fun _ => by norm_num) n hs ht
      rw [h.tsum_eq, ← hC]
      simp only [wfCemeteryTransition, ite_true, mul_one]
      ring

end Rhone.Diffusion
