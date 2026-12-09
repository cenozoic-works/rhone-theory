/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.HMMForwardCert
public import Rhone.Computation.Certificates.MMatrixCertProof
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas

/-! # Exact residual and inherited-radius certificates for unnormalized forward recursions -/

@[expose] public section
namespace Rhone.Computation.HMMForwardCert
open Rhone.Computation.LinearCert Finset Matrix

noncomputable def forwardReal {n : Nat} (transition : Mat n n)
    (emission : Vector n) (state : Fin n → Real) : Fin n → Real :=
  fun j => (emission j : Real) * ∑ i, (transition i j : Real) * state i

theorem forward_cast {n : Nat} (transition : Mat n n) (emission state : Vector n) (j : Fin n) :
    (forward transition emission state j : Real) =
      forwardReal transition emission (fun i => (state i : Real)) j := by
  simp only [forward, dot_eq, dotProduct, forwardReal]
  change (Rat.castHom Real) _ = _
  simp only [map_mul, map_sum, Rat.coe_castHom]

theorem requiredRadius_cast {n : Nat} (transition : Mat n n)
    (emission state radius output : Vector n) (j : Fin n) :
    (requiredRadius transition emission state radius output j : Real) =
      |(output j : Real) - forwardReal transition emission (fun i => (state i : Real)) j| +
        forwardReal transition emission (fun i => (radius i : Real)) j := by
  simp only [requiredRadius, rational_abs_eq, Rat.cast_add, Rat.cast_abs, Rat.cast_sub]
  rw [forward_cast]
  exact congrArg (fun t =>
    |(output j : Real) - forwardReal transition emission (fun i => (state i : Real)) j| + t)
    (forward_cast transition emission radius j)

theorem forward_box {n : Nat} {transition : Mat n n} {emission state radius : Vector n}
    {truth : Fin n → Real} (hT : ∀ i j, 0 ≤ transition i j)
    (he : ∀ j, 0 ≤ emission j)
    (hbox : ∀ i, |truth i - (state i : Real)| ≤ (radius i : Real)) (j : Fin n) :
    |forwardReal transition emission truth j -
        forwardReal transition emission (fun i => (state i : Real)) j| ≤
      forwardReal transition emission (fun i => (radius i : Real)) j := by
  have hTc : ∀ i j, 0 ≤ (transition i j : Real) := by
    intro i j
    exact_mod_cast hT i j
  have hec : 0 ≤ (emission j : Real) := by exact_mod_cast he j
  have heq : forwardReal transition emission truth j -
      forwardReal transition emission (fun i => (state i : Real)) j =
      (emission j : Real) * ∑ i, (transition i j : Real) * (truth i - (state i : Real)) := by
    simp only [forwardReal, mul_sub, sum_sub_distrib]
  rw [heq, abs_mul, abs_of_nonneg hec]
  apply mul_le_mul_of_nonneg_left _ hec
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hTc i j)]
  exact mul_le_mul_of_nonneg_left (hbox i) (hTc i j)

theorem check_enclosure {n : Nat} {transition : Mat n n}
    {emission state radius output outputRadius : Vector n} {truth : Fin n → Real}
    (hcheck : check transition emission state radius output outputRadius = true)
    (hbox : ∀ i, |truth i - (state i : Real)| ≤ (radius i : Real)) :
    ∀ j, |forwardReal transition emission truth j - (output j : Real)| ≤
      (outputRadius j : Real) := by
  simp only [check, Bool.and_eq_true_iff, allFin_iff, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hT, he⟩, _⟩, hbound⟩
  intro j
  have hprop := forward_box hT he hbox j
  have hbudget : (requiredRadius transition emission state radius output j : Real) ≤
      (outputRadius j : Real) := by exact_mod_cast hbound j
  rw [requiredRadius_cast] at hbudget
  have htriangle := abs_sub_le (forwardReal transition emission truth j)
    (forwardReal transition emission (fun i => (state i : Real)) j) (output j : Real)
  rw [abs_sub_comm (forwardReal transition emission (fun i => (state i : Real)) j)
    (output j : Real)] at htriangle
  linarith

theorem checked_recurrence {n steps : Nat} (transition : Nat → Mat n n)
    (emission center radius : Nat → Vector n) (truth : Nat → Fin n → Real)
    (hzero : ∀ i, |truth 0 i - (center 0 i : Real)| ≤ (radius 0 i : Real))
    (htruth : ∀ k, k < steps → truth (k + 1) = forwardReal (transition k) (emission k) (truth k))
    (hcheck : ∀ k, k < steps →
      check (transition k) (emission k) (center k) (radius k)
        (center (k + 1)) (radius (k + 1)) = true) :
    ∀ k, k ≤ steps → ∀ i, |truth k i - (center k i : Real)| ≤ (radius k i : Real) := by
  intro k
  induction k with
  | zero => exact fun _ => hzero
  | succ k ih =>
    intro hk
    rw [htruth k (by omega)]
    exact check_enclosure (hcheck k (by omega)) (ih (by omega))

end Rhone.Computation.HMMForwardCert
