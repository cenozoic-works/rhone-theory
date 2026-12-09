/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.SampleLD.Basic
public import Rhone.Probability.FiniteCenteredMoments
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.FieldSimp

/-! # Exact finite sample correlation of paired dosages -/

@[expose] public section
namespace Rhone.Computation.SampleLD
open Finset
open Rhone.Probability

def first (pairs : List (Nat × Nat)) (i : Fin pairs.length) : Int := (pairs.get i).1

def second (pairs : List (Nat × Nat)) (i : Fin pairs.length) : Int := (pairs.get i).2

theorem fold_fields (pairs : List (Nat × Nat)) (s : CrossProducts) :
    pairs.foldl addPair s =
      ⟨s.called + pairs.length, s.sum_x + (pairs.map Prod.fst).sum,
        s.sum_y + (pairs.map Prod.snd).sum,
        s.square_x + (pairs.map (fun p => p.1 * p.1)).sum,
        s.square_y + (pairs.map (fun p => p.2 * p.2)).sum,
        s.product + (pairs.map (fun p => p.1 * p.2)).sum⟩ := by
  induction pairs generalizing s with
  | nil => cases s; simp
  | cons pair pairs ih =>
    simpa only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons,
      addPair, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (addPair s pair)

theorem ofPairs_fields (pairs : List (Nat × Nat)) :
    ofPairs pairs =
      ⟨pairs.length, (pairs.map Prod.fst).sum, (pairs.map Prod.snd).sum,
        (pairs.map (fun p => p.1 * p.1)).sum, (pairs.map (fun p => p.2 * p.2)).sum,
        (pairs.map (fun p => p.1 * p.2)).sum⟩ := by
  simpa [ofPairs] using fold_fields pairs ⟨0, 0, 0, 0, 0, 0⟩

theorem sum_cast_fin (pairs : List (Nat × Nat)) (f : Nat × Nat → Nat) :
    (((pairs.map f).sum : Nat) : Int) = ∑ i : Fin pairs.length, (f (pairs.get i) : Int) := by
  have hcast : (((pairs.map f).sum : Nat) : Int) =
      (pairs.map (fun p => (f p : Int))).sum := by
    induction pairs with
    | nil => simp
    | cons pair pairs ih => simp [ih]
  rw [hcast]
  have h := congrArg List.sum
    (List.ofFn_getElem_eq_map pairs (fun p => (f p : Int)))
  rw [Fin.sum_ofFn] at h
  exact h.symm

theorem covariance_ofPairs (pairs : List (Nat × Nat)) :
    covariance (ofPairs pairs) = FiniteCenteredMoments.covariance (first pairs) (second pairs) := by
  rw [ofPairs_fields]
  simp only [covariance]
  rw [sum_cast_fin, sum_cast_fin, sum_cast_fin]
  simp only [Nat.cast_mul]
  rfl

theorem variationX_ofPairs (pairs : List (Nat × Nat)) :
    variationX (ofPairs pairs) = FiniteCenteredMoments.variation (first pairs) := by
  rw [ofPairs_fields]
  simp only [variationX]
  rw [sum_cast_fin, sum_cast_fin]
  simp only [Nat.cast_mul]
  rfl

theorem variationY_ofPairs (pairs : List (Nat × Nat)) :
    variationY (ofPairs pairs) = FiniteCenteredMoments.variation (second pairs) := by
  rw [ofPairs_fields]
  simp only [variationY]
  rw [sum_cast_fin, sum_cast_fin]
  simp only [Nat.cast_mul]
  rfl

theorem moment_bounds (pairs : List (Nat × Nat)) :
    0 ≤ variationX (ofPairs pairs) ∧ 0 ≤ variationY (ofPairs pairs) ∧
      covariance (ofPairs pairs) ^ 2 ≤
        variationX (ofPairs pairs) * variationY (ofPairs pairs) := by
  rw [variationX_ofPairs, variationY_ofPairs, covariance_ofPairs]
  exact ⟨FiniteCenteredMoments.variation_nonneg _,
    FiniteCenteredMoments.variation_nonneg _, FiniteCenteredMoments.covariance_squared_le _ _⟩

theorem evaluate_bounds {pairs : List (Nat × Nat)} {q : Rat}
    (h : evaluate (ofPairs pairs) = .value q) : 0 ≤ q ∧ q ≤ 1 := by
  have hb := moment_bounds pairs
  unfold evaluate at h
  have hn : ¬(ofPairs pairs).called < 2 := by
    intro hbad
    simp [hbad] at h
  have hv : ¬(variationX (ofPairs pairs) = 0 ∨ variationY (ofPairs pairs) = 0) := by
    intro hbad
    simp [hn, hbad] at h
  rw [ite_eq_right hn, ite_eq_right hv] at h
  have hq := Result.value.inj h
  rw [← hq]
  have hnonzero := not_or.mp hv
  have hx : 0 < variationX (ofPairs pairs) := lt_of_le_of_ne hb.1 (Ne.symm hnonzero.1)
  have hy : 0 < variationY (ofPairs pairs) := lt_of_le_of_ne hb.2.1 (Ne.symm hnonzero.2)
  have hd : (0 : Rat) <
      ((variationX (ofPairs pairs) * variationY (ofPairs pairs) : Int) : Rat) := by
    exact_mod_cast mul_pos hx hy
  constructor
  · exact div_nonneg (by exact_mod_cast mul_self_nonneg (covariance (ofPairs pairs))) hd.le
  · apply (div_le_one hd).mpr
    exact_mod_cast (show covariance (ofPairs pairs) * covariance (ofPairs pairs) ≤
      variationX (ofPairs pairs) * variationY (ofPairs pairs) by simpa [pow_two] using hb.2.2)

theorem evaluate_defined {s : CrossProducts} {q : Rat} (h : evaluate s = .value q) :
    2 ≤ s.called ∧ variationX s ≠ 0 ∧ variationY s ≠ 0 ∧
      q = ((covariance s * covariance s : Int) : Rat) /
        ((variationX s * variationY s : Int) : Rat) := by
  unfold evaluate at h
  have hn : ¬s.called < 2 := by
    intro hbad
    simp [hbad] at h
  have hv : ¬(variationX s = 0 ∨ variationY s = 0) := by
    intro hbad
    simp [hn, hbad] at h
  rw [ite_eq_right hn, ite_eq_right hv] at h
  exact ⟨by omega, (not_or.mp hv).1, (not_or.mp hv).2, (Result.value.inj h).symm⟩

end Rhone.Computation.SampleLD
