/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.DependenceInflation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Computable rational ball interval arithmetic and certified confidence-set evaluation -/

@[expose] public section

open scoped BigOperators
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest

namespace Rhone.Statistics.EValues

section RatIntervalArithmetic

structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi
  deriving DecidableEq, Repr

noncomputable def RatInterval.toReal (I : RatInterval) : RealInterval where
  lo := (I.lo : ℝ)
  hi := (I.hi : ℝ)
  valid := Rat.cast_le.mpr I.valid

def RatInterval.containsReal (I : RatInterval) (v : ℝ) : Prop :=
  (I.lo : ℝ) ≤ v ∧ v ≤ (I.hi : ℝ)

theorem RatInterval.containsReal_iff_toReal (I : RatInterval) (v : ℝ) :
    I.containsReal v ↔ I.toReal.contains v :=
  Iff.rfl

def RatInterval.point (q : ℚ) : RatInterval :=
  ⟨q, q, le_rfl⟩

def RatInterval.add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.valid J.valid⟩

def RatInterval.neg (I : RatInterval) : RatInterval :=
  ⟨-I.hi, -I.lo, neg_le_neg I.valid⟩

def RatInterval.sub (I J : RatInterval) : RatInterval :=
  ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.valid J.valid⟩

def RatInterval.scale (c : ℚ) (I : RatInterval) : RatInterval :=
  if h : 0 ≤ c then
    ⟨c * I.lo, c * I.hi, mul_le_mul_of_nonneg_left I.valid h⟩
  else
    ⟨c * I.hi, c * I.lo, mul_le_mul_of_nonpos_left I.valid (le_of_not_ge h)⟩

def RatInterval.mul (I J : RatInterval) : RatInterval :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d),
    le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))⟩

def RatInterval.invPos (I : RatInterval) (hpos : 0 < I.lo) : RatInterval :=
  ⟨I.hi⁻¹, I.lo⁻¹, inv_anti₀ hpos I.valid⟩

def RatInterval.divPos (I J : RatInterval) (hpos : 0 < J.lo) : RatInterval :=
  I.mul (J.invPos hpos)

def RatInterval.prodList : List RatInterval → RatInterval
  | [] => RatInterval.point 1
  | I :: rest => I.mul (RatInterval.prodList rest)

def RatInterval.sumList : List RatInterval → RatInterval
  | [] => RatInterval.point 0
  | I :: rest => I.add (RatInterval.sumList rest)

def RatInterval.convexComb (terms : List (ℚ × RatInterval)) : RatInterval :=
  RatInterval.sumList (terms.map fun p => RatInterval.scale p.1 p.2)

theorem RatInterval.point_mem (q : ℚ) : (RatInterval.point q).containsReal (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem RatInterval.add_mem {I J : RatInterval} {x y : ℝ}
    (hx : I.containsReal x) (hy : J.containsReal y) :
    (I.add J).containsReal (x + y) := by
  constructor <;> simp only [RatInterval.add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem RatInterval.neg_mem {I : RatInterval} {x : ℝ} (hx : I.containsReal x) :
    I.neg.containsReal (-x) := by
  constructor <;> simp only [RatInterval.neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]

theorem RatInterval.sub_mem {I J : RatInterval} {x y : ℝ}
    (hx : I.containsReal x) (hy : J.containsReal y) :
    (I.sub J).containsReal (x - y) := by
  constructor <;> simp only [RatInterval.sub, Rat.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem RatInterval.scale_mem (c : ℚ) {I : RatInterval} {x : ℝ} (hx : I.containsReal x) :
    (I.scale c).containsReal ((c : ℝ) * x) := by
  unfold RatInterval.scale
  split_ifs with hc
  · have hcr : (0 : ℝ) ≤ (c : ℝ) := Rat.cast_nonneg.mpr hc
    constructor <;> simp only [Rat.cast_mul]
    · exact mul_le_mul_of_nonneg_left hx.1 hcr
    · exact mul_le_mul_of_nonneg_left hx.2 hcr
  · have hcr : (c : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge hc)
    constructor <;> simp only [Rat.cast_mul]
    · exact mul_le_mul_of_nonpos_left hx.2 hcr
    · exact mul_le_mul_of_nonpos_left hx.1 hcr

private theorem corner_lower_bound {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    a * c ≤ x * y ∨ a * d ≤ x * y ∨ b * c ≤ x * y ∨ b * d ≤ x * y := by
  rcases le_total 0 y with hy0 | hy0
  · rcases le_total 0 a with ha0 | ha0
    · exact Or.inl (by nlinarith [hx.1, hy.1])
    · exact Or.inr (Or.inl (by nlinarith [hx.1, hy.2]))
  · rcases le_total 0 b with hb0 | hb0
    · exact Or.inr (Or.inr (Or.inl (by nlinarith [hx.2, hy.1])))
    · exact Or.inr (Or.inr (Or.inr (by nlinarith [hx.2, hy.2])))

private theorem corner_upper_bound {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    x * y ≤ a * c ∨ x * y ≤ a * d ∨ x * y ≤ b * c ∨ x * y ≤ b * d := by
  rcases le_total 0 y with hy0 | hy0
  · rcases le_total 0 b with hb0 | hb0
    · exact Or.inr (Or.inr (Or.inr (by nlinarith [hx.2, hy.2])))
    · exact Or.inr (Or.inr (Or.inl (by nlinarith [hx.2, hy.1])))
  · rcases le_total 0 a with ha0 | ha0
    · exact Or.inr (Or.inl (by nlinarith [hx.1, hy.2]))
    · exact Or.inl (by nlinarith [hx.1, hy.1])

theorem RatInterval.mul_mem {I J : RatInterval} {x y : ℝ}
    (hx : I.containsReal x) (hy : J.containsReal y) :
    (I.mul J).containsReal (x * y) := by
  constructor
  · change ((min (min (I.lo * J.lo) (I.lo * J.hi))
      (min (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ) ≤ x * y
    rcases corner_lower_bound hx hy with h | h | h | h
    · exact (Rat.cast_le.mpr (le_trans (min_le_left _ _) (min_le_left _ _))).trans
        (by simpa [Rat.cast_mul] using h)
    · exact (Rat.cast_le.mpr (le_trans (min_le_left _ _) (min_le_right _ _))).trans
        (by simpa [Rat.cast_mul] using h)
    · exact (Rat.cast_le.mpr (le_trans (min_le_right _ _) (min_le_left _ _))).trans
        (by simpa [Rat.cast_mul] using h)
    · exact (Rat.cast_le.mpr (le_trans (min_le_right _ _) (min_le_right _ _))).trans
        (by simpa [Rat.cast_mul] using h)
  · change x * y ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi))
      (max (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ)
    rcases corner_upper_bound hx hy with h | h | h | h
    · exact le_trans (by simpa [Rat.cast_mul] using h)
        (Rat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans (by simpa [Rat.cast_mul] using h)
        (Rat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact le_trans (by simpa [Rat.cast_mul] using h)
        (Rat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact le_trans (by simpa [Rat.cast_mul] using h)
        (Rat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem RatInterval.invPos_mem {I : RatInterval} (hpos : 0 < I.lo) {x : ℝ}
    (hx : I.containsReal x) :
    (I.invPos hpos).containsReal x⁻¹ := by
  have hlo_pos : (0 : ℝ) < (I.lo : ℝ) := Rat.cast_pos.mpr hpos
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hx.1
  constructor
  · simp only [RatInterval.invPos, Rat.cast_inv]
    exact inv_anti₀ hx_pos hx.2
  · simp only [RatInterval.invPos, Rat.cast_inv]
    exact inv_anti₀ hlo_pos hx.1

theorem RatInterval.divPos_mem {I J : RatInterval} (hpos : 0 < J.lo) {x y : ℝ}
    (hx : I.containsReal x) (hy : J.containsReal y) :
    (I.divPos J hpos).containsReal (x / y) := by
  rw [div_eq_mul_inv]
  exact RatInterval.mul_mem hx (RatInterval.invPos_mem hpos hy)

theorem RatInterval.prodList_mem {xs : List RatInterval} {vs : List ℝ}
    (h : List.Forall₂ RatInterval.containsReal xs vs) :
    (RatInterval.prodList xs).containsReal vs.prod := by
  induction h with
  | nil =>
    simpa [RatInterval.prodList] using RatInterval.point_mem 1
  | cons hhead _ ih =>
    simpa [RatInterval.prodList, List.prod_cons] using RatInterval.mul_mem hhead ih

theorem RatInterval.sumList_mem {xs : List RatInterval} {vs : List ℝ}
    (h : List.Forall₂ RatInterval.containsReal xs vs) :
    (RatInterval.sumList xs).containsReal vs.sum := by
  induction h with
  | nil =>
    simpa [RatInterval.sumList] using RatInterval.point_mem 0
  | cons hhead _ ih =>
    simpa [RatInterval.sumList, List.sum_cons] using RatInterval.add_mem hhead ih

theorem RatInterval.convexComb_mem {terms : List (ℚ × RatInterval)} {vs : List ℝ}
    (h : List.Forall₂ (fun p v => p.2.containsReal v) terms vs) :
    (RatInterval.convexComb terms).containsReal
      (List.zipWith (fun p v => (p.1 : ℝ) * v) terms vs).sum := by
  unfold RatInterval.convexComb
  apply RatInterval.sumList_mem
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hhead _ ih =>
    exact List.Forall₂.cons (RatInterval.scale_mem _ hhead) ih

private theorem forall₂_ofFn {α β : Type*} {n : ℕ} {R : α → β → Prop}
    (f : Fin n → α) (g : Fin n → β) (h : ∀ i : Fin n, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) fun i => h i.succ)

private theorem list_prod_ofFn {n : ℕ} (g : Fin n → ℝ) :
    (List.ofFn g).prod = ∏ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

private theorem list_sum_ofFn {n : ℕ} (g : Fin n → ℝ) :
    (List.ofFn g).sum = ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem RatInterval.prodList_ofFn_mem {n : ℕ} (B : Fin n → RatInterval) (v : Fin n → ℝ)
    (h : ∀ i : Fin n, (B i).containsReal (v i)) :
    (RatInterval.prodList (List.ofFn B)).containsReal (∏ i : Fin n, v i) := by
  rw [← list_prod_ofFn]
  exact RatInterval.prodList_mem (forall₂_ofFn B v h)

theorem RatInterval.sumList_ofFn_mem {n : ℕ} (B : Fin n → RatInterval) (v : Fin n → ℝ)
    (h : ∀ i : Fin n, (B i).containsReal (v i)) :
    (RatInterval.sumList (List.ofFn B)).containsReal (∑ i : Fin n, v i) := by
  rw [← list_sum_ofFn]
  exact RatInterval.sumList_mem (forall₂_ofFn B v h)

def RatInterval.abs (I : RatInterval) : RatInterval :=
  if 0 ≤ I.lo then
    ⟨I.lo, I.hi, I.valid⟩
  else if hhi : I.hi ≤ 0 then
    ⟨-I.hi, -I.lo, neg_le_neg I.valid⟩
  else
    ⟨0, max (-I.lo) I.hi, le_max_of_le_right (le_of_not_ge hhi)⟩

theorem RatInterval.abs_lo_nonneg (I : RatInterval) : 0 ≤ I.abs.lo := by
  unfold RatInterval.abs
  split_ifs with hlo hhi
  · exact hlo
  · exact neg_nonneg.mpr hhi
  · exact le_rfl

theorem RatInterval.abs_mem {I : RatInterval} {x : ℝ} (hx : I.containsReal x) :
    I.abs.containsReal |x| := by
  unfold RatInterval.abs
  split_ifs with hlo hhi
  · have hx0 : 0 ≤ x := le_trans (Rat.cast_nonneg.mpr hlo) hx.1
    rw [abs_of_nonneg hx0]
    exact hx
  · have hx0 : x ≤ 0 := le_trans hx.2 (Rat.cast_nonpos.mpr hhi)
    rw [abs_of_nonpos hx0]
    constructor <;> simp only [Rat.cast_neg] <;> linarith [hx.1, hx.2]
  · constructor
    · simp only [Rat.cast_zero]
      exact abs_nonneg x
    · simp only [Rat.cast_max, Rat.cast_neg]
      rw [abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [hx.1])
      · exact le_trans hx.2 (le_max_right _ _)

def RatInterval.sq (I : RatInterval) : RatInterval :=
  if hlo : 0 ≤ I.lo then
    ⟨I.lo ^ 2, I.hi ^ 2, by nlinarith [I.valid]⟩
  else if hhi : I.hi ≤ 0 then
    ⟨I.hi ^ 2, I.lo ^ 2, by nlinarith [I.valid]⟩
  else
    ⟨0, max (I.lo ^ 2) (I.hi ^ 2), le_max_of_le_left (sq_nonneg I.lo)⟩

theorem RatInterval.sq_lo_nonneg (I : RatInterval) : 0 ≤ I.sq.lo := by
  unfold RatInterval.sq
  split_ifs
  · exact sq_nonneg I.lo
  · exact sq_nonneg I.hi
  · exact le_rfl

theorem RatInterval.sq_mem {I : RatInterval} {x : ℝ} (hx : I.containsReal x) :
    I.sq.containsReal (x ^ 2) := by
  unfold RatInterval.sq
  split_ifs with hlo hhi
  · have hloR : (0 : ℝ) ≤ (I.lo : ℝ) := Rat.cast_nonneg.mpr hlo
    constructor <;> simp only [Rat.cast_pow] <;> nlinarith [hx.1, hx.2, hloR]
  · have hhiR : (I.hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hhi
    constructor <;> simp only [Rat.cast_pow] <;> nlinarith [hx.1, hx.2, hhiR]
  · constructor
    · simp only [Rat.cast_zero]
      exact sq_nonneg x
    · simp only [Rat.cast_max, Rat.cast_pow]
      rcases le_total 0 x with hx0 | hx0
      · exact le_max_of_le_right (by nlinarith [hx.2, hx0])
      · exact le_max_of_le_left (by nlinarith [hx.1, hx0])

private theorem ratInterval_ext {I J : RatInterval} (hlo : I.lo = J.lo) (hhi : I.hi = J.hi) :
    I = J := by
  cases I
  cases J
  cases hlo
  cases hhi
  rfl

private theorem ratInterval_mul_mem_rat {I J : RatInterval} {x y : ℚ}
    (hx : I.lo ≤ x ∧ x ≤ I.hi) (hy : J.lo ≤ y ∧ y ≤ J.hi) :
    (I.mul J).lo ≤ x * y ∧ x * y ≤ (I.mul J).hi := by
  have hmem := RatInterval.mul_mem
    (I := I) (J := J) (x := (x : ℝ)) (y := (y : ℝ))
    ⟨Rat.cast_le.mpr hx.1, Rat.cast_le.mpr hx.2⟩
    ⟨Rat.cast_le.mpr hy.1, Rat.cast_le.mpr hy.2⟩
  constructor
  · exact Rat.cast_le (K := ℝ).mp (by simpa [Rat.cast_mul] using hmem.1)
  · exact Rat.cast_le (K := ℝ).mp (by simpa [Rat.cast_mul] using hmem.2)

private theorem ratInterval_mul_lo_corner (I J : RatInterval) :
    ∃ x ∈ ({I.lo, I.hi} : Set ℚ), ∃ y ∈ ({J.lo, J.hi} : Set ℚ), (I.mul J).lo = x * y := by
  change ∃ x ∈ ({I.lo, I.hi} : Set ℚ), ∃ y ∈ ({J.lo, J.hi} : Set ℚ),
    min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) = x * y
  rcases min_choice (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) with h | h
  · rw [h]
    rcases min_choice (I.lo * J.lo) (I.lo * J.hi) with h' | h'
    · exact ⟨I.lo, Or.inl rfl, J.lo, Or.inl rfl, h'⟩
    · exact ⟨I.lo, Or.inl rfl, J.hi, Or.inr rfl, h'⟩
  · rw [h]
    rcases min_choice (I.hi * J.lo) (I.hi * J.hi) with h' | h'
    · exact ⟨I.hi, Or.inr rfl, J.lo, Or.inl rfl, h'⟩
    · exact ⟨I.hi, Or.inr rfl, J.hi, Or.inr rfl, h'⟩

private theorem ratInterval_mul_hi_corner (I J : RatInterval) :
    ∃ x ∈ ({I.lo, I.hi} : Set ℚ), ∃ y ∈ ({J.lo, J.hi} : Set ℚ), (I.mul J).hi = x * y := by
  change ∃ x ∈ ({I.lo, I.hi} : Set ℚ), ∃ y ∈ ({J.lo, J.hi} : Set ℚ),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) = x * y
  rcases max_choice (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) with h | h
  · rw [h]
    rcases max_choice (I.lo * J.lo) (I.lo * J.hi) with h' | h'
    · exact ⟨I.lo, Or.inl rfl, J.lo, Or.inl rfl, h'⟩
    · exact ⟨I.lo, Or.inl rfl, J.hi, Or.inr rfl, h'⟩
  · rw [h]
    rcases max_choice (I.hi * J.lo) (I.hi * J.hi) with h' | h'
    · exact ⟨I.hi, Or.inr rfl, J.lo, Or.inl rfl, h'⟩
    · exact ⟨I.hi, Or.inr rfl, J.hi, Or.inr rfl, h'⟩

private theorem endpoint_mem_bounds {I : RatInterval} {x : ℚ} (hx : x ∈ ({I.lo, I.hi} : Set ℚ)) :
    I.lo ≤ x ∧ x ≤ I.hi := by
  rcases hx with rfl | rfl
  · exact ⟨le_rfl, I.valid⟩
  · exact ⟨I.valid, le_rfl⟩

theorem RatInterval.one_mul (I : RatInterval) : (RatInterval.point 1).mul I = I := by
  apply ratInterval_ext
  · change min (min (1 * I.lo) (1 * I.hi)) (min (1 * I.lo) (1 * I.hi)) = I.lo
    simp [min_eq_left I.valid]
  · change max (max (1 * I.lo) (1 * I.hi)) (max (1 * I.lo) (1 * I.hi)) = I.hi
    simp [max_eq_right I.valid]

theorem RatInterval.mul_one (I : RatInterval) : I.mul (RatInterval.point 1) = I := by
  apply ratInterval_ext
  · change min (min (I.lo * 1) (I.lo * 1)) (min (I.hi * 1) (I.hi * 1)) = I.lo
    simp [min_eq_left I.valid]
  · change max (max (I.lo * 1) (I.lo * 1)) (max (I.hi * 1) (I.hi * 1)) = I.hi
    simp [max_eq_right I.valid]

theorem RatInterval.mul_assoc (I J K : RatInterval) :
    (I.mul J).mul K = I.mul (J.mul K) := by
  apply ratInterval_ext
  · apply le_antisymm
    · rcases ratInterval_mul_lo_corner I (J.mul K) with ⟨x, hx, u, hu, hlo⟩
      rcases hu with rfl | rfl
      · rcases ratInterval_mul_lo_corner J K with ⟨y, hy, z, hz, hu'⟩
        rw [hlo, hu', ← _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hx) (endpoint_mem_bounds hy))
          (endpoint_mem_bounds hz)).1
      · rcases ratInterval_mul_hi_corner J K with ⟨y, hy, z, hz, hu'⟩
        rw [hlo, hu', ← _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hx) (endpoint_mem_bounds hy))
          (endpoint_mem_bounds hz)).1
    · rcases ratInterval_mul_lo_corner (I.mul J) K with ⟨u, hu, z, hz, hlo⟩
      rcases hu with rfl | rfl
      · rcases ratInterval_mul_lo_corner I J with ⟨x, hx, y, hy, hu'⟩
        rw [hlo, hu', _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (endpoint_mem_bounds hx)
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hy) (endpoint_mem_bounds hz))).1
      · rcases ratInterval_mul_hi_corner I J with ⟨x, hx, y, hy, hu'⟩
        rw [hlo, hu', _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (endpoint_mem_bounds hx)
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hy) (endpoint_mem_bounds hz))).1
  · apply le_antisymm
    · rcases ratInterval_mul_hi_corner (I.mul J) K with ⟨u, hu, z, hz, hhi⟩
      rcases hu with rfl | rfl
      · rcases ratInterval_mul_lo_corner I J with ⟨x, hx, y, hy, hu'⟩
        rw [hhi, hu', _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (endpoint_mem_bounds hx)
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hy) (endpoint_mem_bounds hz))).2
      · rcases ratInterval_mul_hi_corner I J with ⟨x, hx, y, hy, hu'⟩
        rw [hhi, hu', _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (endpoint_mem_bounds hx)
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hy) (endpoint_mem_bounds hz))).2
    · rcases ratInterval_mul_hi_corner I (J.mul K) with ⟨x, hx, u, hu, hhi⟩
      rcases hu with rfl | rfl
      · rcases ratInterval_mul_lo_corner J K with ⟨y, hy, z, hz, hu'⟩
        rw [hhi, hu', ← _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hx) (endpoint_mem_bounds hy))
          (endpoint_mem_bounds hz)).2
      · rcases ratInterval_mul_hi_corner J K with ⟨y, hy, z, hz, hu'⟩
        rw [hhi, hu', ← _root_.mul_assoc]
        exact (ratInterval_mul_mem_rat
          (ratInterval_mul_mem_rat (endpoint_mem_bounds hx) (endpoint_mem_bounds hy))
          (endpoint_mem_bounds hz)).2

def RatInterval.prodListTR (xs : List RatInterval) : RatInterval :=
  xs.foldl RatInterval.mul (RatInterval.point 1)

private theorem foldl_mul_eq (acc : RatInterval) (xs : List RatInterval) :
    xs.foldl RatInterval.mul acc = acc.mul (RatInterval.prodList xs) := by
  induction xs generalizing acc with
  | nil => exact (RatInterval.mul_one acc).symm
  | cons I rest ih =>
    simp only [List.foldl_cons, RatInterval.prodList]
    rw [ih, RatInterval.mul_assoc]

theorem RatInterval.prodListTR_eq (xs : List RatInterval) :
    RatInterval.prodListTR xs = RatInterval.prodList xs := by
  unfold RatInterval.prodListTR
  rw [foldl_mul_eq, RatInterval.one_mul]

end RatIntervalArithmetic

section ElementaryEnclosures

def expNegTaylorTermRat (k : ℕ) (x : ℚ) : ℚ :=
  (-x) ^ k / (Nat.factorial k : ℚ)

def expNegTaylorSumRat : ℕ → ℚ → ℚ
  | 0, _ => 0
  | m + 1, x => expNegTaylorSumRat m x + expNegTaylorTermRat m x

private theorem expNegTaylorSumRat_cast (m : ℕ) (x : ℚ) :
    (expNegTaylorSumRat m x : ℝ) =
      ∑ k ∈ Finset.range m, (-(x : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
  induction m with
  | zero => simp [expNegTaylorSumRat]
  | succ k ih =>
    rw [expNegTaylorSumRat, Finset.sum_range_succ, Rat.cast_add, ih]
    simp [expNegTaylorTermRat]

private noncomputable def expNegRem (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) - ∑ k ∈ Finset.range m, (-t) ^ k / (Nat.factorial k : ℝ)

private theorem expNegRem_succ_zero (m : ℕ) : expNegRem (m + 1) 0 = 0 := by
  unfold expNegRem
  rw [Finset.sum_range_succ']
  simp

private theorem hasDerivAt_expNegRem_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (expNegRem (m + 1)) (-expNegRem m t) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).fun_neg).exp
  have hterm : ∀ k : ℕ,
      HasDerivAt (fun s => (-s) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        (-((-t) ^ k / (Nat.factorial k : ℝ))) t := by
    intro k
    have hpow : HasDerivAt (fun s => (-s) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-t) ^ k * (-1)) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id t).fun_neg).fun_pow (k + 1)
    have hdiv := hpow.div_const (Nat.factorial (k + 1) : ℝ)
    convert hdiv using 1
    have hfact : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfact]
    field_simp [hk1]
  have hsum : HasDerivAt
      (fun s => ∑ k ∈ Finset.range (m + 1), (-s) ^ k / (Nat.factorial k : ℝ))
      (-∑ k ∈ Finset.range m, (-t) ^ k / (Nat.factorial k : ℝ)) t := by
    have hfn : (fun s => ∑ k ∈ Finset.range (m + 1), (-s) ^ k / (Nat.factorial k : ℝ)) =
        (fun s => (∑ k ∈ Finset.range m, (-s) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) + 1) := by
      funext s
      rw [Finset.sum_range_succ']
      simp
    rw [hfn]
    have hs := HasDerivAt.fun_sum (u := Finset.range m)
      (A := fun k s => (-s) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
      (A' := fun k => -((-t) ^ k / (Nat.factorial k : ℝ)))
      (fun k _ => hterm k)
    simpa [Finset.sum_neg_distrib] using hs.add_const (1 : ℝ)
  have hsub := hexp.fun_sub hsum
  have heq : -expNegRem m t =
      -Real.exp (-t) - -∑ k ∈ Finset.range m, (-t) ^ k / (Nat.factorial k : ℝ) := by
    unfold expNegRem
    ring
  rw [heq]
  exact hsub

private theorem expNegRem_sign (m : ℕ) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ (-1 : ℝ) ^ m * expNegRem m t := by
  induction m with
  | zero =>
    intro t _
    simpa [expNegRem] using (Real.exp_pos (-t)).le
  | succ k ih =>
    let g : ℝ → ℝ := fun s => (-1 : ℝ) ^ (k + 1) * expNegRem (k + 1) s
    have hderiv : ∀ s : ℝ, HasDerivAt g ((-1 : ℝ) ^ k * expNegRem k s) s := by
      intro s
      have h1 := (hasDerivAt_expNegRem_succ k s).const_mul ((-1 : ℝ) ^ (k + 1))
      convert h1 using 1
      rw [pow_succ]
      ring
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s _ => (hderiv s).differentiableAt.continuousAt.continuousWithinAt
      · exact fun s _ => (hderiv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hderiv s).deriv]
        exact ih s hs.le
    intro t ht
    have hg0 : g 0 = 0 := by simp [g, expNegRem_succ_zero]
    have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)) ht ht
    simpa [g, hg0] using hle

def expNegLowerRat (n : ℕ) (x : ℚ) : ℚ :=
  max 0 (expNegTaylorSumRat (2 * n + 2) x)

def expNegUpperRat (n : ℕ) (x : ℚ) : ℚ :=
  min 1 (expNegTaylorSumRat (2 * n + 1) x)

theorem expNegLowerRat_le_exp (n : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    (expNegLowerRat n x : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  unfold expNegLowerRat
  rw [Rat.cast_max, Rat.cast_zero, expNegTaylorSumRat_cast]
  apply max_le (Real.exp_pos _).le
  have hsign := expNegRem_sign (2 * n + 2) (x : ℝ) (Rat.cast_nonneg.mpr hx)
  have hpow : (-1 : ℝ) ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
    norm_num
  rw [hpow, one_mul] at hsign
  unfold expNegRem at hsign
  linarith

theorem exp_le_expNegUpperRat (n : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    Real.exp (-(x : ℝ)) ≤ (expNegUpperRat n x : ℝ) := by
  unfold expNegUpperRat
  rw [Rat.cast_min, Rat.cast_one, expNegTaylorSumRat_cast]
  apply le_min
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Rat.cast_nonneg.mpr hx))
  · have hsign := expNegRem_sign (2 * n + 1) (x : ℝ) (Rat.cast_nonneg.mpr hx)
    have hpow : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow] at hsign
    unfold expNegRem at hsign
    linarith

def evalExpNegRat (n : ℕ) (I : RatInterval) : RatInterval :=
  ⟨expNegLowerRat n (max 0 I.hi), expNegUpperRat n (max 0 I.lo), by
    have hlo0 : (0 : ℚ) ≤ max 0 I.lo := le_max_left _ _
    have hhi0 : (0 : ℚ) ≤ max 0 I.hi := le_max_left _ _
    have hle : max 0 I.lo ≤ max 0 I.hi := max_le_max_left 0 I.valid
    have hreal : (expNegLowerRat n (max 0 I.hi) : ℝ) ≤
        (expNegUpperRat n (max 0 I.lo) : ℝ) := by
      calc (expNegLowerRat n (max 0 I.hi) : ℝ)
          ≤ Real.exp (-((max 0 I.hi : ℚ) : ℝ)) := expNegLowerRat_le_exp n hhi0
        _ ≤ Real.exp (-((max 0 I.lo : ℚ) : ℝ)) :=
            Real.exp_le_exp.mpr (neg_le_neg (Rat.cast_le.mpr hle))
        _ ≤ (expNegUpperRat n (max 0 I.lo) : ℝ) := exp_le_expNegUpperRat n hlo0
    exact Rat.cast_le.mp hreal⟩

theorem evalExpNegRat_lo_nonneg (n : ℕ) (I : RatInterval) :
    0 ≤ (evalExpNegRat n I).lo :=
  le_max_left _ _

theorem evalExpNegRat_hi_le_one (n : ℕ) (I : RatInterval) :
    (evalExpNegRat n I).hi ≤ 1 :=
  min_le_left _ _

theorem evalExpNegRat_mem (n : ℕ) {I : RatInterval} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : I.containsReal x) :
    (evalExpNegRat n I).containsReal (Real.exp (-x)) := by
  have hhi_ge : x ≤ ((max 0 I.hi : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact le_max_of_le_right hx.2
  have hlo_le : ((max 0 I.lo : ℚ) : ℝ) ≤ x := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hx0 hx.1
  constructor
  · exact (expNegLowerRat_le_exp n (le_max_left 0 I.hi)).trans
      (Real.exp_le_exp.mpr (neg_le_neg hhi_ge))
  · exact (Real.exp_le_exp.mpr (neg_le_neg hlo_le)).trans
      (exp_le_expNegUpperRat n (le_max_left 0 I.lo))

def atanhTwiceSumRat : ℕ → ℚ → ℚ
  | 0, _ => 0
  | m + 1, u => atanhTwiceSumRat m u + 2 * u ^ (2 * m + 1) / (2 * m + 1 : ℚ)

def atanhTwiceLowerRat (n : ℕ) (u : ℚ) : ℚ :=
  atanhTwiceSumRat n u

def atanhTwiceUpperRat (n : ℕ) (u : ℚ) : ℚ :=
  atanhTwiceSumRat n u + 2 * u ^ (2 * n + 1) / ((2 * n + 1 : ℚ) * (1 - u ^ 2))

private theorem atanhTwiceSumRat_cast (n : ℕ) (u : ℚ) :
    (atanhTwiceSumRat n u : ℝ) =
      ∑ k ∈ Finset.range n, 2 * (u : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  induction n with
  | zero => simp [atanhTwiceSumRat]
  | succ m ih =>
    rw [atanhTwiceSumRat, Finset.sum_range_succ, Rat.cast_add, ih]
    congr 1
    push_cast
    ring

private noncomputable def atanhRem (n : ℕ) (t : ℝ) : ℝ :=
  Real.log ((1 + t) / (1 - t)) -
    ∑ k ∈ Finset.range n, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

private theorem atanhRem_zero (n : ℕ) : atanhRem n 0 = 0 := by
  unfold atanhRem
  simp

private theorem hasDerivAt_atanhRem (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (atanhRem n) (2 * t ^ (2 * n) / (1 - t ^ 2)) t := by
  have h1pt : (0 : ℝ) < 1 + t := by linarith
  have h1mt : (0 : ℝ) < 1 - t := by linarith
  have h1mt2 : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
  have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    have hnum : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hden : HasDerivAt (fun s => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hq := hnum.fun_div hden h1mt.ne'
    have hl := hq.log (div_pos h1pt h1mt).ne'
    convert hl using 1
    field_simp [h1pt.ne', h1mt.ne', h1mt2]
    ring
  have hterm : ∀ k : ℕ,
      HasDerivAt (fun s => 2 * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        (2 * t ^ (2 * k)) t := by
    intro k
    have hpow : HasDerivAt (fun s => 2 * s ^ (2 * k + 1))
        (2 * (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k))) t :=
      (hasDerivAt_pow (2 * k + 1) t).const_mul 2
    have hdiv := hpow.div_const (2 * (k : ℝ) + 1)
    convert hdiv using 1
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  have hsum := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k s => 2 * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
    (A' := fun k => 2 * t ^ (2 * k))
    (fun k _ => hterm k)
  have hsub := hlog.fun_sub hsum
  have heq : 2 * t ^ (2 * n) / (1 - t ^ 2) =
      2 / (1 - t ^ 2) - ∑ k ∈ Finset.range n, 2 * t ^ (2 * k) := by
    have hgeom : (∑ k ∈ Finset.range n, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ n := by
      have h := geom_sum_mul (t ^ 2) n
      linarith
    have hsum_eq : ∑ k ∈ Finset.range n, 2 * t ^ (2 * k) =
        2 * ∑ k ∈ Finset.range n, (t ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_mul]
    rw [hsum_eq]
    have ht2n : (t ^ 2) ^ n = t ^ (2 * n) := by rw [← pow_mul]
    field_simp [h1mt2]
    nlinarith [hgeom, ht2n]
  rw [heq]
  exact hsub

private theorem atanhRem_bounds (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ atanhRem n u ∧ atanhRem n u ≤ 2 * u ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2)) := by
  have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hlower : 0 ≤ atanhRem n u := by
    have hmono : MonotoneOn (atanhRem n) (Set.Icc (0 : ℝ) u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · intro t ht
        exact (hasDerivAt_atanhRem n ht.1 (lt_of_le_of_lt ht.2 hu1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd := hasDerivAt_atanhRem n ht.1.le (lt_trans ht.2 hu1)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_atanhRem n ht.1.le (lt_trans ht.2 hu1)).deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
        exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1.le _)) h1mt2.le
    have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    simpa [atanhRem_zero] using hle
  have hupper : atanhRem n u ≤ 2 * u ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2)) := by
    let g : ℝ → ℝ := fun t =>
      2 * t ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2)) - atanhRem n t
    have hg_deriv : ∀ t : ℝ, 0 ≤ t → t < 1 →
        HasDerivAt g (2 * t ^ (2 * n) / (1 - u ^ 2) - 2 * t ^ (2 * n) / (1 - t ^ 2)) t := by
      intro t ht0 ht1
      have hpow : HasDerivAt (fun s => 2 * s ^ (2 * n + 1))
          (2 * (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n))) t :=
        (hasDerivAt_pow (2 * n + 1) t).const_mul 2
      have h1 : HasDerivAt (fun s => 2 * s ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - u ^ 2)))
          (2 * t ^ (2 * n) / (1 - u ^ 2)) t := by
        convert hpow.div_const ((2 * (n : ℝ) + 1) * (1 - u ^ 2)) using 1
        have hn1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hn1, h1mu2_pos.ne']
      exact h1.fun_sub (hasDerivAt_atanhRem n ht0 ht1)
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · intro t ht
        exact (hg_deriv t ht.1 (lt_of_le_of_lt ht.2 hu1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ht.1.le (lt_trans ht.2 hu1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht.1.le (lt_trans ht.2 hu1)).deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
        have hle_den : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hnum_nn : 0 ≤ 2 * t ^ (2 * n) := mul_nonneg (by norm_num) (pow_nonneg ht.1.le _)
        have hdiv : 2 * t ^ (2 * n) / (1 - t ^ 2) ≤ 2 * t ^ (2 * n) / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left hnum_nn h1mu2_pos hle_den
        linarith
    have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    have hg0 : g 0 = 0 := by simp [g, atanhRem_zero]
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith
  exact ⟨hlower, hupper⟩

theorem atanhTwiceLowerRat_le_log (n : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (atanhTwiceLowerRat n u : ℝ) ≤ Real.log ((1 + (u : ℝ)) / (1 - (u : ℝ))) := by
  have hb := (atanhRem_bounds n (Rat.cast_nonneg.mpr hu0) (by exact_mod_cast hu1)).1
  unfold atanhTwiceLowerRat
  rw [atanhTwiceSumRat_cast]
  unfold atanhRem at hb
  linarith

theorem log_le_atanhTwiceUpperRat (n : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + (u : ℝ)) / (1 - (u : ℝ))) ≤ (atanhTwiceUpperRat n u : ℝ) := by
  have hb := (atanhRem_bounds n (Rat.cast_nonneg.mpr hu0) (by exact_mod_cast hu1)).2
  unfold atanhTwiceUpperRat
  rw [Rat.cast_add, atanhTwiceSumRat_cast]
  unfold atanhRem at hb
  have hcast :
      ((2 * u ^ (2 * n + 1) / ((2 * n + 1 : ℚ) * (1 - u ^ 2)) : ℚ) : ℝ) =
      2 * (u : ℝ) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - (u : ℝ) ^ 2)) := by
    push_cast
    ring
  rw [hcast]
  linarith

def logLowerRat (n : ℕ) (x : ℚ) : ℚ :=
  if 1 ≤ x then
    atanhTwiceLowerRat n ((x - 1) / (x + 1))
  else
    -atanhTwiceUpperRat n ((1 - x) / (1 + x))

def logUpperRat (n : ℕ) (x : ℚ) : ℚ :=
  if 1 ≤ x then
    atanhTwiceUpperRat n ((x - 1) / (x + 1))
  else
    -atanhTwiceLowerRat n ((1 - x) / (1 + x))

private theorem cayley_ge_one {x : ℚ} (hx : 1 ≤ x) :
    0 ≤ (x - 1) / (x + 1) ∧ (x - 1) / (x + 1) < 1 ∧
      (1 + (((x - 1) / (x + 1) : ℚ) : ℝ)) / (1 - (((x - 1) / (x + 1) : ℚ) : ℝ)) = (x : ℝ) := by
  have hxp : (0 : ℚ) < x + 1 := by linarith
  have hxpR : (0 : ℝ) < (x : ℝ) + 1 := by exact_mod_cast hxp
  refine ⟨div_nonneg (sub_nonneg.mpr hx) hxp.le, (div_lt_one hxp).mpr (by linarith), ?_⟩
  push_cast
  field_simp [hxpR.ne']
  ring

private theorem cayley_lt_one {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ (1 - x) / (1 + x) ∧ (1 - x) / (1 + x) < 1 ∧
      (1 + (((1 - x) / (1 + x) : ℚ) : ℝ)) / (1 - (((1 - x) / (1 + x) : ℚ) : ℝ)) = (x : ℝ)⁻¹ := by
  have hxp : (0 : ℚ) < 1 + x := by linarith
  have hxpR : (0 : ℝ) < 1 + (x : ℝ) := by exact_mod_cast hxp
  have hxR : (0 : ℝ) < (x : ℝ) := Rat.cast_pos.mpr hx0
  refine ⟨div_nonneg (sub_nonneg.mpr hx1.le) hxp.le, (div_lt_one hxp).mpr (by linarith), ?_⟩
  push_cast
  field_simp [hxpR.ne', hxR.ne']
  ring

theorem logLowerRat_le_log (n : ℕ) {x : ℚ} (hx : 0 < x) :
    (logLowerRat n x : ℝ) ≤ Real.log (x : ℝ) := by
  unfold logLowerRat
  split_ifs with h1
  · rcases cayley_ge_one h1 with ⟨hu0, hu1, heq⟩
    have h := atanhTwiceLowerRat_le_log n hu0 hu1
    rwa [heq] at h
  · have hx1 : x < 1 := lt_of_not_ge h1
    rcases cayley_lt_one hx hx1 with ⟨hu0, hu1, heq⟩
    have h := log_le_atanhTwiceUpperRat n hu0 hu1
    rw [heq, Real.log_inv] at h
    rw [Rat.cast_neg]
    linarith

theorem log_le_logUpperRat (n : ℕ) {x : ℚ} (hx : 0 < x) :
    Real.log (x : ℝ) ≤ (logUpperRat n x : ℝ) := by
  unfold logUpperRat
  split_ifs with h1
  · rcases cayley_ge_one h1 with ⟨hu0, hu1, heq⟩
    have h := log_le_atanhTwiceUpperRat n hu0 hu1
    rwa [heq] at h
  · have hx1 : x < 1 := lt_of_not_ge h1
    rcases cayley_lt_one hx hx1 with ⟨hu0, hu1, heq⟩
    have h := atanhTwiceLowerRat_le_log n hu0 hu1
    rw [heq, Real.log_inv] at h
    rw [Rat.cast_neg]
    linarith

def RatInterval.logEnclose (n : ℕ) (I : RatInterval) (hpos : 0 < I.lo) : RatInterval :=
  ⟨logLowerRat n I.lo, logUpperRat n I.hi, by
    have hhi : 0 < I.hi := lt_of_lt_of_le hpos I.valid
    have hreal : (logLowerRat n I.lo : ℝ) ≤ (logUpperRat n I.hi : ℝ) := by
      calc (logLowerRat n I.lo : ℝ)
          ≤ Real.log (I.lo : ℝ) := logLowerRat_le_log n hpos
        _ ≤ Real.log (I.hi : ℝ) :=
            Real.log_le_log (Rat.cast_pos.mpr hpos) (Rat.cast_le.mpr I.valid)
        _ ≤ (logUpperRat n I.hi : ℝ) := log_le_logUpperRat n hhi
    exact Rat.cast_le.mp hreal⟩

theorem RatInterval.logEnclose_mem (n : ℕ) {I : RatInterval} (hpos : 0 < I.lo) {x : ℝ}
    (hx : I.containsReal x) :
    (I.logEnclose n hpos).containsReal (Real.log x) := by
  have hloR : (0 : ℝ) < (I.lo : ℝ) := Rat.cast_pos.mpr hpos
  have hxR : 0 < x := lt_of_lt_of_le hloR hx.1
  have hhi : 0 < I.hi := lt_of_lt_of_le hpos I.valid
  constructor
  · exact (logLowerRat_le_log n hpos).trans (Real.log_le_log hloR hx.1)
  · exact (Real.log_le_log hxR hx.2).trans (log_le_logUpperRat n hhi)

private theorem negLogOneSub_transform {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ u / (2 - u) ∧ u / (2 - u) < 1 ∧
      Real.log ((1 + ((u / (2 - u) : ℚ) : ℝ)) / (1 - ((u / (2 - u) : ℚ) : ℝ))) =
        -Real.log (1 - (u : ℝ)) := by
  have hden : (0 : ℚ) < 2 - u := by linarith
  have hdenR : (0 : ℝ) < 2 - (u : ℝ) := by exact_mod_cast hden
  have h1muR : (0 : ℝ) < 1 - (u : ℝ) := by
    have : (u : ℝ) < 1 := by exact_mod_cast hu1
    linarith
  refine ⟨div_nonneg hu0 hden.le, (div_lt_one hden).mpr (by linarith), ?_⟩
  have hratio : (1 + ((u / (2 - u) : ℚ) : ℝ)) / (1 - ((u / (2 - u) : ℚ) : ℝ)) =
      (1 - (u : ℝ))⁻¹ := by
    have h1pv : (1 : ℝ) + (u : ℝ) / (2 - (u : ℝ)) = 2 / (2 - (u : ℝ)) := by
      field_simp [hdenR.ne']
      ring
    have h1mv : (1 : ℝ) - (u : ℝ) / (2 - (u : ℝ)) = 2 * (1 - (u : ℝ)) / (2 - (u : ℝ)) := by
      field_simp [hdenR.ne']
      ring
    push_cast
    rw [h1pv, h1mv]
    field_simp [hdenR.ne', h1muR.ne']
  rw [hratio, Real.log_inv]

def evalNegLogOneSubRat (n : ℕ) (u : ℚ) (hu0 : 0 ≤ u) (hu1 : u < 1) : RatInterval :=
  ⟨atanhTwiceLowerRat n (u / (2 - u)), atanhTwiceUpperRat n (u / (2 - u)), by
    rcases negLogOneSub_transform hu0 hu1 with ⟨hv0, hv1, _⟩
    have hreal : (atanhTwiceLowerRat n (u / (2 - u)) : ℝ) ≤
        (atanhTwiceUpperRat n (u / (2 - u)) : ℝ) :=
      (atanhTwiceLowerRat_le_log n hv0 hv1).trans (log_le_atanhTwiceUpperRat n hv0 hv1)
    exact Rat.cast_le.mp hreal⟩

theorem evalNegLogOneSubRat_mem (n : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (evalNegLogOneSubRat n u hu0 hu1).containsReal (-Real.log (1 - (u : ℝ))) := by
  rcases negLogOneSub_transform hu0 hu1 with ⟨hv0, hv1, heq⟩
  constructor
  · rw [← heq]
    exact atanhTwiceLowerRat_le_log n hv0 hv1
  · rw [← heq]
    exact log_le_atanhTwiceUpperRat n hv0 hv1

def evalNegLogOneSubIntervalRat (n : ℕ) (I : RatInterval) (hhi : I.hi < 1) : RatInterval :=
  let uLo := max 0 I.lo
  let uHi := max 0 I.hi
  ⟨atanhTwiceLowerRat n (uLo / (2 - uLo)), atanhTwiceUpperRat n (uHi / (2 - uHi)), by
    have huLo0 : (0 : ℚ) ≤ uLo := le_max_left _ _
    have huHi0 : (0 : ℚ) ≤ uHi := le_max_left _ _
    have huHi1 : uHi < 1 := max_lt (by norm_num) hhi
    have hle : uLo ≤ uHi := max_le_max_left 0 I.valid
    have huLo1 : uLo < 1 := lt_of_le_of_lt hle huHi1
    rcases negLogOneSub_transform huLo0 huLo1 with ⟨hvLo0, hvLo1, heqLo⟩
    rcases negLogOneSub_transform huHi0 huHi1 with ⟨hvHi0, hvHi1, heqHi⟩
    have h1muHi : (0 : ℝ) < 1 - (uHi : ℝ) := by
      have : (uHi : ℝ) < 1 := by exact_mod_cast huHi1
      linarith
    have h1mle : 1 - (uHi : ℝ) ≤ 1 - (uLo : ℝ) := by
      have : (uLo : ℝ) ≤ (uHi : ℝ) := Rat.cast_le.mpr hle
      linarith
    have hreal : (atanhTwiceLowerRat n (uLo / (2 - uLo)) : ℝ) ≤
        (atanhTwiceUpperRat n (uHi / (2 - uHi)) : ℝ) := by
      calc (atanhTwiceLowerRat n (uLo / (2 - uLo)) : ℝ)
          ≤ -Real.log (1 - (uLo : ℝ)) := by
            rw [← heqLo]
            exact atanhTwiceLowerRat_le_log n hvLo0 hvLo1
        _ ≤ -Real.log (1 - (uHi : ℝ)) := neg_le_neg (Real.log_le_log h1muHi h1mle)
        _ ≤ (atanhTwiceUpperRat n (uHi / (2 - uHi)) : ℝ) := by
            rw [← heqHi]
            exact log_le_atanhTwiceUpperRat n hvHi0 hvHi1
    exact Rat.cast_le.mp hreal⟩

theorem evalNegLogOneSubIntervalRat_mem (n : ℕ) {I : RatInterval} (hhi : I.hi < 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : I.containsReal u) :
    (evalNegLogOneSubIntervalRat n I hhi).containsReal (-Real.log (1 - u)) := by
  let uLo : ℚ := max 0 I.lo
  let uHi : ℚ := max 0 I.hi
  have huLo0 : (0 : ℚ) ≤ uLo := le_max_left _ _
  have huHi0 : (0 : ℚ) ≤ uHi := le_max_left _ _
  have huHi1 : uHi < 1 := max_lt (by norm_num) hhi
  have huLo1 : uLo < 1 := lt_of_le_of_lt (max_le_max_left 0 I.valid) huHi1
  rcases negLogOneSub_transform huLo0 huLo1 with ⟨hvLo0, hvLo1, heqLo⟩
  rcases negLogOneSub_transform huHi0 huHi1 with ⟨hvHi0, hvHi1, heqHi⟩
  have huLo_le : (uLo : ℝ) ≤ u := by
    simp only [uLo, Rat.cast_max, Rat.cast_zero]
    exact max_le hu0 hu.1
  have hu_le_uHi : u ≤ (uHi : ℝ) := by
    simp only [uHi, Rat.cast_max, Rat.cast_zero]
    exact le_max_of_le_right hu.2
  have h1muHi : (0 : ℝ) < 1 - (uHi : ℝ) := by
    have : (uHi : ℝ) < 1 := by exact_mod_cast huHi1
    linarith
  have h1mu : (0 : ℝ) < 1 - u := by linarith
  constructor
  · calc (atanhTwiceLowerRat n (uLo / (2 - uLo)) : ℝ)
        ≤ -Real.log (1 - (uLo : ℝ)) := by
          rw [← heqLo]
          exact atanhTwiceLowerRat_le_log n hvLo0 hvLo1
      _ ≤ -Real.log (1 - u) := neg_le_neg (Real.log_le_log h1mu (by linarith))
  · calc -Real.log (1 - u)
        ≤ -Real.log (1 - (uHi : ℝ)) := neg_le_neg (Real.log_le_log h1muHi (by linarith))
      _ ≤ (atanhTwiceUpperRat n (uHi / (2 - uHi)) : ℝ) := by
          rw [← heqHi]
          exact log_le_atanhTwiceUpperRat n hvHi0 hvHi1

def decideExpLeRat (n : ℕ) (a q : ℚ) : Bool :=
  if a ≤ 0 then
    decide (expNegUpperRat n (-a) ≤ q)
  else
    decide (0 < expNegLowerRat n a ∧ 1 ≤ q * expNegLowerRat n a)

def decideLeExpRat (n : ℕ) (q b : ℚ) : Bool :=
  if b ≤ 0 then
    decide (q ≤ expNegLowerRat n (-b))
  else if q ≤ 0 then
    true
  else
    decide (q * expNegUpperRat n b ≤ 1)

def decideLogCertRat (n : ℕ) (I J : RatInterval) : Bool :=
  decide (0 < I.lo) && decideExpLeRat n J.lo I.lo && decideLeExpRat n I.hi J.hi

private theorem decideExpLeRat_sound {n : ℕ} {a q : ℚ}
    (h : decideExpLeRat n a q = true) :
    Real.exp (a : ℝ) ≤ (q : ℝ) := by
  unfold decideExpLeRat at h
  split_ifs at h with ha
  · simp only [decide_eq_true_eq] at h
    have hna : (0 : ℚ) ≤ -a := neg_nonneg.mpr ha
    have hexp := exp_le_expNegUpperRat n hna
    have hq : (expNegUpperRat n (-a) : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr h
    simpa [Rat.cast_neg] using hexp.trans hq
  · simp only [decide_eq_true_eq] at h
    have ha0 : (0 : ℚ) ≤ a := le_of_lt (lt_of_not_ge ha)
    have hlow := expNegLowerRat_le_exp n ha0
    have hlow_pos : (0 : ℝ) < (expNegLowerRat n a : ℝ) := Rat.cast_pos.mpr h.1
    have hmul : (1 : ℝ) ≤ (q : ℝ) * (expNegLowerRat n a : ℝ) := by
      exact_mod_cast h.2
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by nlinarith
    have h1 : (1 : ℝ) ≤ (q : ℝ) * Real.exp (-(a : ℝ)) :=
      hmul.trans (mul_le_mul_of_nonneg_left hlow hq_nonneg)
    have hexp_pos : (0 : ℝ) < Real.exp (a : ℝ) := Real.exp_pos _
    calc Real.exp (a : ℝ)
        = 1 * Real.exp (a : ℝ) := (one_mul _).symm
      _ ≤ ((q : ℝ) * Real.exp (-(a : ℝ))) * Real.exp (a : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = (q : ℝ) * (Real.exp (-(a : ℝ)) * Real.exp (a : ℝ)) := mul_assoc _ _ _
      _ = (q : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem decideLeExpRat_sound {n : ℕ} {q b : ℚ}
    (h : decideLeExpRat n q b = true) :
    (q : ℝ) ≤ Real.exp (b : ℝ) := by
  unfold decideLeExpRat at h
  split_ifs at h with hb hq
  · simp only [decide_eq_true_eq] at h
    have hnb : (0 : ℚ) ≤ -b := neg_nonneg.mpr hb
    have hexp := expNegLowerRat_le_exp n hnb
    have hle : (q : ℝ) ≤ (expNegLowerRat n (-b) : ℝ) := Rat.cast_le.mpr h
    simpa [Rat.cast_neg] using hle.trans hexp
  · exact le_trans (Rat.cast_nonpos.mpr hq) (Real.exp_pos _).le
  · simp only [decide_eq_true_eq] at h
    have hb0 : (0 : ℚ) ≤ b := le_of_lt (lt_of_not_ge hb)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr (le_of_lt (lt_of_not_ge hq))
    have hup := exp_le_expNegUpperRat n hb0
    have hmul : (q : ℝ) * (expNegUpperRat n b : ℝ) ≤ 1 := by exact_mod_cast h
    have h1 : (q : ℝ) * Real.exp (-(b : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hup hq0).trans hmul
    have hexp_pos : (0 : ℝ) < Real.exp (b : ℝ) := Real.exp_pos _
    calc (q : ℝ)
        = (q : ℝ) * (Real.exp (-(b : ℝ)) * Real.exp (b : ℝ)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = ((q : ℝ) * Real.exp (-(b : ℝ))) * Real.exp (b : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ 1 * Real.exp (b : ℝ) := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (b : ℝ) := one_mul _

theorem decideLogCertRat_sound {n : ℕ} {I J : RatInterval}
    (hcert : decideLogCertRat n I J = true) {x : ℝ} (hx : I.containsReal x) :
    J.containsReal (Real.log x) := by
  unfold decideLogCertRat at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hpos, hlo⟩, hhi⟩
  have hloR : (0 : ℝ) < (I.lo : ℝ) := Rat.cast_pos.mpr hpos
  have hxR : 0 < x := lt_of_lt_of_le hloR hx.1
  constructor
  · exact (Real.le_log_iff_exp_le hxR).mpr ((decideExpLeRat_sound hlo).trans hx.1)
  · exact (Real.log_le_iff_le_exp hxR).mpr (hx.2.trans (decideLeExpRat_sound hhi))

def sqrtBisectStepRat (q a b : ℚ) : ℚ × ℚ :=
  let m := (a + b) / 2
  if m ^ 2 ≤ q then (m, b) else (a, m)

def sqrtBisectGoRat (q : ℚ) : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, a, b => (a, b)
  | k + 1, a, b =>
    let p := sqrtBisectStepRat q a b
    sqrtBisectGoRat q k p.1 p.2

def sqrtBisectRat (iters : ℕ) (q : ℚ) : ℚ × ℚ :=
  if q ≤ 0 then (0, 0) else sqrtBisectGoRat q iters 0 (max 1 q)

private theorem sqrtBisectGoRat_spec (q : ℚ) (iters : ℕ) (a b : ℚ)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (ha2 : a ^ 2 ≤ q) (hb2 : q ≤ b ^ 2) :
    0 ≤ (sqrtBisectGoRat q iters a b).1 ∧
      (sqrtBisectGoRat q iters a b).1 ≤ (sqrtBisectGoRat q iters a b).2 ∧
      (sqrtBisectGoRat q iters a b).1 ^ 2 ≤ q ∧
      q ≤ (sqrtBisectGoRat q iters a b).2 ^ 2 := by
  induction iters generalizing a b with
  | zero => exact ⟨ha0, hab, ha2, hb2⟩
  | succ k ih =>
    simp only [sqrtBisectGoRat, sqrtBisectStepRat]
    set m : ℚ := (a + b) / 2 with hm
    have hm0 : 0 ≤ m := by linarith [hm]
    have ham : a ≤ m := by linarith [hm]
    have hmb : m ≤ b := by linarith [hm]
    split_ifs with hm2
    · exact ih m b hm0 hmb hm2 hb2
    · exact ih a m ha0 ham ha2 (le_of_not_ge hm2)

private theorem sqrtBisectRat_spec (iters : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ (sqrtBisectRat iters q).1 ∧
      (sqrtBisectRat iters q).1 ≤ (sqrtBisectRat iters q).2 ∧
      (sqrtBisectRat iters q).1 ^ 2 ≤ q ∧
      q ≤ (sqrtBisectRat iters q).2 ^ 2 := by
  unfold sqrtBisectRat
  split_ifs with hq0
  · have hqz : q = 0 := le_antisymm hq0 hq
    subst hqz
    norm_num
  · have hqpos : 0 < q := lt_of_not_ge hq0
    have hb0 : 0 ≤ max 1 q := le_max_of_le_left zero_le_one
    have hb2 : q ≤ (max 1 q) ^ 2 := by
      rcases le_total q 1 with h1 | h1
      · rw [max_eq_left h1]
        nlinarith
      · rw [max_eq_right h1]
        nlinarith
    exact sqrtBisectGoRat_spec q iters 0 (max 1 q) le_rfl hb0 (by nlinarith) hb2

def evalSqrtRat (iters : ℕ) (I : RatInterval) : RatInterval :=
  ⟨(sqrtBisectRat iters (max 0 I.lo)).1, (sqrtBisectRat iters (max 0 I.hi)).2, by
    have hlo := sqrtBisectRat_spec iters (le_max_left 0 I.lo)
    have hhi := sqrtBisectRat_spec iters (le_max_left 0 I.hi)
    have hle : max 0 I.lo ≤ max 0 I.hi := max_le_max_left 0 I.valid
    have hsq : (sqrtBisectRat iters (max 0 I.lo)).1 ^ 2 ≤
        (sqrtBisectRat iters (max 0 I.hi)).2 ^ 2 :=
      hlo.2.2.1.trans (hle.trans hhi.2.2.2)
    have hhi0 : 0 ≤ (sqrtBisectRat iters (max 0 I.hi)).2 := le_trans hhi.1 hhi.2.1
    nlinarith [hlo.1, hhi0]⟩

theorem evalSqrtRat_lo_nonneg (iters : ℕ) (I : RatInterval) :
    0 ≤ (evalSqrtRat iters I).lo :=
  (sqrtBisectRat_spec iters (le_max_left 0 I.lo)).1

theorem evalSqrtRat_mem (iters : ℕ) {I : RatInterval} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : I.containsReal x) :
    (evalSqrtRat iters I).containsReal (Real.sqrt x) := by
  have hlo := sqrtBisectRat_spec iters (le_max_left 0 I.lo)
  have hhi := sqrtBisectRat_spec iters (le_max_left 0 I.hi)
  have hqLo : ((max 0 I.lo : ℚ) : ℝ) ≤ x := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hx0 hx.1
  have hqHi : x ≤ ((max 0 I.hi : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact le_max_of_le_right hx.2
  constructor
  · have hsq : ((sqrtBisectRat iters (max 0 I.lo)).1 : ℝ) ^ 2 ≤ x := by
      have h1 : ((sqrtBisectRat iters (max 0 I.lo)).1 : ℝ) ^ 2 ≤ ((max 0 I.lo : ℚ) : ℝ) := by
        exact_mod_cast hlo.2.2.1
      exact h1.trans hqLo
    exact (Real.le_sqrt (Rat.cast_nonneg.mpr hlo.1) hx0).mpr hsq
  · have hsq : x ≤ ((sqrtBisectRat iters (max 0 I.hi)).2 : ℝ) ^ 2 := by
      have h1 : ((max 0 I.hi : ℚ) : ℝ) ≤ ((sqrtBisectRat iters (max 0 I.hi)).2 : ℝ) ^ 2 := by
        exact_mod_cast hhi.2.2.2
      exact hqHi.trans h1
    have hhi0 : (0 : ℝ) ≤ ((sqrtBisectRat iters (max 0 I.hi)).2 : ℝ) :=
      Rat.cast_nonneg.mpr (le_trans hhi.1 hhi.2.1)
    exact (Real.sqrt_le_left hhi0).mpr hsq

def RatInterval.sqrtEnclose (I : RatInterval) (lo hi : ℚ)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo_sq : lo ^ 2 ≤ max 0 I.lo) (hhi_sq : max 0 I.hi ≤ hi ^ 2) : RatInterval :=
  ⟨lo, hi, by
    have hsum : 0 ≤ lo + hi := add_nonneg hlo0 hhi0
    have hsq : lo ^ 2 ≤ hi ^ 2 :=
      hlo_sq.trans ((max_le_max_left 0 I.valid).trans hhi_sq)
    rcases eq_or_lt_of_le hsum with hz | hpos
    · linarith [hlo0, hhi0]
    · nlinarith⟩

theorem RatInterval.sqrtEnclose_mem {I : RatInterval} {lo hi : ℚ}
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo_sq : lo ^ 2 ≤ max 0 I.lo) (hhi_sq : max 0 I.hi ≤ hi ^ 2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : I.containsReal x) :
    (RatInterval.sqrtEnclose I lo hi hlo0 hhi0 hlo_sq hhi_sq).containsReal (Real.sqrt x) := by
  have hqLo : ((max 0 I.lo : ℚ) : ℝ) ≤ x := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hx0 hx.1
  have hqHi : x ≤ ((max 0 I.hi : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_zero]
    exact le_max_of_le_right hx.2
  constructor
  · have hsq : (lo : ℝ) ^ 2 ≤ x :=
      (by exact_mod_cast hlo_sq : (lo : ℝ) ^ 2 ≤ ((max 0 I.lo : ℚ) : ℝ)).trans hqLo
    exact (Real.le_sqrt (Rat.cast_nonneg.mpr hlo0) hx0).mpr hsq
  · have hsq : x ≤ (hi : ℝ) ^ 2 :=
      hqHi.trans (by exact_mod_cast hhi_sq : ((max 0 I.hi : ℚ) : ℝ) ≤ (hi : ℝ) ^ 2)
    exact (Real.sqrt_le_left (Rat.cast_nonneg.mpr hhi0)).mpr hsq

def decideSqrtCertRat (I J : RatInterval) : Bool :=
  decide (0 ≤ J.lo ∧ J.lo ^ 2 ≤ max 0 I.lo ∧ max 0 I.hi ≤ J.hi ^ 2)

theorem decideSqrtCertRat_sound {I J : RatInterval}
    (hcert : decideSqrtCertRat I J = true) {x : ℝ} (hx0 : 0 ≤ x) (hx : I.containsReal x) :
    J.containsReal (Real.sqrt x) := by
  unfold decideSqrtCertRat at hcert
  simp only [decide_eq_true_eq] at hcert
  rcases hcert with ⟨hlo0, hlo_sq, hhi_sq⟩
  exact RatInterval.sqrtEnclose_mem hlo0 (le_trans hlo0 J.valid) hlo_sq hhi_sq hx0 hx

end ElementaryEnclosures

section ComputableEvaluators

def evalBettingStepRat (lam : ℚ) (z : RatInterval) : RatInterval :=
  (RatInterval.point 1).add (RatInterval.scale lam z)

theorem evalBettingStepRat_mem (lam : ℚ) {z : RatInterval} {v : ℝ} (hv : z.containsReal v) :
    (evalBettingStepRat lam z).containsReal (1 + (lam : ℝ) * v) := by
  have h1 : (RatInterval.point 1).containsReal (1 : ℝ) := by
    simpa using RatInterval.point_mem 1
  exact RatInterval.add_mem h1 (RatInterval.scale_mem lam hv)

def evalBettingWealthRat (steps : List (ℚ × RatInterval)) : RatInterval :=
  RatInterval.prodList (steps.map fun p => evalBettingStepRat p.1 p.2)

theorem evalBettingWealthRat_mem {steps : List (ℚ × RatInterval)} {zs : List ℝ}
    (h : List.Forall₂ (fun p z => p.2.containsReal z) steps zs) :
    (evalBettingWealthRat steps).containsReal
      (List.zipWith (fun p z => 1 + (p.1 : ℝ) * z) steps zs).prod := by
  unfold evalBettingWealthRat
  apply RatInterval.prodList_mem
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hhead _ ih =>
    exact List.Forall₂.cons (evalBettingStepRat_mem _ hhead) ih

def evalBettingWealthRatTR (steps : List (ℚ × RatInterval)) : RatInterval :=
  steps.foldl (fun acc p => acc.mul (evalBettingStepRat p.1 p.2)) (RatInterval.point 1)

theorem evalBettingWealthRatTR_eq (steps : List (ℚ × RatInterval)) :
    evalBettingWealthRatTR steps = evalBettingWealthRat steps := by
  unfold evalBettingWealthRatTR evalBettingWealthRat
  rw [← RatInterval.prodListTR_eq]
  unfold RatInterval.prodListTR
  rw [List.foldl_map]

theorem evalBettingWealthRatTR_mem {steps : List (ℚ × RatInterval)} {zs : List ℝ}
    (h : List.Forall₂ (fun p z => p.2.containsReal z) steps zs) :
    (evalBettingWealthRatTR steps).containsReal
      (List.zipWith (fun p z => 1 + (p.1 : ℝ) * z) steps zs).prod := by
  rw [evalBettingWealthRatTR_eq]
  exact evalBettingWealthRat_mem h

def evalScalarBettingWealthRatTR (η : ℚ) (scores : List ℚ) : ℚ :=
  scores.foldl (fun acc s => acc * (1 + η * s)) 1

private theorem evalBettingStepRat_point (η s : ℚ) :
    evalBettingStepRat η (RatInterval.point s) = RatInterval.point (1 + η * s) := by
  unfold evalBettingStepRat RatInterval.point RatInterval.add RatInterval.scale
  split_ifs <;> rfl

private theorem ratInterval_point_mul (a b : ℚ) :
    (RatInterval.point a).mul (RatInterval.point b) = RatInterval.point (a * b) := by
  apply ratInterval_ext
  · change min (min (a * b) (a * b)) (min (a * b) (a * b)) = a * b
    simp
  · change max (max (a * b) (a * b)) (max (a * b) (a * b)) = a * b
    simp

private theorem foldl_scalar_betting_eq (η acc : ℚ) (scores : List ℚ) :
    RatInterval.point (scores.foldl (fun a s => a * (1 + η * s)) acc) =
      scores.foldl (fun a s => a.mul (evalBettingStepRat η (RatInterval.point s)))
        (RatInterval.point acc) := by
  induction scores generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    rw [List.foldl_cons, List.foldl_cons, evalBettingStepRat_point, ratInterval_point_mul]
    exact ih (acc * (1 + η * s))

theorem evalScalarBettingWealthRatTR_eq_point (η : ℚ) (scores : List ℚ) :
    RatInterval.point (evalScalarBettingWealthRatTR η scores) =
      evalBettingWealthRat (scores.map fun s => (η, RatInterval.point s)) := by
  rw [← evalBettingWealthRatTR_eq]
  unfold evalScalarBettingWealthRatTR evalBettingWealthRatTR
  rw [List.foldl_map]
  exact foldl_scalar_betting_eq η 1 scores

theorem evalBettingWealthRat_ofFn_mem {T : ℕ} (steps : Fin T → ℚ × RatInterval) (z : Fin T → ℝ)
    (h : ∀ t : Fin T, (steps t).2.containsReal (z t)) :
    (evalBettingWealthRat (List.ofFn steps)).containsReal
      (∏ t : Fin T, (1 + ((steps t).1 : ℝ) * z t)) := by
  unfold evalBettingWealthRat
  rw [List.map_ofFn]
  exact RatInterval.prodList_ofFn_mem
    (fun t => evalBettingStepRat (steps t).1 (steps t).2)
    (fun t => 1 + ((steps t).1 : ℝ) * z t)
    (fun t => evalBettingStepRat_mem (steps t).1 (h t))

def evalPenalizedBettingWealthRat (steps : List (ℚ × RatInterval))
    (pen : RatInterval) (hpen : 0 < pen.lo) : RatInterval :=
  (evalBettingWealthRat steps).divPos pen hpen

theorem evalPenalizedBettingWealthRat_mem {steps : List (ℚ × RatInterval)} {zs : List ℝ}
    (h : List.Forall₂ (fun p z => p.2.containsReal z) steps zs)
    {pen : RatInterval} (hpen : 0 < pen.lo) {p : ℝ} (hp : pen.containsReal p) :
    (evalPenalizedBettingWealthRat steps pen hpen).containsReal
      ((List.zipWith (fun q z => 1 + (q.1 : ℝ) * z) steps zs).prod / p) :=
  RatInterval.divPos_mem hpen (evalBettingWealthRat_mem h) hp

def evalConvexEValueRat (terms : List (ℚ × RatInterval)) : RatInterval :=
  RatInterval.convexComb terms

theorem evalConvexEValueRat_mem {terms : List (ℚ × RatInterval)} {vs : List ℝ}
    (h : List.Forall₂ (fun p v => p.2.containsReal v) terms vs) :
    (evalConvexEValueRat terms).containsReal
      (List.zipWith (fun p v => (p.1 : ℝ) * v) terms vs).sum :=
  RatInterval.convexComb_mem h

theorem evalConvexEValueRat_ofFn_mem {L : ℕ} (w : Fin L → ℚ) (B : Fin L → RatInterval)
    (E : Fin L → ℝ) (h : ∀ ℓ : Fin L, (B ℓ).containsReal (E ℓ)) :
    (evalConvexEValueRat (List.ofFn fun ℓ => (w ℓ, B ℓ))).containsReal
      (∑ ℓ : Fin L, (w ℓ : ℝ) * E ℓ) := by
  unfold evalConvexEValueRat RatInterval.convexComb
  rw [List.map_ofFn]
  exact RatInterval.sumList_ofFn_mem
    (fun ℓ => RatInterval.scale (w ℓ) (B ℓ))
    (fun ℓ => (w ℓ : ℝ) * E ℓ)
    (fun ℓ => RatInterval.scale_mem (w ℓ) (h ℓ))

def evalUniformAvgRat (m : ℕ) (hm : 0 < m) (xs : List RatInterval) : RatInterval :=
  let s := RatInterval.sumList xs
  have hnonneg : (0 : ℚ) ≤ (m : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_pos.mpr hm).le
  ⟨(m : ℚ)⁻¹ * s.lo, (m : ℚ)⁻¹ * s.hi, mul_le_mul_of_nonneg_left s.valid hnonneg⟩

theorem evalUniformAvgRat_mem (m : ℕ) (hm : 0 < m) {xs : List RatInterval} {vs : List ℝ}
    (h : List.Forall₂ RatInterval.containsReal xs vs) :
    (evalUniformAvgRat m hm xs).containsReal ((m : ℝ)⁻¹ * vs.sum) := by
  have hs := RatInterval.sumList_mem h
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  constructor <;> simp only [evalUniformAvgRat, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast]
  · exact mul_le_mul_of_nonneg_left hs.1 hm_nonneg
  · exact mul_le_mul_of_nonneg_left hs.2 hm_nonneg

theorem evalUniformAvgRat_ofFn_mem {m : ℕ} (hm : 0 < m)
    (B : Fin m → RatInterval) (E : Fin m → ℝ)
    (h : ∀ r : Fin m, (B r).containsReal (E r)) :
    (evalUniformAvgRat m hm (List.ofFn B)).containsReal ((m : ℝ)⁻¹ * ∑ r : Fin m, E r) := by
  rw [← list_sum_ofFn]
  exact evalUniformAvgRat_mem m hm (forall₂_ofFn B E h)

def treeBalanceScoreRat (b : Bool) : ℚ :=
  if b then 2 / 3 else -(1 / 3)

def noisyStrataScoreRat (wb : Bool × Bool) : ℚ :=
  (if wb.1 then 1 else 0) - (if wb.2 then 1 else 0)

def evalTreeBalanceBettingRat (lam : ℚ) (obs : List Bool) : RatInterval :=
  evalBettingWealthRat (obs.map fun b => (lam, RatInterval.point (treeBalanceScoreRat b)))

theorem evalTreeBalanceBettingRat_mem (lam : ℚ) (obs : List Bool) :
    (evalTreeBalanceBettingRat lam obs).containsReal
      (obs.map fun b => 1 + (lam : ℝ) * (treeBalanceScoreRat b : ℝ)).prod := by
  unfold evalTreeBalanceBettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun b => (lam, RatInterval.point (treeBalanceScoreRat b)))
        (obs.map fun b => (treeBalanceScoreRat b : ℝ)) =
      obs.map fun b => 1 + (lam : ℝ) * (treeBalanceScoreRat b : ℝ) := by
    induction obs with
    | nil => rfl
    | cons b rest ih => simp [ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons b rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalTreeBalanceBettingRat_ofFn_mem {L : ℕ} (lam : ℚ) (obs : Fin L → Bool) :
    (evalTreeBalanceBettingRat lam (List.ofFn obs)).containsReal
      (∏ t : Fin L, (1 + (lam : ℝ) * (treeBalanceScoreRat (obs t) : ℝ))) := by
  unfold evalTreeBalanceBettingRat
  rw [List.map_ofFn]
  exact evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point (treeBalanceScoreRat (obs t))))
    (fun t => (treeBalanceScoreRat (obs t) : ℝ))
    (fun t => RatInterval.point_mem (treeBalanceScoreRat (obs t)))

def evalNoisyStrataBettingRat (lam : ℚ) (obs : List (Bool × Bool)) : RatInterval :=
  evalBettingWealthRat (obs.map fun wb => (lam, RatInterval.point (noisyStrataScoreRat wb)))

theorem evalNoisyStrataBettingRat_mem (lam : ℚ) (obs : List (Bool × Bool)) :
    (evalNoisyStrataBettingRat lam obs).containsReal
      (obs.map fun wb => 1 + (lam : ℝ) * (noisyStrataScoreRat wb : ℝ)).prod := by
  unfold evalNoisyStrataBettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun wb => (lam, RatInterval.point (noisyStrataScoreRat wb)))
        (obs.map fun wb => (noisyStrataScoreRat wb : ℝ)) =
      obs.map fun wb => 1 + (lam : ℝ) * (noisyStrataScoreRat wb : ℝ) := by
    induction obs with
    | nil => rfl
    | cons wb rest ih => simp [ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons wb rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalNoisyStrataBettingRat_ofFn_mem {L : ℕ} (lam : ℚ) (obs : Fin L → Bool × Bool) :
    (evalNoisyStrataBettingRat lam (List.ofFn obs)).containsReal
      (∏ t : Fin L, (1 + (lam : ℝ) * (noisyStrataScoreRat (obs t) : ℝ))) := by
  unfold evalNoisyStrataBettingRat
  rw [List.map_ofFn]
  exact evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point (noisyStrataScoreRat (obs t))))
    (fun t => (noisyStrataScoreRat (obs t) : ℝ))
    (fun t => RatInterval.point_mem (noisyStrataScoreRat (obs t)))

def twoTimeScoreRat (n1 n2 i : ℕ) (obs : Fin (n1 + 1) × Fin (n2 + 1)) : ℚ :=
  ((if obs.1.1 = i then (i : ℚ) * (1 - (obs.2.1 : ℚ) / (n2 : ℚ)) else 0) -
   (if obs.1.1 = i - 1 then
      ((n1 + 1 - i : ℕ) : ℚ) * ((obs.2.1 : ℚ) / (n2 : ℚ))
    else 0)) / (n1 : ℚ)

theorem twoTimeScoreRat_cast_real (n1 n2 i : ℕ) (obs : Fin (n1 + 1) × Fin (n2 + 1)) :
    (twoTimeScoreRat n1 n2 i obs : ℝ) =
      ((if obs.1.1 = i then (i : ℝ) * (1 - (obs.2.1 : ℝ) / (n2 : ℝ)) else 0) -
       (if obs.1.1 = i - 1 then
          ((n1 + 1 - i : ℕ) : ℝ) * ((obs.2.1 : ℝ) / (n2 : ℝ))
        else 0)) / (n1 : ℝ) := by
  unfold twoTimeScoreRat
  split_ifs <;> push_cast <;> rfl

def evalTwoTimeBettingRat (n1 n2 i : ℕ) (lam : ℚ)
    (obs : List (Fin (n1 + 1) × Fin (n2 + 1))) : RatInterval :=
  evalBettingWealthRatTR
    (obs.map fun ab => (lam, RatInterval.point (twoTimeScoreRat n1 n2 i ab)))

theorem evalTwoTimeBettingRat_mem (n1 n2 i : ℕ) (lam : ℚ)
    (obs : List (Fin (n1 + 1) × Fin (n2 + 1))) :
    (evalTwoTimeBettingRat n1 n2 i lam obs).containsReal
      (obs.map fun ab => 1 + (lam : ℝ) * (twoTimeScoreRat n1 n2 i ab : ℝ)).prod := by
  unfold evalTwoTimeBettingRat
  rw [evalBettingWealthRatTR_eq]
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun ab => (lam, RatInterval.point (twoTimeScoreRat n1 n2 i ab)))
        (obs.map fun ab => (twoTimeScoreRat n1 n2 i ab : ℝ)) =
      obs.map fun ab => 1 + (lam : ℝ) * (twoTimeScoreRat n1 n2 i ab : ℝ) := by
    induction obs with
    | nil => rfl
    | cons ab rest ih => simp [ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons ab rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalTwoTimeBettingRat_ofFn_mem {L : ℕ} (n1 n2 i : ℕ) (lam : ℚ)
    (obs : Fin L → Fin (n1 + 1) × Fin (n2 + 1)) :
    (evalTwoTimeBettingRat n1 n2 i lam (List.ofFn obs)).containsReal
      (∏ t : Fin L, (1 + (lam : ℝ) * (twoTimeScoreRat n1 n2 i (obs t) : ℝ))) := by
  unfold evalTwoTimeBettingRat
  rw [evalBettingWealthRatTR_eq, List.map_ofFn]
  exact evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point (twoTimeScoreRat n1 n2 i (obs t))))
    (fun t => (twoTimeScoreRat n1 n2 i (obs t) : ℝ))
    (fun t => RatInterval.point_mem (twoTimeScoreRat n1 n2 i (obs t)))

theorem evalTwoTimeBettingRat_ofFn_mem_real {L : ℕ} (n1 n2 i : ℕ) (lam : ℚ)
    (obs : Fin L → Fin (n1 + 1) × Fin (n2 + 1)) :
    (evalTwoTimeBettingRat n1 n2 i lam (List.ofFn obs)).containsReal
      (∏ t : Fin L,
        (1 + (lam : ℝ) *
          (((if (obs t).1.1 = i then
               (i : ℝ) * (1 - ((obs t).2.1 : ℝ) / (n2 : ℝ))
             else 0) -
            (if (obs t).1.1 = i - 1 then
               ((n1 + 1 - i : ℕ) : ℝ) * (((obs t).2.1 : ℝ) / (n2 : ℝ))
             else 0)) / (n1 : ℝ)))) := by
  simpa only [← twoTimeScoreRat_cast_real] using
    evalTwoTimeBettingRat_ofFn_mem n1 n2 i lam obs

end ComputableEvaluators

section ExecutableConfidenceSetCert

def decideConfidenceSetRejectionRat (α δ : ℚ) (I : RatInterval) : Bool :=
  decide (δ < α ∧ 1 / (α - δ) ≤ I.lo)

def decideConfidenceSetMembershipRat (α δ : ℚ) (I : RatInterval) : Bool :=
  !decideConfidenceSetRejectionRat α δ I

def decideConfidenceSetInnerWitnessRat (α δ : ℚ) (I : RatInterval) : Bool :=
  decide (δ < α ∧ I.hi < 1 / (α - δ))

def filterPossibilityGridRat {Θ : Type*} (grid : List Θ) (B : Θ → RatInterval)
    (α δ : ℚ) : List Θ :=
  grid.filter (fun θ => decideConfidenceSetMembershipRat α δ (B θ))

theorem decideConfidenceSetRejectionRat_eq_true_iff (α δ : ℚ) (I : RatInterval) :
    decideConfidenceSetRejectionRat α δ I = true ↔ δ < α ∧ 1 / (α - δ) ≤ I.lo := by
  simp [decideConfidenceSetRejectionRat]

theorem decideConfidenceSetRejectionRat_eq_true_iff_real (α δ : ℚ) (I : RatInterval) :
    decideConfidenceSetRejectionRat α δ I = true ↔
      (δ : ℝ) < (α : ℝ) ∧ 1 / ((α : ℝ) - (δ : ℝ)) ≤ (I.lo : ℝ) := by
  rw [decideConfidenceSetRejectionRat_eq_true_iff]
  constructor
  · rintro ⟨hδα, hlo⟩
    refine ⟨Rat.cast_lt.mpr hδα, ?_⟩
    have hcast := Rat.cast_le (K := ℝ).mpr hlo
    simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using hcast
  · rintro ⟨hδα, hlo⟩
    refine ⟨Rat.cast_lt.mp hδα, ?_⟩
    have hcast : ((1 / (α - δ) : ℚ) : ℝ) ≤ (I.lo : ℝ) := by
      simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using hlo
    exact Rat.cast_le.mp hcast

theorem decideConfidenceSetMembershipRat_iff_emitBallConfidenceSetCert {Θ X : Type*}
    (M : Set Θ) (B : Θ → X → RatInterval) {θ : Θ} (hθ : θ ∈ M)
    (α δ : ℚ) (x : X) :
    decideConfidenceSetMembershipRat α δ (B θ x) = true ↔
      θ ∈ (emitBallConfidenceSetCert M (fun θ' x' => (B θ' x').toReal) (α : ℝ) (δ : ℝ) x).toSet := by
  unfold decideConfidenceSetMembershipRat
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideConfidenceSetRejectionRat_eq_true_iff_real]
  by_cases hδα : (δ : ℝ) < (α : ℝ)
  · simp only [emitBallConfidenceSetCert, hδα, ↓reduceIte, CertOutcome.toSet, Set.mem_ofPred_eq,
      RatInterval.toReal, hθ, true_and, not_le]
  · simp only [emitBallConfidenceSetCert, hδα, ↓reduceIte, CertOutcome.toSet, hθ, false_and,
      not_false_eq_true]

theorem computable_ball_confidence_set_sound {Θ X : Type*} [Fintype X]
    (E : Θ → X → ℝ) (B : Θ → X → RatInterval)
    (P Q : Law X) {θ : Θ}
    (hB : ∀ x, (B θ x).containsReal (E θ x))
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun x => decideConfidenceSetMembershipRat α δ (B θ x) = true) ∧
    probability P (fun x => decideConfidenceSetRejectionRat α δ (B θ x) = true) ≤ (α : ℝ) := by
  have hcov_ball := ball_rounded_evalue_cert_sound (Set.univ : Set Θ) E
    (fun θ' x' => (B θ' x').toReal) P Q (Set.mem_univ θ)
    (fun x => (RatInterval.containsReal_iff_toReal (B θ x) (E θ x)).mp (hB x))
    he hQ (Rat.cast_nonneg.mpr hα) hTV
  have hpred_eq :
      (fun x => θ ∈ (emitBallConfidenceSetCert (Set.univ : Set Θ)
        (fun θ' x' => (B θ' x').toReal) (α : ℝ) (δ : ℝ) x).toSet) =
      (fun x => decideConfidenceSetMembershipRat α δ (B θ x) = true) := by
    funext x
    exact propext (decideConfidenceSetMembershipRat_iff_emitBallConfidenceSetCert
      Set.univ B (Set.mem_univ θ) α δ x).symm
  rw [hpred_eq] at hcov_ball
  have hrej_eq :
      (fun x => decideConfidenceSetRejectionRat α δ (B θ x) = true) =
      (fun x => ¬ (decideConfidenceSetMembershipRat α δ (B θ x) = true)) := by
    funext x
    apply propext
    unfold decideConfidenceSetMembershipRat
    cases decideConfidenceSetRejectionRat α δ (B θ x) <;> simp
  have hrej_le : probability P (fun x => decideConfidenceSetRejectionRat α δ (B θ x) = true) ≤ (α : ℝ) := by
    rw [hrej_eq, probability_complement]
    linarith
  exact ⟨hcov_ball, hrej_le⟩

theorem computable_ball_inner_witness_sound {Θ X : Type*}
    (M : Set Θ) (E : Θ → X → ℝ) (B : Θ → X → RatInterval)
    {θ : Θ} (hθ : θ ∈ M) {x : X} (hB : (B θ x).containsReal (E θ x))
    {α δ : ℚ} (hwit : decideConfidenceSetInnerWitnessRat α δ (B θ x) = true) :
    θ ∈ (emitConfidenceSetCert M E (α : ℝ) (δ : ℝ) x).toSet := by
  simp only [decideConfidenceSetInnerWitnessRat, decide_eq_true_eq] at hwit
  have hδα_real : (δ : ℝ) < (α : ℝ) := Rat.cast_lt.mpr hwit.1
  have hhi_real : ((B θ x).toReal).hi < 1 / ((α : ℝ) - (δ : ℝ)) := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hwit.2
    simpa [RatInterval.toReal, Rat.cast_div, Rat.cast_sub, Rat.cast_one] using hcast
  exact ball_inner_witness_sound M E (fun θ' x' => (B θ' x').toReal) hθ
    ((RatInterval.containsReal_iff_toReal (B θ x) (E θ x)).mp hB) hδα_real hhi_real

theorem mem_filterPossibilityGridRat_iff {Θ : Type*} (grid : List Θ) (B : Θ → RatInterval)
    (α δ : ℚ) (θ : Θ) :
    θ ∈ filterPossibilityGridRat grid B α δ ↔
      θ ∈ grid ∧ decideConfidenceSetMembershipRat α δ (B θ) = true := by
  simp [filterPossibilityGridRat]

theorem filterPossibilityGridRat_sound {Θ X : Type*} [Fintype X]
    (grid : List Θ) (E : Θ → X → ℝ) (B : Θ → X → RatInterval)
    (P Q : Law X) {θ : Θ} (hθ : θ ∈ grid)
    (hB : ∀ x, (B θ x).containsReal (E θ x))
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun x => θ ∈ filterPossibilityGridRat grid (fun θ' => B θ' x) α δ) := by
  have hcov := (computable_ball_confidence_set_sound E B P Q hB he hQ hα hTV).1
  have heq :
      (fun x => θ ∈ filterPossibilityGridRat grid (fun θ' => B θ' x) α δ) =
      (fun x => decideConfidenceSetMembershipRat α δ (B θ x) = true) := by
    funext x
    apply propext
    simp [mem_filterPossibilityGridRat_iff, hθ]
  rw [heq]
  exact hcov

def decideConfidenceSetRejectionRatChecked (α δ : ℚ) (I : RatInterval) : Bool :=
  decide (0 ≤ δ ∧ 0 < α ∧ δ < α ∧ 1 / (α - δ) ≤ I.lo)

def decideConfidenceSetMembershipRatChecked (α δ : ℚ) (I : RatInterval) : Bool :=
  !decideConfidenceSetRejectionRatChecked α δ I

theorem decideConfidenceSetRejectionRatChecked_eq_true_iff (α δ : ℚ) (I : RatInterval) :
    decideConfidenceSetRejectionRatChecked α δ I = true ↔
      0 ≤ δ ∧ 0 < α ∧ δ < α ∧ 1 / (α - δ) ≤ I.lo := by
  simp [decideConfidenceSetRejectionRatChecked]

theorem decideConfidenceSetRejectionRatChecked_imp_rejection (α δ : ℚ) (I : RatInterval)
    (h : decideConfidenceSetRejectionRatChecked α δ I = true) :
    decideConfidenceSetRejectionRat α δ I = true := by
  rw [decideConfidenceSetRejectionRatChecked_eq_true_iff] at h
  rw [decideConfidenceSetRejectionRat_eq_true_iff]
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem decideConfidenceSetRejectionRatChecked_eq_of_nonneg {α δ : ℚ} (hδ : 0 ≤ δ) (I : RatInterval) :
    decideConfidenceSetRejectionRatChecked α δ I = decideConfidenceSetRejectionRat α δ I := by
  apply Bool.eq_iff_iff.mpr
  rw [decideConfidenceSetRejectionRatChecked_eq_true_iff, decideConfidenceSetRejectionRat_eq_true_iff]
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨hδ, lt_of_le_of_lt hδ h.1, h.1, h.2⟩

theorem decideConfidenceSetRejectionRatChecked_false_of_neg_delta {α δ : ℚ} (hδ : δ < 0)
    (I : RatInterval) :
    decideConfidenceSetRejectionRatChecked α δ I = false := by
  rw [Bool.eq_false_iff, ne_eq, decideConfidenceSetRejectionRatChecked_eq_true_iff]
  intro h
  exact not_le_of_gt hδ h.1

theorem decideConfidenceSetRejectionRatChecked_false_of_nonpos_alpha {α δ : ℚ} (hα : α ≤ 0)
    (I : RatInterval) :
    decideConfidenceSetRejectionRatChecked α δ I = false := by
  rw [Bool.eq_false_iff, ne_eq, decideConfidenceSetRejectionRatChecked_eq_true_iff]
  intro h
  exact not_lt_of_ge hα h.2.1

theorem computable_ball_confidence_set_checked_sound {Θ X : Type*} [Fintype X]
    (E : Θ → X → ℝ) (B : Θ → X → RatInterval)
    (P Q : Law X) {θ : Θ}
    (hB : ∀ x, (B θ x).containsReal (E θ x))
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun x => decideConfidenceSetMembershipRatChecked α δ (B θ x) = true) ∧
    probability P (fun x => decideConfidenceSetRejectionRatChecked α δ (B θ x) = true) ≤ (α : ℝ) := by
  have hbase := computable_ball_confidence_set_sound E B P Q hB he hQ hα hTV
  have hrej : probability P (fun x => decideConfidenceSetRejectionRatChecked α δ (B θ x) = true) ≤
      probability P (fun x => decideConfidenceSetRejectionRat α δ (B θ x) = true) := by
    unfold probability
    apply Finset.sum_le_sum
    intro x _
    by_cases hc : decideConfidenceSetRejectionRatChecked α δ (B θ x) = true
    · have hr := decideConfidenceSetRejectionRatChecked_imp_rejection α δ (B θ x) hc
      simp [hc, hr]
    · by_cases hr : decideConfidenceSetRejectionRat α δ (B θ x) = true
      · simp [hc, hr, P.nonneg x]
      · simp [hc, hr]
  have hrej_le :
      probability P (fun x => decideConfidenceSetRejectionRatChecked α δ (B θ x) = true) ≤ (α : ℝ) :=
    hrej.trans hbase.2
  have hmem_eq :
      (fun x => decideConfidenceSetRejectionRatChecked α δ (B θ x) = true) =
      (fun x => ¬ (decideConfidenceSetMembershipRatChecked α δ (B θ x) = true)) := by
    funext x
    apply propext
    unfold decideConfidenceSetMembershipRatChecked
    cases decideConfidenceSetRejectionRatChecked α δ (B θ x) <;> simp
  have hcov :
      1 - (α : ℝ) ≤
        probability P (fun x => decideConfidenceSetMembershipRatChecked α δ (B θ x) = true) := by
    rw [hmem_eq, probability_complement] at hrej_le
    linarith
  exact ⟨hcov, hrej_le⟩

end ExecutableConfidenceSetCert

section KernelVerifiedWitnesses

theorem witness_rejection_cert_true :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalBettingWealthRat
        [ (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩),
          (1 / 2, ⟨5 / 2, 27 / 10, by norm_num⟩) ]) = true := by
  decide +kernel

theorem witness_inner_cert_true :
    decideConfidenceSetInnerWitnessRat (1 / 20) (1 / 100)
      (evalBettingWealthRat
        [ (1 / 2, ⟨1, 6 / 5, by norm_num⟩),
          (1 / 2, ⟨1, 6 / 5, by norm_num⟩),
          (1 / 2, ⟨1, 6 / 5, by norm_num⟩) ]) = true := by
  decide +kernel

theorem witness_uninformative_budget :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 10) (RatInterval.point 1000) = false := by
  decide +kernel

theorem witness_convex_combination_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalConvexEValueRat
        [ (1 / 2, ⟨40, 42, by norm_num⟩),
          (1 / 2, ⟨12, 14, by norm_num⟩) ]) = true := by
  decide +kernel

theorem witness_uniform_avg_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalUniformAvgRat 2 (by decide)
        [ ⟨40, 42, by norm_num⟩,
          ⟨12, 14, by norm_num⟩ ]) = true := by
  decide +kernel

theorem witness_filter_grid :
    filterPossibilityGridRat [0, 1, 2]
      (fun k =>
        if k = 0 then ⟨30, 32, by norm_num⟩
        else if k = 1 then ⟨10, 12, by norm_num⟩
        else ⟨24, 26, by norm_num⟩)
      (1 / 20) (1 / 100) = [1, 2] := by
  decide +kernel

theorem witness_treeBalance_betting_rejects_seedBank :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalTreeBalanceBettingRat (-1)
        [false, false, false, false, true, false, false, false,
         false, false, false, false, false, false, false, false, false]) = true := by
  decide +kernel

theorem witness_noisyStrata_betting_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalNoisyStrataBettingRat (1 / 2)
        [(true, false), (true, false), (true, true), (true, false),
         (true, false), (false, true), (true, false), (true, false),
         (false, false), (true, false), (true, false), (true, false),
         (true, false)]) = true := by
  decide +kernel

theorem witness_twoTime_betting_rejects :
    decideConfidenceSetRejectionRatChecked (1 / 20) (1 / 100)
      (evalTwoTimeBettingRat 2 1 2 (1 / 2)
        [(⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨1, by decide⟩, ⟨1, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨2, by decide⟩, ⟨0, by decide⟩)]) = true := by
  decide +kernel

theorem witness_expNeg_enclosure :
    (36 / 100 : ℚ) ≤ (evalExpNegRat 4 (RatInterval.point 1)).lo ∧
      (evalExpNegRat 4 (RatInterval.point 1)).hi ≤ (37 / 100 : ℚ) := by
  decide +kernel

theorem witness_log_enclosure :
    (69 / 100 : ℚ) ≤ (RatInterval.logEnclose 4 (RatInterval.point 2) (by decide)).lo ∧
      (RatInterval.logEnclose 4 (RatInterval.point 2) (by decide)).hi ≤ (70 / 100 : ℚ) := by
  decide +kernel

theorem witness_negLogOneSub_enclosure :
    (69 / 100 : ℚ) ≤ (evalNegLogOneSubRat 4 (1 / 2) (by norm_num) (by norm_num)).lo ∧
      (evalNegLogOneSubRat 4 (1 / 2) (by norm_num) (by norm_num)).hi ≤ (70 / 100 : ℚ) := by
  decide +kernel

theorem witness_sqrt_enclosure :
    (141 / 100 : ℚ) ≤ (evalSqrtRat 10 (RatInterval.point 2)).lo ∧
      (evalSqrtRat 10 (RatInterval.point 2)).hi ≤ (142 / 100 : ℚ) := by
  decide +kernel

theorem witness_checked_rejects_neg_delta :
    decideConfidenceSetRejectionRatChecked (1 / 20) (-(1 / 100)) (RatInterval.point 1000) = false := by
  decide +kernel

theorem witness_checked_rejects_nonpos_alpha :
    decideConfidenceSetRejectionRatChecked 0 (-(1 / 100)) (RatInterval.point 1000) = false := by
  decide +kernel

end KernelVerifiedWitnesses

end Rhone.Statistics.EValues
