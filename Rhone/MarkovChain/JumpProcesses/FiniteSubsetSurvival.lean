/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.FiniteDimLaw

/-! # Exponential survival bounds from a uniform subset exit rate -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Finset Set

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem exp_neg_mul_le_semigroup_sum (R : RateChain S) (C : Finset S)
    {δ t : ℝ} (ht : 0 ≤ t)
    (hδ : ∀ a ∈ C, ∑ b ∈ univ \ C, R.Q a b ≤ δ) {a : S} (ha : a ∈ C) :
    Real.exp (-δ * t) ≤ ∑ b ∈ C, R.semigroup t a b := by
  let u (s : ℝ) : ℝ := ∑ b ∈ C, R.semigroup s a b
  let v (s : ℝ) : ℝ := ∑ z, R.semigroup s a z * ∑ b ∈ C, R.Q z b
  have hu (s : ℝ) : HasDerivAt u (v s) s := by
    have h := HasDerivAt.fun_sum (u := C) fun b _ => R.hasDerivAt_semigroup s a b
    change HasDerivAt u (∑ b ∈ C, (R.semigroup s * R.Q) a b) s at h
    have he : (∑ b ∈ C, (R.semigroup s * R.Q) a b) = v s := by
      simp only [Matrix.mul_apply, v]
      rw [sum_comm]
      simp only [mul_sum]
    rwa [he] at h
  have hbound (s : ℝ) (hs : 0 ≤ s) : -δ * u s ≤ v s := by
    have hterm (z : S) :
        (if z ∈ C then -δ * R.semigroup s a z else 0) ≤
          R.semigroup s a z * ∑ b ∈ C, R.Q z b := by
      by_cases hz : z ∈ C
      · rw [ite_eq_left hz, mul_comm (-δ)]
        apply mul_le_mul_of_nonneg_left _ (R.semigroup_nonneg hs _ _)
        have h := sum_sdiff C.subset_univ (f := R.Q z)
        rw [R.row_sum] at h
        linarith [hδ z hz]
      · rw [ite_eq_right hz]
        exact mul_nonneg (R.semigroup_nonneg hs _ _) (sum_nonneg fun b hb =>
          R.off_diag_nonneg _ _ (fun he => hz (he.symm ▸ hb)))
    have hsum := sum_le_sum (s := (univ : Finset S)) (fun z _ => hterm z)
    rw [← sum_filter, filter_mem_eq_inter, Finset.univ_inter, ← mul_sum] at hsum
    exact hsum
  let w (s : ℝ) : ℝ := Real.exp (δ * s) * u s
  let w' (s : ℝ) : ℝ := Real.exp (δ * s) * (δ * u s + v s)
  have hd (s : ℝ) : HasDerivAt w (w' s) s := by
    have h := (((hasDerivAt_id s).const_mul δ).exp).mul (hu s)
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one, w']
      ring
  have hmono : MonotoneOn w (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => mul_nonneg (Real.exp_pos _).le
        (by have h := hbound s (interior_subset hs); linarith))
  have h0 : w 0 = 1 := by
    simp [w, u, R.semigroup_zero, Matrix.one_apply, sum_ite_eq, ha]
  have h := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  rw [h0] at h
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  simpa only [w, u, mul_comm (Real.exp (δ * t))] using h

open Classical in
theorem exp_neg_mul_le_sum_fddMass_subset (R : RateChain S) (C : Finset S)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ a ∈ C, ∑ b ∈ univ \ C, R.Q a b ≤ δ)
    {a : S} (ha : a ∈ C) {T : ℝ} (hT : 0 ≤ T)
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t)
    (ht₀ : ∀ i, 0 ≤ t i) (htT : ∀ i, t i ≤ T) :
    Real.exp (-δ * T) ≤ ∑ y with ∀ i, y i ∈ C, R.fddMass a t y := by
  induction k generalizing a T with
  | zero =>
    simp only [Fin.forall_fin_zero, filter_true, Fintype.sum_unique, fddMass, Finset.univ_eq_empty,
      Finset.prod_empty]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ₀) hT)
  | succ k ih =>
    let u (i : Fin k) := t i.succ - t 0
    have htu : Monotone u := fun i j hij => sub_le_sub_right (ht (Fin.succ_le_succ_iff.2 hij)) _
    have h0u (i : Fin k) : 0 ≤ u i := sub_nonneg.mpr (ht (Fin.zero_le _))
    have hTu (i : Fin k) : u i ≤ T - t 0 := sub_le_sub_right (htT i.succ) _
    have hTu₀ : 0 ≤ T - t 0 := sub_nonneg.mpr (htT 0)
    have hcons (b : S) (y : Fin k → S) :
        (∀ i, (Fin.cons b y : Fin (k + 1) → S) i ∈ C) ↔ b ∈ C ∧ ∀ i, y i ∈ C := by
      constructor
      · intro h
        exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
      · rintro ⟨hb, hy⟩ i
        exact Fin.cases (by simpa using hb) (fun j => by simpa using hy j) i
    have hrec :
        (∑ y with ∀ i, y i ∈ C, R.fddMass a t y) =
          ∑ b ∈ C, R.semigroup (t 0) a b *
            ∑ y with ∀ i, y i ∈ C, R.fddMass b u y := by
      rw [sum_filter, sum_fin_succ_tuple]
      have hrow (b : S) :
          (∑ y : Fin k → S, if ∀ i, (Fin.cons b y : Fin (k + 1) → S) i ∈ C then
            R.fddMass a t (Fin.cons b y) else 0) =
              if b ∈ C then R.semigroup (t 0) a b *
                (∑ y with ∀ i, y i ∈ C, R.fddMass b u y) else 0 := by
        by_cases hb : b ∈ C
        · rw [ite_eq_left hb, sum_filter, mul_sum]
          apply sum_congr rfl
          intro y _
          simp only [hcons, hb, true_and, fddMass_succ, Fin.cons_zero, Fin.tail_cons, mul_ite,
            mul_zero, u]
        · simp [hcons, hb]
      simp_rw [hrow]
      rw [← sum_filter, filter_mem_eq_inter, Finset.univ_inter]
    rw [hrec]
    calc
      Real.exp (-δ * T) =
          Real.exp (-δ * t 0) * Real.exp (-δ * (T - t 0)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (∑ b ∈ C, R.semigroup (t 0) a b) * Real.exp (-δ * (T - t 0)) :=
        mul_le_mul_of_nonneg_right (R.exp_neg_mul_le_semigroup_sum C (ht₀ 0) hδ ha)
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_left (ih hb hTu₀ u htu h0u hTu) (R.semigroup_nonneg (ht₀ 0) _ _)

end Rhone.MarkovChain.RateChain
