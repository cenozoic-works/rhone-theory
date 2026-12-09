/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Mean block loss under uniform finite paintbox occupancy -/

@[expose] public section

namespace Rhone.Coalescent

open Finset

private theorem uniformPaintbox_avoidance_count {m : ℕ} (b : ℕ) (c : Fin m) :
    (univ.filter fun g : Fin b → Fin m => c ∉ univ.image g).card = (m - 1) ^ b := by
  classical
  let E : {g : Fin b → Fin m // c ∉ univ.image g} ≃ (Fin b → {x : Fin m // x ≠ c}) :=
    { toFun := fun g i => ⟨g.1 i, fun h => g.2 (mem_image.2 ⟨i, mem_univ i, h⟩)⟩
      invFun := fun g => ⟨fun i => (g i).1, by
        intro hc
        obtain ⟨i, _, hi⟩ := mem_image.1 hc
        exact (g i).2 hi⟩
      left_inv := fun g => Subtype.ext rfl
      right_inv := fun _ => rfl }
  have hc : Fintype.card {x : Fin m // x ≠ c} = m - 1 := by
    rw [Fintype.card_subtype_compl (fun x : Fin m => x = c), Fintype.card_fin]
    simp
  have he := Fintype.card_congr E
  rw [Fintype.card_fun, Fintype.card_fin, hc] at he
  simpa only [Fintype.card_subtype] using he

private theorem uniformPaintbox_used_count {m : ℕ} (b : ℕ) (c : Fin m) :
    (univ.filter fun g : Fin b → Fin m => c ∈ univ.image g).card = m ^ b - (m - 1) ^ b := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin b → Fin m)))
    (fun g => c ∈ univ.image g)
  rw [uniformPaintbox_avoidance_count b c, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem uniformPaintbox_sum_occupied (b m : ℕ) :
    (∑ g : Fin b → Fin m, ((univ.image g).card : ℝ)) =
      (m : ℝ) * ((m : ℝ) ^ b - ((m - 1 : ℕ) : ℝ) ^ b) := by
  classical
  have h (g : Fin b → Fin m) :
      ((univ.image g).card : ℝ) = ∑ c : Fin m, if c ∈ univ.image g then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : univ.filter (fun c : Fin m => c ∈ univ.image g) = univ.image g := by
      ext c
      simp
    rw [he]
  simp_rw [h]
  rw [sum_comm]
  have hcols (c : Fin m) : (∑ g : Fin b → Fin m, if c ∈ univ.image g then (1 : ℝ) else 0) =
      (m : ℝ) ^ b - ((m - 1 : ℕ) : ℝ) ^ b := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, uniformPaintbox_used_count]
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) _), Nat.cast_pow, Nat.cast_pow]
  simp_rw [hcols]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem uniformPaintbox_mean_loss (b m : ℕ) (hm : 0 < m) :
    (∑ g : Fin b → Fin m, ((b : ℝ) - (univ.image g).card)) / (m : ℝ) ^ b =
      (b : ℝ) - (m : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ b) := by
  have hm₀ : (m : ℝ) ≠ 0 := by positivity
  have hdiv : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_div, div_self hm₀]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, uniformPaintbox_sum_occupied, ← hdiv, div_pow]
  have hp : (m : ℝ) ^ b ≠ 0 := pow_ne_zero _ hm₀
  field_simp

theorem one_sub_pow_le_binomial_three (b : ℕ) {u : ℝ} (hu' : u ≤ 1) :
    1 - (1 - u) ^ b ≤
      (b : ℝ) * u - (b.choose 2 : ℝ) * u ^ 2 + (b.choose 3 : ℝ) * u ^ 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hp := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hu')
    have h₃ : 0 ≤ (b.choose 3 : ℝ) * u ^ 4 := by positivity
    calc
      _ = u + (1 - u) * (1 - (1 - u) ^ b) := by rw [pow_succ]; ring
      _ ≤ u + (1 - u) *
          ((b : ℝ) * u - (b.choose 2 : ℝ) * u ^ 2 + (b.choose 3 : ℝ) * u ^ 3) :=
        add_le_add_right hp _
      _ ≤ _ := by
        rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
        push_cast
        linarith only [h₃]

theorem uniformPaintbox_mean_loss_lower (b m : ℕ) (hm : 0 < m) (hb : b ≤ m) :
    (b : ℝ) * ((b : ℝ) - 1) / (3 * (m : ℝ)) ≤
      (∑ g : Fin b → Fin m, ((b : ℝ) - (univ.image g).card)) / (m : ℝ) ^ b := by
  rw [uniformPaintbox_mean_loss b m hm]
  have hm' : (0 : ℝ) < m := by positivity
  have h := one_sub_pow_le_binomial_three b (u := 1 / (m : ℝ))
    ((div_le_one hm').2 (by exact_mod_cast (by omega : 1 ≤ m)))
  have h' := mul_le_mul_of_nonneg_left h hm'.le
  have hchoose : (b.choose 3 : ℝ) * 3 ≤ ((m : ℝ) * (b.choose 2 : ℝ)) := by
    have he := Nat.choose_mul (n := b) (k := 3) (s := 2) (by decide)
    norm_num at he
    have hnat : b.choose 3 * 3 ≤ m * b.choose 2 := by
      rw [he, mul_comm m]
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hb)
    exact_mod_cast hnat
  have hA : (m : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ b) ≤
      (b : ℝ) - (b.choose 2 : ℝ) / (m : ℝ) + (b.choose 3 : ℝ) / (m : ℝ) ^ 2 := by
    refine h'.trans_eq ?_
    field_simp
  have hB : (b.choose 3 : ℝ) / (m : ℝ) ^ 2 ≤ (b.choose 2 : ℝ) / (3 * (m : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hchoose hm'.le]
  have hC := hA.trans (add_le_add_right hB ((b : ℝ) - (b.choose 2 : ℝ) / (m : ℝ)))
  have he : (b : ℝ) - (b.choose 2 : ℝ) / (m : ℝ) + (b.choose 2 : ℝ) / (3 * (m : ℝ)) =
      (b : ℝ) - (b : ℝ) * ((b : ℝ) - 1) / (3 * (m : ℝ)) := by
    rw [Nat.cast_choose_two]
    field_simp
    ring
  rw [he] at hC
  linarith

end Rhone.Coalescent
