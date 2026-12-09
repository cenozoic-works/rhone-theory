/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Rhone.Coalescent.MohleSagitov.CentralPowerDefect
public import Mathlib.Tactic

/-! # Falling factorials against powers in offspring-number sums -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open Finset

theorem descFactorial_le_pow_real (n k : ℕ) : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
  exact_mod_cast Nat.descFactorial_le_pow n k

theorem descFactorial_le_two_mul_pow (n m : ℕ) :
    (n.descFactorial (m + 2) : ℝ) ≤ (n.descFactorial 2 : ℝ) * (n : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have h1 : ((n - (m + 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (m + 2)
    have h2 : (0 : ℝ) ≤ (n.descFactorial (m + 2) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ ((n - (m + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((n - (m + 2) : ℕ) : ℝ) * (n.descFactorial (m + 2) : ℝ)
        ≤ (n : ℝ) * ((n.descFactorial 2 : ℝ) * (n : ℝ) ^ m) :=
          mul_le_mul h1 ih h2 (Nat.cast_nonneg n)
      _ = (n.descFactorial 2 : ℝ) * ((n : ℝ) ^ m * n) := by ring

theorem pow_sub_descFactorial_le (n m : ℕ) :
    (n : ℝ) ^ (m + 1) - (n.descFactorial (m + 1) : ℝ) ≤ ((m : ℝ) * (m + 1) / 2) * (n : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    have h1 : ((n : ℝ) - (m + 1 : ℕ)) ≤ ((n - (m + 1) : ℕ) : ℝ) := by
      rcases le_or_gt (m + 1) n with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h.le]
        simp only [Nat.cast_zero]
        have : (n : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast h.le
        linarith
    have h2 : (0 : ℝ) ≤ (n.descFactorial (m + 1) : ℝ) := Nat.cast_nonneg _
    have h3 := descFactorial_le_pow_real n (m + 1)
    have h4 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hA := mul_le_mul_of_nonneg_right h1 h2
    have hB := mul_le_mul_of_nonneg_left ih h4
    have hC := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    have e1 : (n : ℝ) ^ (m + 1 + 1) = n * (n : ℝ) ^ (m + 1) := by ring
    have e2 : (n : ℝ) * (((m : ℝ) * (m + 1) / 2) * (n : ℝ) ^ m) =
        ((m : ℝ) * (m + 1) / 2) * (n : ℝ) ^ (m + 1) := by ring
    push_cast at hA ⊢
    nlinarith [hA, hB, hC, e1, e2]

section Offspring

variable {N : ℕ}

def offP (ν : Fin N → ℕ) (k : ℕ) : ℝ := ∑ i, ((ν i : ℝ) / N) ^ k

def offF (ν : Fin N → ℕ) (k : ℕ) : ℝ := ∑ i, ((ν i).descFactorial k : ℝ) / (N : ℝ) ^ k

def offDiag (ν : Fin N → ℕ) (a b : ℕ) : ℝ :=
  ∑ i, ((ν i).descFactorial a : ℝ) / (N : ℝ) ^ a * (((ν i).descFactorial b : ℝ) / (N : ℝ) ^ b)

theorem coord_sub_le (n k : ℕ) (hN : 0 < N) :
    ((n : ℝ) / N) ^ (k + 1) - (n.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1) ≤
      ((k : ℝ) * (k + 1) / 2) / N * ((n : ℝ) / N) ^ k := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ (k + 1) := pow_pos hNr _
  have e : ((k : ℝ) * (k + 1) / 2) / N * ((n : ℝ) / N) ^ k =
      (((k : ℝ) * (k + 1) / 2) * (n : ℝ) ^ k) / (N : ℝ) ^ (k + 1) := by
    rw [div_pow, pow_succ]
    field_simp
  rw [e, div_pow, ← sub_div]
  exact div_le_div_of_nonneg_right (pow_sub_descFactorial_le n k) hpos.le

theorem coord_f_le (n k : ℕ) (hN : 0 < N) :
    (n.descFactorial k : ℝ) / (N : ℝ) ^ k ≤ ((n : ℝ) / N) ^ k := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) _
  rw [div_pow]
  exact div_le_div_of_nonneg_right (descFactorial_le_pow_real n k) hpos.le

end Offspring

section Sums

variable {N : ℕ} {ν : Fin N → ℕ}

theorem y_nonneg (ν : Fin N → ℕ) (i : Fin N) : 0 ≤ (ν i : ℝ) / N := by positivity

theorem y_le_one (hsum : ∑ i, ν i = N) (hN : 0 < N) (i : Fin N) : (ν i : ℝ) / N ≤ 1 := by
  have h : ν i ≤ N := hsum ▸ Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  rw [div_le_one (Nat.cast_pos.mpr hN)]
  exact_mod_cast h

theorem offP_one (hsum : ∑ i, ν i = N) (hN : 0 < N) : offP ν 1 = 1 := by
  unfold offP
  simp only [pow_one]
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.mpr hN.ne')]

theorem offP_nonneg (ν : Fin N → ℕ) (k : ℕ) : 0 ≤ offP ν k :=
  Finset.sum_nonneg fun i _ => pow_nonneg (y_nonneg ν i) k

theorem offP_le_one (hsum : ∑ i, ν i = N) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) :
    offP ν k ≤ 1 := by
  rw [← offP_one hsum hN]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [pow_one] using pow_le_pow_of_le_one (y_nonneg ν i) (y_le_one hsum hN i) hk

theorem offP_le_two (hsum : ∑ i, ν i = N) (hN : 0 < N) {k : ℕ} (hk : 2 ≤ k) :
    offP ν k ≤ offP ν 2 :=
  Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (y_nonneg ν i) (y_le_one hsum hN i) hk

theorem offF_nonneg (ν : Fin N → ℕ) (k : ℕ) : 0 ≤ offF ν k :=
  Finset.sum_nonneg fun i _ => by positivity

theorem offF_le_offP (hN : 0 < N) (k : ℕ) : offF ν k ≤ offP ν k :=
  Finset.sum_le_sum fun i _ => coord_f_le (ν i) k hN

theorem offF_two (hsum : ∑ i, ν i = N) (hN : 0 < N) : offF ν 2 = offP ν 2 - 1 / N := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : offP ν 1 = 1 := offP_one hsum hN
  unfold offF offP at *
  have : ∀ i, ((ν i).descFactorial 2 : ℝ) / (N : ℝ) ^ 2 =
      ((ν i : ℝ) / N) ^ 2 - (ν i : ℝ) / N / N := by
    intro i
    rw [Nat.cast_descFactorial_two]
    field_simp
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [pow_one] at h1
  rw [← Finset.sum_div] at h1
  rw [h1]

theorem offP_two_ge (hsum : ∑ i, ν i = N) (hN : 0 < N) : 1 / (N : ℝ) ≤ offP ν 2 := by
  have h := inv_card_le_sum_sq (x := fun i : Fin N => (ν i : ℝ) / N) (by
    have := offP_one hsum hN
    simpa [offP] using this)
  rw [Fintype.card_fin] at h
  exact h

end Sums

section Products

variable {N : ℕ} {ν : Fin N → ℕ}

theorem sum_mul_le_sum_mul_sum {ι : Type*} [Fintype ι] (u w : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hw : ∀ i, 0 ≤ w i) : ∑ i, u i * w i ≤ (∑ i, u i) * ∑ i, w i := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := w) (fun j _ => hw j)
    (Finset.mem_univ i)) (hu i)

theorem offP_sub_offF_le (hsum : ∑ i, ν i = N) (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m) :
    offP ν (m + 1) - offF ν (m + 1) ≤ ((m : ℝ) * (m + 1) / 2) / N := by
  unfold offP offF
  rw [← Finset.sum_sub_distrib]
  calc ∑ i, (((ν i : ℝ) / N) ^ (m + 1) - ((ν i).descFactorial (m + 1) : ℝ) / (N : ℝ) ^ (m + 1))
      ≤ ∑ i, ((m : ℝ) * (m + 1) / 2) / N * ((ν i : ℝ) / N) ^ m :=
        Finset.sum_le_sum fun i _ => coord_sub_le (ν i) m hN
    _ = ((m : ℝ) * (m + 1) / 2) / N * offP ν m := by rw [← Finset.mul_sum]; rfl
    _ ≤ ((m : ℝ) * (m + 1) / 2) / N * 1 := by
        gcongr
        exact offP_le_one hsum hN hm
    _ = _ := mul_one _

theorem offDiag_nonneg (ν : Fin N → ℕ) (a b : ℕ) : 0 ≤ offDiag ν a b :=
  Finset.sum_nonneg fun i _ => by positivity

theorem offDiag_le (ν : Fin N → ℕ) (a b : ℕ) : offDiag ν a b ≤ offF ν a * offF ν b :=
  sum_mul_le_sum_mul_sum _ _ (fun i => by positivity) fun i => by positivity

theorem offP_add_le (ν : Fin N → ℕ) (a b : ℕ) : offP ν (a + b) ≤ offP ν a * offP ν b := by
  unfold offP
  simp only [pow_add]
  exact sum_mul_le_sum_mul_sum _ _ (fun i => pow_nonneg (y_nonneg ν i) _)
    fun i => pow_nonneg (y_nonneg ν i) _

theorem offDiag_le_offP (hN : 0 < N) (a b : ℕ) : offDiag ν a b ≤ offP ν (a + b) := by
  unfold offDiag offP
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_add]
  exact mul_le_mul (coord_f_le (ν i) a hN) (coord_f_le (ν i) b hN) (by positivity)
    (pow_nonneg (y_nonneg ν i) _)

theorem offP_mul_sub_offF_mul_le (hsum : ∑ i, ν i = N) (hN : 0 < N) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    offP ν (p + 1) * offP ν (q + 1) - offF ν (p + 1) * offF ν (q + 1) ≤
      ((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N := by
  have h1 := offP_sub_offF_le hsum hN hp
  have h2 := offP_sub_offF_le hsum hN hq
  have hPb := offP_le_one hsum hN (k := q + 1) (by omega)
  have hFa : offF ν (p + 1) ≤ 1 := (offF_le_offP hN _).trans (offP_le_one hsum hN (by omega))
  have hFa0 := offF_nonneg ν (p + 1)
  have hPb0 := offP_nonneg ν (q + 1)
  have hca : (0 : ℝ) ≤ ((p : ℝ) * (p + 1) / 2) / N := by positivity
  have hcb : (0 : ℝ) ≤ ((q : ℝ) * (q + 1) / 2) / N := by positivity
  have s1 := mul_le_mul_of_nonneg_right h1 hPb0
  have s2 := mul_le_mul_of_nonneg_left h2 hFa0
  have s3 := mul_le_mul_of_nonneg_left hPb hca
  have s4 := mul_le_mul_of_nonneg_right hFa hcb
  nlinarith [s1, s2, s3, s4]

theorem offP_sub_offDiag_le (hsum : ∑ i, ν i = N) (hN : 0 < N) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    offP ν (p + 1 + (q + 1)) - offDiag ν (p + 1) (q + 1) ≤
      ((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N := by
  have key : ∀ i : Fin N, ((ν i : ℝ) / N) ^ (p + 1 + (q + 1)) -
      ((ν i).descFactorial (p + 1) : ℝ) / (N : ℝ) ^ (p + 1) *
        (((ν i).descFactorial (q + 1) : ℝ) / (N : ℝ) ^ (q + 1)) ≤
      (((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N) *
        ((ν i : ℝ) / N) ^ (p + q + 1) := by
    intro i
    set y := (ν i : ℝ) / N with hy
    have hy0 : 0 ≤ y := y_nonneg ν i
    have ha := coord_sub_le (ν i) p hN
    have hb := coord_sub_le (ν i) q hN
    have hfa := coord_f_le (ν i) (p + 1) hN
    have hfb := coord_f_le (ν i) (q + 1) hN
    have hfa0 : 0 ≤ ((ν i).descFactorial (p + 1) : ℝ) / (N : ℝ) ^ (p + 1) := by positivity
    have hfb0 : 0 ≤ ((ν i).descFactorial (q + 1) : ℝ) / (N : ℝ) ^ (q + 1) := by positivity
    set fa := ((ν i).descFactorial (p + 1) : ℝ) / (N : ℝ) ^ (p + 1)
    set fb := ((ν i).descFactorial (q + 1) : ℝ) / (N : ℝ) ^ (q + 1)
    have e : y ^ (p + 1 + (q + 1)) - fa * fb = y ^ (p + 1) * (y ^ (q + 1) - fb) +
        fb * (y ^ (p + 1) - fa) := by ring
    rw [e]
    have t1 : y ^ (p + 1) * (y ^ (q + 1) - fb) ≤
        y ^ (p + 1) * (((q : ℝ) * (q + 1) / 2) / N * y ^ q) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hy0 _)
    have t2 : fb * (y ^ (p + 1) - fa) ≤ y ^ (q + 1) * (((p : ℝ) * (p + 1) / 2) / N * y ^ p) :=
      mul_le_mul hfb ha (by linarith) (pow_nonneg hy0 _)
    have e1 : y ^ (p + 1) * (((q : ℝ) * (q + 1) / 2) / N * y ^ q) =
        ((q : ℝ) * (q + 1) / 2) / N * y ^ (p + q + 1) := by ring
    have e2 : y ^ (q + 1) * (((p : ℝ) * (p + 1) / 2) / N * y ^ p) =
        ((p : ℝ) * (p + 1) / 2) / N * y ^ (p + q + 1) := by ring
    nlinarith [t1, t2, e1, e2]
  unfold offP offDiag
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin N, (((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N) *
        ((ν i : ℝ) / N) ^ (p + q + 1) := Finset.sum_le_sum fun i _ => key i
    _ = (((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N) * offP ν (p + q + 1) := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ (((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N) * 1 := by
        gcongr
        exact offP_le_one hsum hN (by omega)
    _ = _ := mul_one _

end Products

section Regimes

variable {N : ℕ} {ν : Fin N → ℕ} {τ : ℝ}

theorem offP_le_tau (hall : ∀ i, (ν i : ℝ) / N ≤ τ) {k : ℕ} (hk : 2 ≤ k) :
    offP ν k ≤ τ ^ (k - 2) * offP ν 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold offP
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := y_nonneg ν i
  calc ((ν i : ℝ) / N) ^ (m + 2) = ((ν i : ℝ) / N) ^ m * ((ν i : ℝ) / N) ^ 2 := by ring
    _ ≤ τ ^ m * ((ν i : ℝ) / N) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (hall i) m) (sq_nonneg _)

theorem offF_le_tau (hall : ∀ i, (ν i : ℝ) / N ≤ τ) (hN : 0 < N) {k : ℕ} (hk : 2 ≤ k) :
    offF ν k ≤ τ ^ (k - 2) * offF ν 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold offF
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := y_nonneg ν i
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := descFactorial_le_two_mul_pow (ν i) m
  have hpos : (0 : ℝ) < (N : ℝ) ^ (m + 2) := pow_pos hNr _
  calc ((ν i).descFactorial (m + 2) : ℝ) / (N : ℝ) ^ (m + 2)
      ≤ ((ν i).descFactorial 2 : ℝ) * (ν i : ℝ) ^ m / (N : ℝ) ^ (m + 2) :=
        div_le_div_of_nonneg_right h1 hpos.le
    _ = ((ν i).descFactorial 2 : ℝ) / (N : ℝ) ^ 2 * ((ν i : ℝ) / N) ^ m := by
        rw [div_pow, pow_add]
        field_simp
    _ ≤ ((ν i).descFactorial 2 : ℝ) / (N : ℝ) ^ 2 * τ ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hall i) m) (by positivity)
    _ = τ ^ m * (((ν i).descFactorial 2 : ℝ) / (N : ℝ) ^ 2) := mul_comm _ _

theorem offP_two_le_tau (hall : ∀ i, (ν i : ℝ) / N ≤ τ) (hsum : ∑ i, ν i = N) (hN : 0 < N) :
    offP ν 2 ≤ τ := by
  have h := offP_one hsum hN
  calc offP ν 2 ≤ ∑ i, τ * ((ν i : ℝ) / N) := Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hall i) (y_nonneg ν i)
    _ = τ * offP ν 1 := by rw [← Finset.mul_sum]; simp [offP]
    _ = τ := by rw [h, mul_one]

theorem big_const_le (N p q : ℝ) (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    3 / N + (p * (p + 1) / 2 / N + q * (q + 1) / 2 / N) ≤
      ((p + 1) ^ 2 + (q + 1) ^ 2 + 6) / (2 * N) := by
  have e : 3 / N + (p * (p + 1) / 2 / N + q * (q + 1) / 2 / N) =
      (6 + p * (p + 1) + q * (q + 1)) / (2 * N) := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

theorem v_lower (hN0 : 0 < N) {τ : ℝ} (hτ0 : 0 < τ)
    (hτN : 2 ≤ τ * N) (i0 : Fin N) (hi0 : τ < (ν i0 : ℝ) / N) : τ ^ 2 / 2 ≤ offF ν 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hν0 : (2 : ℝ) ≤ ν i0 := by
    have : τ * N < ν i0 := by
      rw [lt_div_iff₀ hNpos] at hi0
      exact hi0
    linarith
  have h1 : ((ν i0).descFactorial 2 : ℝ) / (N : ℝ) ^ 2 ≤ offF ν 2 :=
    Finset.single_le_sum (f := fun i => ((ν i).descFactorial 2 : ℝ) / (N : ℝ) ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i0)
  rw [Nat.cast_descFactorial_two] at h1
  have h2 : ((ν i0 : ℝ) / N) ^ 2 / 2 ≤ (ν i0 : ℝ) * ((ν i0 : ℝ) - 1) / (N : ℝ) ^ 2 := by
    have e : (ν i0 : ℝ) * ((ν i0 : ℝ) - 1) / (N : ℝ) ^ 2 - ((ν i0 : ℝ) / N) ^ 2 / 2 =
        (ν i0 : ℝ) * ((ν i0 : ℝ) - 2) / (2 * (N : ℝ) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (ν i0 : ℝ) * ((ν i0 : ℝ) - 2) / (2 * (N : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have h3 : τ ^ 2 ≤ ((ν i0 : ℝ) / N) ^ 2 := pow_le_pow_left₀ hτ0.le hi0.le 2
  linarith

theorem distinct_error_small (hsum : ∑ i, ν i = N) (hN : 2 ≤ N) {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (_hτN : 2 ≤ τ * N)
    (hbig : ∀ i, (ν i : ℝ) / N ≤ τ) :
    |(1 - 1 / ((N : ℝ) * offP ν 2)) * (offP ν a * offP ν b - offP ν (a + b)) -
        ((N : ℝ) / ((N : ℝ) - 1)) * (offF ν a * offF ν b - offDiag ν a b)| ≤
      2 * τ * offF ν 2 := by
  have hN0 : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hv : offF ν 2 = offP ν 2 - 1 / N := offF_two hsum hN0
  have hs1 := offP_two_ge hsum hN0
  have hspos : 0 < offP ν 2 := lt_of_lt_of_le (by positivity) hs1
  have hv0 : 0 ≤ offF ν 2 := offF_nonneg ν 2
  have hNs : 1 ≤ (N : ℝ) * offP ν 2 := by
    have := mul_le_mul_of_nonneg_left hs1 hNpos.le
    rwa [mul_one_div_cancel hNpos.ne'] at this
  set s := offP ν 2 with hsdef
  set v := offF ν 2 with hvdef
  set ρ : ℝ := 1 - 1 / ((N : ℝ) * s) with hρ
  set κ : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hκ
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by positivity)]
    exact hNs
  have hρv : ρ = v / s := by
    rw [hρ, hv]
    field_simp
  have hκ1 : 1 ≤ κ := by
    rw [hκ, le_div_iff₀ hNm1]; linarith
  have hκ2 : κ ≤ 2 := by
    rw [hκ, div_le_iff₀ hNm1]; linarith
  have hH : 0 ≤ offP ν a * offP ν b - offP ν (a + b) := sub_nonneg.mpr (offP_add_le ν a b)
  have hHt : 0 ≤ offF ν a * offF ν b - offDiag ν a b := sub_nonneg.mpr (offDiag_le ν a b)
  have hHle : offP ν a * offP ν b - offP ν (a + b) ≤ offP ν a * offP ν b := by
    linarith [offP_nonneg ν (a + b)]
  have hHtle : offF ν a * offF ν b - offDiag ν a b ≤ offF ν a * offF ν b := by
    linarith [offDiag_nonneg ν a b]
  set H := offP ν a * offP ν b - offP ν (a + b) with hHdef
  set Ht := offF ν a * offF ν b - offDiag ν a b with hHtdef
  have hextra : 0 ≤ ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) := by positivity
  have hsτ : s ≤ τ := offP_two_le_tau hbig hsum hN0
  have hvs : v ≤ s := by rw [hv]; linarith [one_div_pos.mpr hNpos]
  have hg : τ ^ (a - 2) * τ ^ (b - 2) ≤ 1 := by
    rw [← pow_add]; exact pow_le_one₀ hτ0.le hτ1
  have hg0 : 0 ≤ τ ^ (a - 2) * τ ^ (b - 2) := by positivity
  have hPa := offP_le_tau hbig ha
  have hPb := offP_le_tau hbig hb
  have hFa := offF_le_tau hbig hN0 ha
  have hFb := offF_le_tau hbig hN0 hb
  have hPab : offP ν a * offP ν b ≤ (τ ^ (a - 2) * τ ^ (b - 2)) * (s * s) := by
    calc offP ν a * offP ν b ≤ (τ ^ (a - 2) * s) * (τ ^ (b - 2) * s) :=
          mul_le_mul hPa hPb (offP_nonneg ν b) (by positivity)
      _ = _ := by ring
  have hFab : offF ν a * offF ν b ≤ (τ ^ (a - 2) * τ ^ (b - 2)) * (v * v) := by
    calc offF ν a * offF ν b ≤ (τ ^ (a - 2) * v) * (τ ^ (b - 2) * v) :=
          mul_le_mul hFa hFb (offF_nonneg ν b) (by positivity)
      _ = _ := by ring
  have h1 : ρ * H ≤ τ * v := by
    calc ρ * H ≤ ρ * ((τ ^ (a - 2) * τ ^ (b - 2)) * (s * s)) :=
          mul_le_mul_of_nonneg_left (hHle.trans hPab) hρ0
      _ = v * ((τ ^ (a - 2) * τ ^ (b - 2)) * s) := by
          rw [hρv]; field_simp
      _ ≤ v * (1 * τ) := by
          apply mul_le_mul_of_nonneg_left _ hv0
          exact mul_le_mul hg hsτ hspos.le zero_le_one
      _ = τ * v := by ring
  have h2 : κ * Ht ≤ 2 * (τ * v) := by
    calc κ * Ht ≤ 2 * ((τ ^ (a - 2) * τ ^ (b - 2)) * (v * v)) :=
          mul_le_mul hκ2 (hHtle.trans hFab) hHt (by norm_num)
      _ ≤ 2 * (1 * (v * τ)) := by
          have := mul_le_mul hg (mul_le_mul_of_nonneg_left (hvs.trans hsτ) hv0)
            (mul_nonneg hv0 hv0) zero_le_one
          linarith
      _ = 2 * (τ * v) := by ring
  have hk0 : 0 ≤ κ * Ht := mul_nonneg (by linarith) hHt
  have hr0 : 0 ≤ ρ * H := mul_nonneg hρ0 hH
  have hrhs : 2 * (τ * v) ≤ (2 * τ + ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2)) * v := by
    nlinarith [mul_nonneg hextra hv0]
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

theorem distinct_error_big (hsum : ∑ i, ν i = N) (hN : 2 ≤ N) {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {τ : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) (hτN : 2 ≤ τ * N)
    (hbig : ∃ i, τ < (ν i : ℝ) / N) :
    |(1 - 1 / ((N : ℝ) * offP ν 2)) * (offP ν a * offP ν b - offP ν (a + b)) -
        ((N : ℝ) / ((N : ℝ) - 1)) * (offF ν a * offF ν b - offDiag ν a b)| ≤
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) * offF ν 2 := by
  have hN0 : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hv : offF ν 2 = offP ν 2 - 1 / N := offF_two hsum hN0
  have hs1 := offP_two_ge hsum hN0
  have hspos : 0 < offP ν 2 := lt_of_lt_of_le (by positivity) hs1
  have hv0 : 0 ≤ offF ν 2 := offF_nonneg ν 2
  have hNs : 1 ≤ (N : ℝ) * offP ν 2 := by
    have := mul_le_mul_of_nonneg_left hs1 hNpos.le
    rwa [mul_one_div_cancel hNpos.ne'] at this
  set s := offP ν 2 with hsdef
  set v := offF ν 2 with hvdef
  set ρ : ℝ := 1 - 1 / ((N : ℝ) * s) with hρ
  set κ : ℝ := (N : ℝ) / ((N : ℝ) - 1) with hκ
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by positivity)]
    exact hNs
  have hρv : ρ = v / s := by
    rw [hρ, hv]
    field_simp
  have hκ1 : 1 ≤ κ := by
    rw [hκ, le_div_iff₀ hNm1]; linarith
  have hκ2 : κ ≤ 2 := by
    rw [hκ, div_le_iff₀ hNm1]; linarith
  have hH : 0 ≤ offP ν a * offP ν b - offP ν (a + b) := sub_nonneg.mpr (offP_add_le ν a b)
  have hHt : 0 ≤ offF ν a * offF ν b - offDiag ν a b := sub_nonneg.mpr (offDiag_le ν a b)
  have hHle : offP ν a * offP ν b - offP ν (a + b) ≤ offP ν a * offP ν b := by
    linarith [offP_nonneg ν (a + b)]
  have hHtle : offF ν a * offF ν b - offDiag ν a b ≤ offF ν a * offF ν b := by
    linarith [offDiag_nonneg ν a b]
  set H := offP ν a * offP ν b - offP ν (a + b) with hHdef
  set Ht := offF ν a * offF ν b - offDiag ν a b with hHtdef
  have hextra : 0 ≤ ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) := by positivity
  obtain ⟨i0, hi0⟩ := hbig
  have hvlow : τ ^ 2 / 2 ≤ v := v_lower hN0 hτ0 hτN i0 hi0
  obtain ⟨p, hp⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hX := offP_mul_sub_offF_mul_le hsum hN0 hp1 hq1
  have hY := offP_sub_offDiag_le hsum hN0 hp1 hq1
  rw [← hp, ← hq] at hX hY
  set cc : ℝ := ((p : ℝ) * (p + 1) / 2) / N + ((q : ℝ) * (q + 1) / 2) / N with hcc
  have hX0 : 0 ≤ offP ν a * offP ν b - offF ν a * offF ν b :=
    sub_nonneg.mpr (mul_le_mul (offF_le_offP hN0 a) (offF_le_offP hN0 b) (offF_nonneg ν b)
      (offP_nonneg ν a))
  have hY0 : 0 ≤ offP ν (a + b) - offDiag ν a b := sub_nonneg.mpr (offDiag_le_offP hN0 a b)
  have hPa1 : offP ν a ≤ s := offP_le_two hsum hN0 ha
  have hPb1 : offP ν b ≤ 1 := offP_le_one hsum hN0 (by omega)
  have hFa1 : offF ν a ≤ 1 := (offF_le_offP hN0 a).trans (offP_le_one hsum hN0 (by omega))
  have hFb1 : offF ν b ≤ 1 := (offF_le_offP hN0 b).trans hPb1
  have e1 : (1 - ρ) * H ≤ 1 / N := by
    have h1ρ : 1 - ρ = 1 / ((N : ℝ) * s) := by rw [hρ]; ring
    have hHs : H ≤ s := by
      calc H ≤ offP ν a * offP ν b := hHle
        _ ≤ s * 1 := mul_le_mul hPa1 hPb1 (offP_nonneg ν b) hspos.le
        _ = s := mul_one s
    calc (1 - ρ) * H ≤ (1 / ((N : ℝ) * s)) * s := by
          rw [h1ρ]; exact mul_le_mul_of_nonneg_left hHs (by positivity)
      _ = 1 / N := by field_simp
  have e3 : (κ - 1) * Ht ≤ 2 / N := by
    have hk1 : κ - 1 = 1 / ((N : ℝ) - 1) := by
      rw [hκ]; field_simp; ring
    have hHt1 : Ht ≤ 1 := by
      calc Ht ≤ offF ν a * offF ν b := hHtle
        _ ≤ 1 * 1 := mul_le_mul hFa1 hFb1 (offF_nonneg ν b) zero_le_one
        _ = 1 := one_mul 1
    calc (κ - 1) * Ht ≤ (1 / ((N : ℝ) - 1)) * 1 := by
          rw [hk1]; exact mul_le_mul_of_nonneg_left hHt1 (by positivity)
      _ ≤ 2 / N := by
          rw [mul_one, div_le_div_iff₀ hNm1 hNpos]; linarith
  have hcc0 : 0 ≤ cc := by positivity
  have e0 : 0 ≤ (1 - ρ) * H := mul_nonneg (by
    rw [hρ]; have : 1 / ((N : ℝ) * s) ≥ 0 := by positivity
    linarith) hH
  have e30 : 0 ≤ (κ - 1) * Ht := mul_nonneg (by linarith) hHt
  have hHHt : H - Ht = (offP ν a * offP ν b - offF ν a * offF ν b) -
      (offP ν (a + b) - offDiag ν a b) := by rw [hHdef, hHtdef]; ring
  have key : 3 / (N : ℝ) + cc ≤ ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) * v := by
    have hr : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / (2 * N) ≤
        ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) * v := by
      calc ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / (2 * N)
          = ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) * (τ ^ 2 / 2) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hvlow hextra
    refine le_trans ?_ hr
    rw [hcc]
    have hap : (a : ℝ) = p + 1 := by rw [hp]; push_cast; ring
    have hbq : (b : ℝ) = q + 1 := by rw [hq]; push_cast; ring
    rw [hap, hbq]
    exact big_const_le (N : ℝ) p q hNpos (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  rw [abs_sub_le_iff]
  have e2a : H - Ht ≤ cc := by linarith
  have e2b : Ht - H ≤ cc := by linarith
  have hid1 : ρ * H - κ * Ht = -((1 - ρ) * H) + (H - Ht) - (κ - 1) * Ht := by ring
  have hid2 : κ * Ht - ρ * H = (1 - ρ) * H - (H - Ht) + (κ - 1) * Ht := by ring
  have : 1 / (N : ℝ) + 2 / N = 3 / N := by ring
  constructor
  · linarith
  · linarith

theorem distinct_error_le (hsum : ∑ i, ν i = N) (hN : 2 ≤ N) {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτN : 2 ≤ τ * N) :
    |(1 - 1 / ((N : ℝ) * offP ν 2)) * (offP ν a * offP ν b - offP ν (a + b)) -
        ((N : ℝ) / ((N : ℝ) - 1)) * (offF ν a * offF ν b - offDiag ν a b)| ≤
      (2 * τ + ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2)) * offF ν 2 := by
  have hv0 : 0 ≤ offF ν 2 := offF_nonneg ν 2
  have hextra : 0 ≤ ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + 6) / ((N : ℝ) * τ ^ 2) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    positivity
  by_cases hbig : ∃ i, τ < (ν i : ℝ) / N
  · refine (distinct_error_big hsum hN ha hb hτ0 hτ1 hτN hbig).trans ?_
    nlinarith [mul_nonneg hτ0.le hv0]
  · push Not at hbig
    refine (distinct_error_small hsum hN ha hb hτ0 hτ1 hτN hbig).trans ?_
    nlinarith [mul_nonneg hextra hv0]

end Regimes

end Rhone.Coalescent.MohleSagitov.XiExpansion
