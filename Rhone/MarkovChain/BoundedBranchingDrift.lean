/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-! # Bounded drift potential for linear births and quadratic deaths -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset

noncomputable def branchingPotentialIncrement (A B : ℝ) (K k : ℕ) : ℝ :=
  A * B ^ (K - k) / ((k : ℝ) * ((k : ℝ) + 1))

noncomputable def branchingPotential (A B : ℝ) (K k : ℕ) : ℝ :=
  ∑ j ∈ range k, branchingPotentialIncrement A B K (j + 1)

theorem branchingPotential_zero (A B : ℝ) (K : ℕ) : branchingPotential A B K 0 = 0 := by
  simp [branchingPotential]

theorem branchingPotential_succ (A B : ℝ) (K k : ℕ) :
    branchingPotential A B K (k + 1) =
      branchingPotential A B K k + branchingPotentialIncrement A B K (k + 1) := by
  rw [branchingPotential, sum_range_succ]
  rfl

theorem branchingPotentialIncrement_nonneg {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (K k : ℕ) : 0 ≤ branchingPotentialIncrement A B K k := by
  unfold branchingPotentialIncrement
  positivity

theorem monotone_branchingPotential {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (K : ℕ) :
    Monotone (branchingPotential A B K) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [branchingPotential_succ]
  exact le_add_of_nonneg_right (branchingPotentialIncrement_nonneg hA hB K _)

theorem branchingPotential_bounded {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (K k : ℕ) :
    branchingPotential A B K k ≤ A * B ^ K * (1 - 1 / ((k : ℝ) + 1)) := by
  induction k with
  | zero => simp [branchingPotential_zero]
  | succ k ih =>
    rw [branchingPotential_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    have hp : B ^ (K - (k + 1)) ≤ B ^ K := pow_le_pow_right₀ hB (Nat.sub_le _ _)
    have hi : branchingPotentialIncrement A B K (k + 1) ≤
        (A * B ^ K) / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) := by
      unfold branchingPotentialIncrement
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA) (by positivity)
    refine (add_le_add ih hi).trans_eq ?_
    push_cast
    field_simp [hk1.ne', hk2.ne']
    ring

theorem branchingPotential_le {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (K k : ℕ) :
    branchingPotential A B K k ≤ A * B ^ K := by
  apply (branchingPotential_bounded hA hB K k).trans
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem branchingPotentialIncrement_next_le_div {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) {K k j : ℕ} (hk : 0 < k) (hkK : k < K) (hj : 0 < j) :
    branchingPotentialIncrement A B K (k + j) ≤ branchingPotentialIncrement A B K k / B := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hp : B ^ (K - (k + j) + 1) ≤ B ^ (K - k) :=
    pow_le_pow_right₀ hB (by omega)
  apply (le_div_iff₀ hB').2
  unfold branchingPotentialIncrement
  rw [div_mul_eq_mul_div]
  rw [mul_assoc, ← pow_succ]
  push_cast
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp hA) (by positivity)
  nlinarith

theorem branchingPotentialIncrement_le_of_large {A B : ℝ} (hA : 0 ≤ A)
    {K k j : ℕ} (hk : 0 < k) (hkK : K ≤ k) :
    branchingPotentialIncrement A B K (k + j) ≤ A / (k : ℝ)^2 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold branchingPotentialIncrement
  rw [Nat.sub_eq_zero_of_le (show K ≤ k + j by omega), pow_zero, mul_one]
  push_cast
  apply div_le_div₀ hA le_rfl (by positivity)
  nlinarith

theorem branchingPotentialIncrement_ge_of_large {A B : ℝ} (hA : 0 ≤ A)
    {K k : ℕ} (hk : 0 < k) (hkK : K ≤ k) :
    A / (2 * (k : ℝ)^2) ≤ branchingPotentialIncrement A B K k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold branchingPotentialIncrement
  rw [Nat.sub_eq_zero_of_le hkK, pow_zero, mul_one]
  apply div_le_div₀ hA le_rfl (by positivity)
  nlinarith

theorem branchingPotentialIncrement_ge_of_small {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) {K k : ℕ} (hk : 0 < k) (hkK : k < K) :
    A / (K : ℝ) ≤ (k : ℝ) * branchingPotentialIncrement A B K k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkk : (k : ℝ) + 1 ≤ K := by
    exact_mod_cast Nat.succ_le_of_lt hkK
  have hp : 1 ≤ B ^ (K - k) := one_le_pow₀ hB
  unfold branchingPotentialIncrement
  calc
    _ ≤ (A * B ^ (K - k)) / ((k : ℝ) + 1) :=
      div_le_div₀ (by positivity)
        (by simpa using (mul_le_mul_of_nonneg_left hp hA)) (by positivity) hkk
    _ = _ := by
      field_simp [hk'.ne']

noncomputable def ancestryDeathBound (θ : ℝ) (k : ℕ) : ℝ :=
  θ * (k : ℝ) + max 0 ((k : ℝ)^2 / 2 - (k : ℝ)) / 4

theorem branchingPotential_drift {θ s A B : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hs : 0 ≤ s) (hK : 4 ≤ K) (hKs : 192 * s ≤ (K : ℝ))
    (hA : 64 ≤ A) (hAθ : 2 * (K : ℝ) ≤ θ * A) (hB : 1 ≤ B) (hBs : 6 * s ≤ θ * B)
    {k : ℕ} (hk : 0 < k) :
    1 ≤ ancestryDeathBound θ k * branchingPotentialIncrement A B K k -
      s * (k : ℝ) * (branchingPotential A B K (k + 3) - branchingPotential A B K k) := by
  let d := branchingPotentialIncrement A B K
  let D := ancestryDeathBound θ k
  let U := d (k + 1) + d (k + 2) + d (k + 3)
  have hU : branchingPotential A B K (k + 3) - branchingPotential A B K k = U := by
    rw [branchingPotential_succ A B K (k + 2), branchingPotential_succ A B K (k + 1),
      branchingPotential_succ A B K k]
    dsimp only [U, d]
    ring
  rw [hU]
  change 1 ≤ D * d k - s * (k : ℝ) * U
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 < B := by linarith
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdk : 0 ≤ d k := branchingPotentialIncrement_nonneg hA0 hB0.le _ _
  have hU0 : 0 ≤ U := by
    exact add_nonneg
      (add_nonneg (branchingPotentialIncrement_nonneg hA0 hB0.le _ _)
        (branchingPotentialIncrement_nonneg hA0 hB0.le _ _))
      (branchingPotentialIncrement_nonneg hA0 hB0.le _ _)
  by_cases hlarge : K ≤ k
  · have hKk : (K : ℝ) ≤ k := by exact_mod_cast hlarge
    have hk4 : 4 ≤ (k : ℝ) := (show (4 : ℝ) ≤ K by exact_mod_cast hK).trans hKk
    have hD : (k : ℝ)^2 / 16 ≤ D := by
      unfold D ancestryDeathBound
      nlinarith [le_max_right 0 ((k : ℝ)^2 / 2 - (k : ℝ)),
        mul_nonneg hk0.le (sub_nonneg.mpr hk4), mul_nonneg hθ.le hk0.le]
    have hD0 : 0 ≤ D := (by positivity : 0 ≤ (k : ℝ)^2 / 16).trans hD
    have hdown : A / 32 ≤ D * d k := by
      have hd := branchingPotentialIncrement_ge_of_large (B := B) hA0 hk hlarge
      calc
        _ = ((k : ℝ)^2 / 16) * (A / (2 * (k : ℝ)^2)) := by
          field_simp [hk0.ne']
          ring
        _ ≤ _ := mul_le_mul hD hd (by positivity) hD0
    have hnext (j : ℕ) : d (k + j) ≤ A / (k : ℝ)^2 :=
      branchingPotentialIncrement_le_of_large hA0 hk hlarge
    have hu : U ≤ 3 * (A / (k : ℝ)^2) := by dsimp only [U]; linarith [hnext 1, hnext 2, hnext 3]
    have hsk : 3 * s / (k : ℝ) ≤ 1 / 64 := by
      apply (div_le_iff₀ hk0).2
      linarith [hKs.trans hKk]
    have hup : s * (k : ℝ) * U ≤ A / 64 := by
      calc
        _ ≤ s * (k : ℝ) * (3 * (A / (k : ℝ)^2)) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = A * (3 * s / (k : ℝ)) := by
          field_simp [hk0.ne']
        _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hsk hA0
    linarith
  · have hsmall : k < K := Nat.lt_of_not_ge hlarge
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (hk.trans hsmall)
    have hD : θ * (k : ℝ) ≤ D := by
      unfold D ancestryDeathBound
      exact le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (by norm_num))
    have hdown := mul_le_mul_of_nonneg_right hD hdk
    have hnext (j : ℕ) (hj : 0 < j) : d (k + j) ≤ d k / B :=
      branchingPotentialIncrement_next_le_div hA0 hB hk hsmall hj
    have hu : U ≤ 3 * (d k / B) := by
      dsimp only [U]
      linarith [hnext 1 (by omega), hnext 2 (by omega), hnext 3 (by omega)]
    have hsB : 3 * s / B ≤ θ / 2 := by
      apply (div_le_iff₀ hB0).2
      linarith
    have hup : s * (k : ℝ) * U ≤ (θ / 2) * ((k : ℝ) * d k) := by
      calc
        _ ≤ s * (k : ℝ) * (3 * (d k / B)) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (3 * s / B) * ((k : ℝ) * d k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsB (by positivity)
    have hv := branchingPotentialIncrement_ge_of_small (A := A) hA0 hB hk hsmall
    have hlower : 1 ≤ (θ / 2) * ((k : ℝ) * d k) := by
      have hnum : 1 ≤ (θ * A) / (2 * (K : ℝ)) := by
        exact (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using hAθ)
      calc
        _ ≤ (θ / 2) * (A / (K : ℝ)) := by
          convert hnum using 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
    linarith

theorem FinChain.mul_expectN_le_of_ancestry_transitions
    {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S) (size : S → ℕ)
    {θ s A B scale : ℝ} {K : ℕ} (hθ : 0 < θ) (hs : 0 ≤ s) (hscale : 0 < scale)
    (hK : 4 ≤ K) (hKs : 192 * s ≤ (K : ℝ)) (hA : 64 ≤ A)
    (hAθ : 2 * (K : ℝ) ≤ θ * A) (hB : 1 ≤ B) (hBs : 6 * s ≤ θ * B)
    (hzero : ∀ x y, 0 < C.P x y → size x = 0 → size y = 0)
    (hjump : ∀ x y, 0 < C.P x y → size y ≤ size x + 3)
    (hdown : ∀ x, 0 < size x → scale⁻¹ * ancestryDeathBound θ (size x) ≤
      C.expect (fun y => if size y < size x then 1 else 0) x)
    (hup : ∀ x, 0 < size x → C.expect (fun y => if size x < size y then 1 else 0) x ≤
      scale⁻¹ * (s * (size x : ℝ)))
    (m : ℕ) (x : S) :
    (m : ℝ) * scale⁻¹ * C.expectN m (fun y => if 0 < size y then 1 else 0) x ≤ A * B ^ K := by
  let W := branchingPotential A B K
  let V : S → ℝ := W ∘ size
  let I (y : S) : ℝ := if 0 < size y then 1 else 0
  have ha0 : 0 ≤ A := by linarith
  have hb0 : 0 ≤ B := by linarith
  have hmono : Monotone W := monotone_branchingPotential ha0 hb0 K
  have hV0 (y : S) : 0 ≤ V y := (branchingPotential_zero A B K).ge.trans (hmono zero_le)
  have hexpect_zero (x : S) (hx : size x = 0) (f : ℕ → ℝ) :
      C.expect (f ∘ size) x = f 0 := by
    rw [C.expect_apply]
    calc
      _ = ∑ y, C.P x y * f 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hxy : 0 < C.P x y
        · simp only [Function.comp_apply, hzero x y hxy hx]
        · rw [le_antisymm (le_of_not_gt hxy) (C.nonneg x y)]
          simp only [zero_mul]
      _ = f 0 := by rw [← sum_mul, C.row_sum, one_mul]
  have hI (x : S) : C.expect I x ≤ I x := by
    by_cases hx : 0 < size x
    · have hI1 : ∀ y, I y ≤ (fun _ : S => (1 : ℝ)) y := by
        intro y
        dsimp only [I]
        split_ifs <;> norm_num
      have hb := C.expectN_mono 1 hI1 x
      rw [C.expectN_one, C.expectN_one, C.expect_const] at hb
      simpa only [I, ite_eq_left hx] using hb
    · have hx0 : size x = 0 := Nat.eq_zero_of_not_pos hx
      exact (hexpect_zero x hx0 (fun k => if 0 < k then 1 else 0)).trans_le
        (by simp [I, hx0])
  have hV (x : S) : C.expect V x + scale⁻¹ * I x ≤ V x := by
    by_cases hx : 0 < size x
    · let k := size x
      let D := branchingPotentialIncrement A B K k
      let U := W (k + 3) - W k
      let up (y : S) : ℝ := if k < size y then 1 else 0
      let down (y : S) : ℝ := if size y < k then 1 else 0
      have hD0 : 0 ≤ D := branchingPotentialIncrement_nonneg ha0 hb0 K k
      have hU0 : 0 ≤ U := sub_nonneg.mpr (hmono (by omega))
      have hstep : C.expect V x - V x ≤ U * C.expect up x - D * C.expect down x := by
        have hh : C.expect (V - fun _ => V x) x = C.expect V x - V x := by
          rw [C.expect_sub_fun]
          simp only [Pi.sub_apply, C.expect_const]
        rw [← hh]
        simp only [C.expect_apply, mul_sum, ← sum_sub_distrib, Pi.sub_apply]
        apply sum_le_sum
        intro y _
        rw [← mul_left_comm (C.P x y) U, ← mul_left_comm (C.P x y) D, ← mul_sub]
        by_cases hxy : 0 < C.P x y
        · apply mul_le_mul_of_nonneg_left _ hxy.le
          change W (size y) - W k ≤ U * up y - D * down y
          rcases lt_trichotomy (size y) k with hy | hy | hy
          · have hpred : size y ≤ k - 1 := by omega
            have hks : k - 1 + 1 = k := by omega
            have hd : W k = W (k - 1) + D := by
              simpa only [hks] using branchingPotential_succ A B K (k - 1)
            have hwy := hmono hpred
            simp only [up, down, ite_eq_left hy, ite_eq_right (not_lt_of_ge hy.le),
              mul_zero, mul_one]
            linarith
          · simp [hy, up, down]
          · have hwy := hmono (hjump x y hxy)
            simp only [up, down, ite_eq_left hy, ite_eq_right (not_lt_of_ge hy.le),
              mul_zero, mul_one]
            linarith
        · rw [le_antisymm (le_of_not_gt hxy) (C.nonneg x y)]
          simp only [zero_mul, le_refl]
      have hd : scale⁻¹ * ancestryDeathBound θ k * D ≤ C.expect down x * D :=
        mul_le_mul_of_nonneg_right (hdown x hx) hD0
      have hu : U * C.expect up x ≤ U * (scale⁻¹ * (s * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (hup x hx) hU0
      have hw := mul_le_mul_of_nonneg_left
        (branchingPotential_drift hθ hs hK hKs hA hAθ hB hBs hx) (inv_nonneg.mpr hscale.le)
      change scale⁻¹ * 1 ≤ scale⁻¹ * (ancestryDeathBound θ k * D - s * (k : ℝ) * U) at hw
      simp only [I, ite_eq_left hx, mul_one]
      linarith only [hstep, hd, hu, hw]
    · have hx0 : size x = 0 := Nat.eq_zero_of_not_pos hx
      rw [hexpect_zero x hx0, show V x = W 0 from congrArg W hx0]
      simp [I, hx]
  exact (C.mul_expectN_le_of_subinvariant_potential V I (inv_nonneg.mpr hscale.le)
    hV0 hI hV x m).trans (branchingPotential_le ha0 hB K (size x))

end Rhone.MarkovChain
