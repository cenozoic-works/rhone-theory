/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.WrightFisherWeylDual

/-! # Conservativity criteria for the raw monomial Wright–Fisher dual -/

@[expose] public section

namespace Rhone.Diffusion

open Rhone.MarkovChain

def HasConservativeMonomialBirthDeathDual (L : PolynomialOperator) : Prop :=
  ∃ d u : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ (∀ n, 0 ≤ u n) ∧ d 0 = 0 ∧
    ∀ v n, monomialTranspose L v n = d n * (v (n - 1) - v n) + u n * (v (n + 1) - v n)

theorem hasConservativeMonomialBirthDeathDual_wfWeylOperator_iff (s a b : ℝ) :
    HasConservativeMonomialBirthDeathDual (wfWeylOperator s a b) ↔
      s ≤ 0 ∧ 0 ≤ a ∧ b = 0 := by
  constructor
  · rintro ⟨d, u, hd, hu, _, h⟩
    have hb := h (fun _ => 1) 1
    rw [monomialTranspose_wfWeylOperator] at hb
    norm_num at hb
    have ha := h (fun n => if n = 0 then 1 else 0) 1
    rw [monomialTranspose_wfWeylOperator] at ha
    norm_num [wfMomentRate] at ha
    have hs := h (fun n => if n = 2 then 1 else 0) 1
    rw [monomialTranspose_wfWeylOperator] at hs
    norm_num at hs
    exact ⟨by linarith [hu 1], by linarith [hd 1], by linarith⟩
  · rintro ⟨hs, ha, rfl⟩
    refine ⟨fun n => wfMomentRate n + (n : ℝ) * a / 2, fun n => (-s) * n, ?_, ?_, ?_, ?_⟩
    · intro n
      cases n with
      | zero => simp [wfMomentRate]
      | succ n =>
        simp only [wfMomentRate, Nat.cast_succ, add_sub_cancel_right]
        positivity
    · intro n
      exact mul_nonneg (neg_nonneg.mpr hs) (Nat.cast_nonneg _)
    · simp [wfMomentRate]
    · intro v n
      simp [monomialTranspose_wfWeylOperator]

def HasConservativeMonomialCapDual (N : ℕ) (L : PolynomialOperator) : Prop :=
  ∃ R : RateChain (Fin (N + 1)),
    ∀ (v : ℕ → ℝ) (n : Fin (N + 1)),
      monomialTranspose L v n.val = ∑ j, R.Q n j * v j.val

private def monomialCapPredecessor {N : ℕ} (n : Fin (N + 1)) : Fin (N + 1) :=
  ⟨n.val - 1, (Nat.sub_le _ _).trans_lt n.isLt⟩

private noncomputable def monomialCapDeathChain (N : ℕ) (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) :
    RateChain (Fin (N + 1)) where
  Q n j := d n.val * ((if j = monomialCapPredecessor n then 1 else 0) -
    (if j = n then 1 else 0))
  off_diag_nonneg n j h :=
    mul_nonneg (hd n.val) (by rw [ite_eq_right (Ne.symm h), sub_zero]; split <;> norm_num)
  row_sum n := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self, mul_zero]

private theorem monomialCapDeathChain_apply (N : ℕ) (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (v : ℕ → ℝ) (n : Fin (N + 1)) :
    ∑ j, (monomialCapDeathChain N d hd).Q n j * v j.val =
      d n.val * (v (n.val - 1) - v n.val) := by
  have hSingle (i : Fin (N + 1)) :
      (∑ j : Fin (N + 1), ((if j = i then 1 else 0) : ℝ) * v j.val) = v i.val := by
    calc
      _ = ∑ j : Fin (N + 1), if j = i then v j.val else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i <;> simp [h]
      _ = _ := by simp
  change (∑ j, d n.val * ((if j = monomialCapPredecessor n then 1 else 0) -
    (if j = n then 1 else 0)) * v (j : ℕ)) = _
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hSingle]
  rfl

theorem hasConservativeMonomialCapDual_wfWeylOperator_iff
    (N : ℕ) (hN : 0 < N) (s a b : ℝ) :
    HasConservativeMonomialCapDual N (wfWeylOperator s a b) ↔
      s = 0 ∧ 0 ≤ a ∧ b = 0 := by
  constructor
  · rintro ⟨R, hR⟩
    let first : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    have hb := hR (fun _ => 1) first
    rw [monomialTranspose_wfWeylOperator] at hb
    simp only [mul_one, R.row_sum, sub_self, mul_zero, zero_add, zero_sub, first] at hb
    norm_num at hb
    have ha := hR (fun n => if n = 0 then 1 else 0) first
    rw [monomialTranspose_wfWeylOperator] at ha
    have hzero : ∑ j : Fin (N + 1), R.Q first j * (if j.val = 0 then 1 else 0) =
        R.Q first 0 := by
      have htest (j : Fin (N + 1)) : (if j.val = 0 then (1 : ℝ) else 0) =
          if j = 0 then 1 else 0 := by
        simp only [show j.val = 0 ↔ j = 0 from ⟨fun h => Fin.ext h, fun h => by simp [h]⟩]
      simp only [htest, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hzero] at ha
    norm_num [first, wfMomentRate] at ha
    have hfirst : first ≠ (0 : Fin (N + 1)) := by
      intro he
      have h := congrArg Fin.val he
      simp [first] at h
    have hs := hR (fun n => if n = N + 1 then 1 else 0) (Fin.last N)
    rw [monomialTranspose_wfWeylOperator] at hs
    have hz : ∑ j : Fin (N + 1), R.Q (Fin.last N) j * (if j.val = N + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (ne_of_lt j.isLt), mul_zero]
    rw [hz] at hs
    have hn : (N : ℝ) ≠ 0 := by positivity
    have he : N - 1 ≠ N + 1 := by omega
    simp only [Fin.val_last, ite_eq_right he, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self N)),
      sub_self, mul_zero, zero_add, ↓reduceIte, sub_zero] at hs
    exact ⟨by simpa [hn] using hs, by linarith [R.off_diag_nonneg first 0 hfirst], by linarith⟩
  · rintro ⟨rfl, ha, rfl⟩
    let d (n : ℕ) := wfMomentRate n + (n : ℝ) * a / 2
    have hd (n : ℕ) : 0 ≤ d n := by
      cases n with
      | zero => simp [d, wfMomentRate]
      | succ n =>
        simp only [d, wfMomentRate, Nat.cast_succ, add_sub_cancel_right]
        positivity
    refine ⟨monomialCapDeathChain N d hd, fun v n => ?_⟩
    rw [monomialCapDeathChain_apply, monomialTranspose_wfWeylOperator]
    simp [d]

theorem hasConservativeMonomialCapDual_zero_wfWeylOperator (s a b : ℝ) :
    HasConservativeMonomialCapDual 0 (wfWeylOperator s a b) := by
  refine ⟨monomialCapDeathChain 0 (fun _ => 0) (fun _ => le_rfl), ?_⟩
  intro v n
  have hn : n.val = 0 := by omega
  rw [monomialTranspose_wfWeylOperator, monomialCapDeathChain_apply, hn]
  simp [wfMomentRate]

end Rhone.Diffusion
