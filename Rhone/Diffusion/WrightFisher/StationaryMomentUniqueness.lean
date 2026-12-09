/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisherUniqueness

/-!
# Bounded harmonic Wright–Fisher moment sequences -/

@[expose] public section

namespace Rhone.Diffusion

theorem eq_zero_of_bounded_wfStationaryRecurrence
    {b a d : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 < d)
    {h : ℕ → ℝ} (h0 : h 0 = 0)
    (hbounded : ∃ M : ℝ, ∀ n : ℕ, |h n| ≤ M)
    (hrec : ∀ n : ℕ,
      (wfMomentRate n + (n : ℝ) * a / 2) * (h (n - 1) - h n) +
        b * (n : ℝ) * (h (n + 1) - h n) -
        (n : ℝ) * d / 2 * h n = 0) :
    ∀ n : ℕ, h n = 0 := by
  obtain ⟨M, hM⟩ := hbounded
  have hnonpos : ∀ (u : ℕ → ℝ), u 0 = 0 → (∀ n, u n ≤ M) →
      (∀ n : ℕ,
        (wfMomentRate n + (n : ℝ) * a / 2) * (u (n - 1) - u n) +
          b * (n : ℝ) * (u (n + 1) - u n) -
          (n : ℝ) * d / 2 * u n = 0) → ∀ n, u n ≤ 0 := by
    intro u hu0 hub hurec n
    by_contra hn
    have hnpos : 0 < u n := lt_of_not_ge hn
    have hex : ∃ j, 0 < u j := ⟨n, hnpos⟩
    let j := Nat.find hex
    have hjpos : 0 < u j := Nat.find_spec hex
    have hj : 0 < j := by
      by_contra hj
      have hj0 : j = 0 := by omega
      simp [hj0, hu0] at hjpos
    have hprev : u (j - 1) ≤ u j := by
      have hprev0 : u (j - 1) ≤ 0 := by
        apply le_of_not_gt
        intro hp
        have hmin : j ≤ j - 1 := Nat.find_min' hex hp
        omega
      exact hprev0.trans hjpos.le
    have hstep (k : ℕ) (hk : 0 < k) (hprev : u (k - 1) ≤ u k) :
        d * u k ≤ 2 * b * (u (k + 1) - u k) := by
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hA : 0 ≤ wfMomentRate k + (k : ℝ) * a / 2 :=
        add_nonneg
          (div_nonneg (mul_nonneg hk0.le (sub_nonneg.mpr hk1)) (by norm_num))
          (div_nonneg (mul_nonneg hk0.le ha) (by norm_num))
      have hdown : (wfMomentRate k + (k : ℝ) * a / 2) *
          (u (k - 1) - u k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr hprev)
      have hmul : (k : ℝ) * (d * u k) ≤
          (k : ℝ) * (2 * b * (u (k + 1) - u k)) := by
        nlinarith [hurec k]
      exact (mul_le_mul_iff_right₀ hk0).mp hmul
    by_cases hb0 : b = 0
    · have h := hstep j hj hprev
      simp only [hb0, mul_zero, zero_mul] at h
      exact (not_le_of_gt (mul_pos hd hjpos)) h
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let delta : ℝ := d * u j / (2 * b)
    have hdelta : 0 < delta := div_pos (mul_pos hd hjpos) (by positivity)
    have hlin : ∀ k : ℕ,
        u j + (k : ℝ) * delta ≤ u (j + k) ∧
          u (j + k - 1) ≤ u (j + k) := by
      intro k
      induction k with
      | zero => simpa using (And.intro (le_refl (u j)) hprev)
      | succ k ih =>
        have hcurrent : u j ≤ u (j + k) :=
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hdelta.le)).trans ih.1
        have hstep' := hstep (j + k) (by omega) ih.2
        have hdelta' : delta ≤ u (j + k + 1) - u (j + k) := by
          apply (div_le_iff₀ (show 0 < 2 * b by positivity)).mpr
          have hh := (mul_le_mul_of_nonneg_left hcurrent hd.le).trans hstep'
          nlinarith [hh]
        constructor
        · simp only [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]
          nlinarith [ih.1]
        · have hidx : j + (k + 1) - 1 = j + k := by omega
          rw [hidx, ← Nat.add_assoc]
          linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((M - u j) / delta)
    have hk' : M - u j < (k : ℝ) * delta := (div_lt_iff₀ hdelta).mp hk
    have hupper := hub (j + k)
    have hlower := (hlin k).1
    linarith
  intro n
  have hp : h n ≤ 0 := hnonpos h h0
    (fun k => (le_abs_self (h k)).trans (hM k)) hrec n
  have hn : -h n ≤ 0 := hnonpos (fun k => -h k) (by simp [h0])
    (fun k => (neg_le_abs (h k)).trans (hM k))
    (fun k => by nlinarith [hrec k]) n
  linarith

end Rhone.Diffusion
