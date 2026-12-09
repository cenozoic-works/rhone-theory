/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.Gibbs
public import Rhone.Probability.FiniteDivergence.Adv
public import Rhone.Probability.FiniteDivergence.DataProcessing
public import Rhone.Probability.FiniteDivergence.Pinsker

/-! # Exponential tilt on a statistic, and iterated tilting -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

noncomputable def tilt (T : α → β) (q p : FiniteLaw α) (h : AbsCont (push T p) (push T q)) :
    FiniteLaw α where
  mass := fun x => q.mass x * (push T p).mass (T x) / (push T q).mass (T x)
  nonneg := by
    intro x
    exact div_nonneg (mul_nonneg (q.nonneg x) ((push T p).nonneg (T x)))
      ((push T q).nonneg (T x))
  total := by
    have hconv : (∑ x, q.mass x * (push T p).mass (T x) / (push T q).mass (T x))
        = ∑ x, q.mass x * ((push T p).mass (T x) / (push T q).mass (T x)) :=
      Finset.sum_congr rfl (fun x _ => mul_div_assoc _ _ _)
    have hterm : ∀ b, (push T q).mass b * ((push T p).mass b / (push T q).mass b) = (push T p).mass
        b :=
      fun b => mul_div_cancel_of_imp' (h b)
    change (∑ x, q.mass x * (push T p).mass (T x) / (push T q).mass (T x)) = 1
    rw [hconv, sum_mul_comp_eq_sum_push_mul T q (fun b => (push T p).mass b / (push T q).mass b)]
    simp_rw [hterm]
    exact (push T p).total

private theorem tilt_apply (T : α → β) (q p : FiniteLaw α) (h : AbsCont (push T p) (push T q))
    (x : α) : (tilt T q p h).mass x = q.mass x * ((push T p).mass (T x) / (push T q).mass (T x)) :=
        by
  change q.mass x * (push T p).mass (T x) / (push T q).mass (T x)
      = q.mass x * ((push T p).mass (T x) / (push T q).mass (T x))
  exact mul_div_assoc _ _ _

private theorem tilt_absCont (T : α → β) (q p : FiniteLaw α) (h : AbsCont (push T p) (push T q)) :
    AbsCont (tilt T q p h) q := by
  intro x hx
  rw [tilt_apply, hx, zero_mul]

theorem push_tilt (T : α → β) (q p : FiniteLaw α) (h : AbsCont (push T p) (push T q)) :
    push T (tilt T q p h) = push T p := by
  apply finiteLaw_ext
  intro b
  change (∑ x, if T x = b then (tilt T q p h).mass x else 0) = (push T p).mass b
  have hrw : ∀ x, (if T x = b then (tilt T q p h).mass x else 0)
      = (if T x = b then q.mass x else 0) * ((push T p).mass b / (push T q).mass b) := by
    intro x
    by_cases hx : T x = b
    · simp only [hx, ite_true, tilt_apply]
    · simp [hx]
  rw [Finset.sum_congr rfl (fun x _ => hrw x), ← Finset.sum_mul]
  exact mul_div_cancel_of_imp' (h b)

theorem kl_tilt_pythagoras (T : α → β) (q p : FiniteLaw α) (hac : AbsCont p q) :
    kl p q = kl p (tilt T q p (push_absCont hac)) + kl (tilt T q p (push_absCont hac)) q := by
  have happ := tilt_apply T q p (push_absCont hac)
  have h1 : ∀ x, p.mass x * Real.log (p.mass x / q.mass x)
      = p.mass x * Real.log (p.mass x / (tilt T q p (push_absCont hac)).mass x)
        + p.mass x * Real.log ((push T p).mass (T x) / (push T q).mass (T x)) := by
    intro x
    rcases (p.nonneg x).lt_or_eq with hpx | hpx
    · have hqx : 0 < q.mass x := by
        rcases (q.nonneg x).lt_or_eq with h | h
        · exact h
        · exact absurd (hac x h.symm) hpx.ne'
      have hpT : 0 < (push T p).mass (T x) := lt_of_lt_of_le hpx (le_push_of_mem T p x)
      have hqT : 0 < (push T q).mass (T x) := lt_of_lt_of_le hqx (le_push_of_mem T q x)
      have hr : (push T p).mass (T x) / (push T q).mass (T x) ≠ 0 := div_ne_zero hpT.ne' hqT.ne'
      rw [happ x, Real.log_div hpx.ne' (mul_ne_zero hqx.ne' hr), Real.log_mul hqx.ne' hr,
        Real.log_div hpx.ne' hqx.ne']
      ring
    · rw [← hpx]
      simp
  have h2 : ∀ x, (tilt T q p (push_absCont hac)).mass x
        * Real.log ((tilt T q p (push_absCont hac)).mass x / q.mass x)
      = (tilt T q p (push_absCont hac)).mass x
        * Real.log ((push T p).mass (T x) / (push T q).mass (T x)) := by
    intro x
    rw [happ x]
    rcases (q.nonneg x).lt_or_eq with hqx | hqx
    · rw [mul_div_cancel_left₀ _ hqx.ne']
    · rw [← hqx]
      simp
  have hA : kl p q = kl p (tilt T q p (push_absCont hac))
      + ∑ b, (push T p).mass b * Real.log ((push T p).mass b / (push T q).mass b) := by
    calc kl p q = ∑ x, p.mass x * Real.log (p.mass x / q.mass x) := rfl
      _ = ∑ x, (p.mass x * Real.log (p.mass x / (tilt T q p (push_absCont hac)).mass x)
            + p.mass x * Real.log ((push T p).mass (T x) / (push T q).mass (T x))) :=
          Finset.sum_congr rfl (fun x _ => h1 x)
      _ = kl p (tilt T q p (push_absCont hac))
            + ∑ x, p.mass x * Real.log ((push T p).mass (T x) / (push T q).mass (T x)) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ = kl p (tilt T q p (push_absCont hac))
            + ∑ b, (push T p).mass b * Real.log ((push T p).mass b / (push T q).mass b) := by
          rw [sum_mul_comp_eq_sum_push_mul T p
            (fun b => Real.log ((push T p).mass b / (push T q).mass b))]
  have hB : kl (tilt T q p (push_absCont hac)) q
      = ∑ b, (push T p).mass b * Real.log ((push T p).mass b / (push T q).mass b) := by
    calc kl (tilt T q p (push_absCont hac)) q
        = ∑ x, (tilt T q p (push_absCont hac)).mass x
            * Real.log ((tilt T q p (push_absCont hac)).mass x / q.mass x) := rfl
      _ = ∑ x, (tilt T q p (push_absCont hac)).mass x
            * Real.log ((push T p).mass (T x) / (push T q).mass (T x)) :=
          Finset.sum_congr rfl (fun x _ => h2 x)
      _ = ∑ b, (push T (tilt T q p (push_absCont hac))).mass b
            * Real.log ((push T p).mass b / (push T q).mass b) :=
          sum_mul_comp_eq_sum_push_mul T (tilt T q p (push_absCont hac))
            (fun b => Real.log ((push T p).mass b / (push T q).mass b))
      _ = ∑ b, (push T p).mass b * Real.log ((push T p).mass b / (push T q).mass b) := by
          rw [push_tilt]
  rw [hB]
  exact hA

theorem kl_tilt_le (T : α → β) (q p : FiniteLaw α) (hac : AbsCont p q) :
    kl p (tilt T q p (push_absCont hac)) ≤ kl p q := by
  have h := kl_tilt_pythagoras T q p hac
  have hg := gibbs _ _ (tilt_absCont T q p (push_absCont hac))
  linarith

private theorem sum_comp_mul_push (T : α → β) (r : FiniteLaw α) (g : β → ℝ) :
    ∑ x, (g ∘ T) x * r.mass x = ∑ b, g b * (push T r).mass b := by
  calc ∑ x, (g ∘ T) x * r.mass x = ∑ x, r.mass x * g (T x) :=
        Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    _ = ∑ b, (push T r).mass b * g b := sum_mul_comp_eq_sum_push_mul T r g
    _ = ∑ b, g b * (push T r).mass b := Finset.sum_congr rfl (fun b _ => mul_comm _ _)

private theorem tilt_tv_symm {Y : Type*} [Fintype Y] (a b : FiniteLaw Y) : tv a b = tv b a := by
  unfold tv
  rw [Finset.sum_congr rfl (fun x _ => abs_sub_comm (a.mass x) (b.mass x))]

private theorem tilt_tv_nonneg {Y : Type*} [Fintype Y] (a b : FiniteLaw Y) : 0 ≤ tv a b := by
  unfold tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

theorem kl_tilt_round (T : α → β) (q p : FiniteLaw α) (hac : AbsCont p q) (g : β → ℝ)
    (h0 : ∀ b, 0 ≤ g b) (h1 : ∀ b, g b ≤ 1) :
    kl p (tilt T q p (push_absCont hac)) ≤ kl p q - 2 * adv (g ∘ T) p q ^ 2 := by
  have hpy := kl_tilt_pythagoras T q p hac
  have hac' : AbsCont (tilt T q p (push_absCont hac)) q := tilt_absCont T q p (push_absCont hac)
  have hkl0 : 0 ≤ kl (tilt T q p (push_absCont hac)) q := gibbs _ _ hac'
  have hpin := pinsker (tilt T q p (push_absCont hac)) q hac'
  have htv0 : 0 ≤ tv (tilt T q p (push_absCont hac)) q := tilt_tv_nonneg _ _
  have hk2 : 0 ≤ kl (tilt T q p (push_absCont hac)) q / 2 := by linarith
  have hsq : tv (tilt T q p (push_absCont hac)) q ^ 2
      ≤ kl (tilt T q p (push_absCont hac)) q / 2 := by
    have h := pow_le_pow_left₀ htv0 hpin 2
    rwa [Real.sq_sqrt hk2] at h
  have hpush : tv (push T p) (push T q) ≤ tv (tilt T q p (push_absCont hac)) q := by
    have h := tv_push_le T (tilt T q p (push_absCont hac)) q
    rwa [push_tilt] at h
  have hadv : adv (g ∘ T) p q = adv g (push T p) (push T q) := by
    unfold adv
    rw [sum_comp_mul_push T p g, sum_comp_mul_push T q g]
  have hup : adv g (push T p) (push T q) ≤ tv (push T p) (push T q) :=
    adv_le_tv (push T p) (push T q) g h0 h1
  have hlo : -adv g (push T p) (push T q) ≤ tv (push T p) (push T q) := by
    have h := adv_le_tv (push T q) (push T p) g h0 h1
    have hneg : adv g (push T q) (push T p) = -adv g (push T p) (push T q) := by
      unfold adv
      ring
    rw [hneg, tilt_tv_symm (push T q) (push T p)] at h
    exact h
  have hA2 : adv (g ∘ T) p q ^ 2 ≤ tv (tilt T q p (push_absCont hac)) q ^ 2 := by
    rw [hadv]
    exact sq_le_sq' (by linarith) (by linarith)
  linarith

theorem rounds_le (p : FiniteLaw α) (qs : ℕ → FiniteLaw α) (γ : ℝ) (K : ℕ)
    (hac : AbsCont p (qs K))
    (hstep : ∀ k < K, kl p (qs (k + 1)) ≤ kl p (qs k) - 2 * γ ^ 2) :
    2 * γ ^ 2 * K ≤ kl p (qs 0) := by
  have hind : ∀ k, k ≤ K → kl p (qs k) ≤ kl p (qs 0) - 2 * γ ^ 2 * k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n (by omega)
      push_cast
      linarith
  have hK := hind K le_rfl
  have hg := gibbs p (qs K) hac
  linarith

end Rhone.Probability.FiniteDivergence
