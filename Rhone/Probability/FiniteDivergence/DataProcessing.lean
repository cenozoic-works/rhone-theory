/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.Gibbs
public import Rhone.Probability.FiniteDivergence.Conditioning

/-! # Total variation and KL do not increase under a deterministic map -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

noncomputable def push (f : α → β) (q : FiniteLaw α) : FiniteLaw β where
  mass := fun y => ∑ x, if f x = y then q.mass x else 0
  nonneg := fun y => Finset.sum_nonneg (fun x _ => by
    split
    · exact q.nonneg x
    · exact le_refl 0)
  total := by
    rw [Finset.sum_comm]
    have h : ∀ x, (∑ y, if f x = y then q.mass x else 0) = q.mass x := by
      intro x
      rw [Finset.sum_ite_eq Finset.univ (f x) (fun _ => q.mass x)]
      simp
    simp_rw [h]
    exact q.total

theorem tv_push_le (f : α → β) (q p : FiniteLaw α) :
    tv (push f q) (push f p) ≤ tv q p := by
  classical
  have hdiff : ∀ y, (push f q).mass y - (push f p).mass y
      = ∑ x, if f x = y then q.mass x - p.mass x else 0 := by
    intro y
    change (∑ x, if f x = y then q.mass x else 0) - (∑ x, if f x = y then p.mass x else 0) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> ring
  have hbound : ∀ y, |(push f q).mass y - (push f p).mass y|
      ≤ ∑ x, if f x = y then |q.mass x - p.mass x| else 0 := by
    intro y
    rw [hdiff y]
    calc |∑ x, if f x = y then q.mass x - p.mass x else 0|
        ≤ ∑ x, |if f x = y then q.mass x - p.mass x else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, if f x = y then |q.mass x - p.mass x| else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          split <;> simp
  have hsum : (∑ y, ∑ x, if f x = y then |q.mass x - p.mass x| else 0) = ∑ x, |q.mass x - p.mass x|
      := by
    rw [Finset.sum_comm]
    have h : ∀ x, (∑ y, if f x = y then |q.mass x - p.mass x| else 0) = |q.mass x - p.mass x| := by
      intro x
      rw [Finset.sum_ite_eq Finset.univ (f x) (fun _ => |q.mass x - p.mass x|)]
      simp
    simp_rw [h]
  change (1/2 : ℝ) * ∑ y, |(push f q).mass y - (push f p).mass y| ≤ (1/2 : ℝ) * ∑ x, |q.mass x -
      p.mass x|
  have hstep : (∑ y, |(push f q).mass y - (push f p).mass y|)
      ≤ ∑ y, ∑ x, if f x = y then |q.mass x - p.mass x| else 0 :=
    Finset.sum_le_sum (fun y _ => hbound y)
  have : (∑ y, |(push f q).mass y - (push f p).mass y|) ≤ ∑ x, |q.mass x - p.mass x| := by
    rw [← hsum]; exact hstep
  linarith

theorem push_absCont {f : α → β} {q p : FiniteLaw α} (hac : AbsCont q p) :
    AbsCont (push f q) (push f p) := by
  intro y hy0
  have hy0' : (∑ x, if f x = y then p.mass x else 0) = 0 := hy0
  have hnn : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ (if f x = y then p.mass x else 0) := by
    intro x _; split
    · exact p.nonneg x
    · exact le_refl 0
  have hall : ∀ x ∈ (Finset.univ : Finset α), (if f x = y then p.mass x else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hy0'
  change (∑ x, if f x = y then q.mass x else 0) = 0
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : f x = y
  · have hpx0 : p.mass x = 0 := by have := hall x (Finset.mem_univ x); simpa [hx] using this
    simp [hx, hac x hpx0]
  · simp [hx]

theorem push_mass_pos {f : α → β} {q p : FiniteLaw α} (hac : AbsCont q p) {y : β}
    (hqy : 0 < (push f q).mass y) : 0 < (push f p).mass y := by
  by_contra h
  push Not at h
  have hp0 : (push f p).mass y = 0 := le_antisymm h ((push f p).nonneg y)
  have hq0 : (push f q).mass y = 0 := push_absCont hac y hp0
  linarith

theorem le_push_of_mem (f : α → β) (q : FiniteLaw α) (x : α) :
    q.mass x ≤ (push f q).mass (f x) := by
  change q.mass x ≤ ∑ x', if f x' = f x then q.mass x' else 0
  have hle : (fun x' : α => if f x' = f x then q.mass x' else 0) x
      ≤ ∑ x' ∈ (Finset.univ : Finset α), (fun x' : α => if f x' = f x then q.mass x' else 0) x' :=
    Finset.single_le_sum
      (f := fun x' : α => if f x' = f x then q.mass x' else 0)
      (fun x' _ => by
        split
        · exact q.nonneg x'
        · exact le_refl 0)
      (Finset.mem_univ x)
  simpa using hle

theorem sum_mul_comp_eq_sum_push_mul (f : α → β) (q : FiniteLaw α) (h : β → ℝ) :
    (∑ x, q.mass x * h (f x)) = ∑ y, (push f q).mass y * h y := by
  classical
  have heq : ∀ x, q.mass x * h (f x) = ∑ y, if f x = y then q.mass x * h y else 0 := by
    intro x
    rw [Finset.sum_ite_eq Finset.univ (f x) (fun y => q.mass x * h y)]
    simp
  simp_rw [heq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have hrw : ∀ x, (if f x = y then q.mass x * h y else 0) = (if f x = y then q.mass x else 0) * h y
      := by
    intro x; split <;> ring
  simp_rw [hrw]
  rw [← Finset.sum_mul]
  rfl

noncomputable def fiberCondKL (f : α → β) (q p : FiniteLaw α) : ℝ :=
  ∑ x, q.mass x * Real.log ((q.mass x * (push f p).mass (f x)) / (p.mass x * (push f q).mass (f x)))

theorem kl_eq_push_add_fiberCondKL (f : α → β) (q p : FiniteLaw α) (hac : AbsCont q p) :
    kl q p = kl (push f q) (push f p) + fiberCondKL f q p := by
  classical
  have hpoint : ∀ x, q.mass x * Real.log (q.mass x / p.mass x)
      = q.mass x * Real.log ((push f q).mass (f x) / (push f p).mass (f x))
        + q.mass x * Real.log ((q.mass x * (push f p).mass (f x)) / (p.mass x * (push f q).mass (f
        x))) := by
    intro x
    set y := f x with hy
    have hfx : f x = y := hy.symm
    rcases (q.nonneg x).lt_or_eq with hqpos | hq0
    · have hppos : 0 < p.mass x := by
        rcases (p.nonneg x).lt_or_eq with h | h
        · exact h
        · exact (hqpos.ne' (hac x h.symm)).elim
      have hQYpos : 0 < (push f q).mass y := by
        have hle := le_push_of_mem f q x
        rw [hfx] at hle
        linarith
      have hPYpos : 0 < (push f p).mass y := push_mass_pos hac hQYpos
      have hqx' : q.mass x ≠ 0 := hqpos.ne'
      have hpx' : p.mass x ≠ 0 := hppos.ne'
      have hQY' : (push f q).mass y ≠ 0 := hQYpos.ne'
      have hPY' : (push f p).mass y ≠ 0 := hPYpos.ne'
      have elog : Real.log (q.mass x / p.mass x)
          = Real.log ((push f q).mass y / (push f p).mass y)
            + Real.log ((q.mass x * (push f p).mass y) / (p.mass x * (push f q).mass y)) := by
        rw [Real.log_div hqx' hpx', Real.log_div hQY' hPY',
          Real.log_div (mul_ne_zero hqx' hPY') (mul_ne_zero hpx' hQY'),
          Real.log_mul hqx' hPY', Real.log_mul hpx' hQY']
        ring
      rw [elog]; ring
    · simp [← hq0]
  calc kl q p = ∑ x, q.mass x * Real.log (q.mass x / p.mass x) := rfl
    _ = ∑ x, (q.mass x * Real.log ((push f q).mass (f x) / (push f p).mass (f x))
          + q.mass x * Real.log ((q.mass x * (push f p).mass (f x))
            / (p.mass x * (push f q).mass (f x)))) :=
        Finset.sum_congr rfl (fun x _ => hpoint x)
    _ = (∑ x, q.mass x * Real.log ((push f q).mass (f x) / (push f p).mass (f x)))
          + fiberCondKL f q p := by
        rw [Finset.sum_add_distrib]; rfl
    _ = (∑ y, (push f q).mass y * Real.log ((push f q).mass y / (push f p).mass y))
          + fiberCondKL f q p := by
        rw [sum_mul_comp_eq_sum_push_mul f q
          (fun y => Real.log ((push f q).mass y / (push f p).mass y))]
    _ = kl (push f q) (push f p) + fiberCondKL f q p := rfl

theorem fiberCondKL_nonneg (f : α → β) (q p : FiniteLaw α) (hac : AbsCont q p) :
    0 ≤ fiberCondKL f q p := by
  classical
  set b : α → ℝ := fun x => p.mass x * ((push f q).mass (f x) / (push f p).mass (f x)) with hb
  have hbeval : ∀ x, b x = p.mass x * ((push f q).mass (f x) / (push f p).mass (f x)) := fun x => by
    rw [hb]
  have hbnn : ∀ x, 0 ≤ b x := by
    intro x
    rw [hbeval]
    exact mul_nonneg (p.nonneg x) (div_nonneg ((push f q).nonneg (f x)) ((push f p).nonneg (f x)))
  have hterm : ∀ x, b x = 0 → q.mass x = 0 := by
    intro x hbx
    rw [hbeval] at hbx
    by_cases hPY : (push f p).mass (f x) = 0
    · have hQY : (push f q).mass (f x) = 0 := push_absCont hac (f x) hPY
      have hle := le_push_of_mem f q x
      rw [hQY] at hle
      exact le_antisymm hle (q.nonneg x)
    · rcases mul_eq_zero.mp hbx with hpx0 | hratio0
      · exact hac x hpx0
      · rcases div_eq_zero_iff.mp hratio0 with hQY0 | hPY0
        · have hle := le_push_of_mem f q x
          rw [hQY0] at hle
          exact le_antisymm hle (q.nonneg x)
        · exact absurd hPY0 hPY
  have hgibbs : ∀ x, q.mass x - b x ≤ q.mass x * Real.log (q.mass x / b x) :=
    fun x => gibbs_term (q.mass x) (b x) (q.nonneg x) (hbnn x) (hterm x)
  have hmatch : ∀ x, b x ≠ 0 →
      q.mass x * Real.log (q.mass x / b x)
        = q.mass x * Real.log ((q.mass x * (push f p).mass (f x)) / (p.mass x * (push f q).mass (f
        x))) := by
    intro x hbx
    have hPY : (push f p).mass (f x) ≠ 0 := by
      intro hPY0; apply hbx; rw [hbeval, hPY0]; simp
    have hrw : q.mass x / b x
        = (q.mass x * (push f p).mass (f x)) / (p.mass x * (push f q).mass (f x)) := by
      rw [hbeval]; field_simp
    rw [hrw]
  have hsum_le : (∑ x, (q.mass x - b x)) ≤ ∑ x, q.mass x * Real.log (q.mass x / b x) :=
    Finset.sum_le_sum (fun x _ => hgibbs x)
  have hsumb : (∑ x, b x) = 1 := by
    have hconv : (∑ x, b x) = ∑ x, p.mass x * ((push f q).mass (f x) / (push f p).mass (f x)) :=
      Finset.sum_congr rfl (fun x _ => hbeval x)
    rw [hconv, sum_mul_comp_eq_sum_push_mul f p (fun y => (push f q).mass y / (push f p).mass y)]
    have hterm2 : ∀ y, (push f p).mass y * ((push f q).mass y / (push f p).mass y) = (push f
        q).mass y := by
      intro y
      by_cases hPYy : (push f p).mass y = 0
      · have hQYy : (push f q).mass y = 0 := push_absCont hac y hPYy
        rw [hPYy, hQYy]; simp
      · field_simp
    simp_rw [hterm2]
    exact (push f q).total
  have hsum0 : (∑ x, (q.mass x - b x)) = 0 := by
    rw [Finset.sum_sub_distrib, q.total, hsumb]
    ring
  have hrhs : (∑ x, q.mass x * Real.log (q.mass x / b x)) = fiberCondKL f q p := by
    unfold fiberCondKL
    apply Finset.sum_congr rfl
    intro x _
    by_cases hbx : b x = 0
    · have hqx0 : q.mass x = 0 := hterm x hbx
      simp [hqx0]
    · exact hmatch x hbx
  rw [hsum0] at hsum_le
  rw [hrhs] at hsum_le
  linarith

theorem kl_push_le (f : α → β) (q p : FiniteLaw α) (hac : AbsCont q p) :
    kl (push f q) (push f p) ≤ kl q p := by
  have h := kl_eq_push_add_fiberCondKL f q p hac
  have hnn := fiberCondKL_nonneg f q p hac
  linarith

end Rhone.Probability.FiniteDivergence
