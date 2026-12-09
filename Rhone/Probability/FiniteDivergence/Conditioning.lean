/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.Gibbs
public import Mathlib.Algebra.BigOperators.Field

/-! # Conditioning on an event amplifies divergence by at most `1 / q(A)` -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def cond (q : FiniteLaw α) (A : Finset α) (hA : 0 < ∑ x ∈ A, q.mass x) : FiniteLaw α
    where
  mass := fun x => if x ∈ A then q.mass x / (∑ y ∈ A, q.mass y) else 0
  nonneg := fun x => by
    split
    · exact div_nonneg (q.nonneg x) hA.le
    · exact le_refl 0
  total := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hA.ne'

theorem cond_apply_mem (q : FiniteLaw α) (A : Finset α) (hA : 0 < ∑ x ∈ A, q.mass x)
    {x : α} (hx : x ∈ A) : (cond q A hA).mass x = q.mass x / (∑ y ∈ A, q.mass y) := by
  simp [cond, hx]

theorem cond_apply_not_mem (q : FiniteLaw α) (A : Finset α) (hA : 0 < ∑ x ∈ A, q.mass x)
    {x : α} (hx : x ∉ A) : (cond q A hA).mass x = 0 := by
  simp [cond, hx]

omit [DecidableEq α] in
theorem sum_absCont {q p : FiniteLaw α} (hac : AbsCont q p) (B : Finset α) :
    (∑ x ∈ B, p.mass x) = 0 → (∑ x ∈ B, q.mass x) = 0 := by
  intro hp0
  have hallp0 : ∀ x ∈ B, p.mass x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => p.nonneg x)).mp hp0
  exact Finset.sum_eq_zero (fun x hx => hac x (hallp0 x hx))

omit [DecidableEq α] in
theorem mass_pos_of_absCont {q p : FiniteLaw α} (hac : AbsCont q p) (B : Finset α)
    (hqB : 0 < ∑ x ∈ B, q.mass x) : 0 < ∑ x ∈ B, p.mass x := by
  rcases (Finset.sum_nonneg (fun x _ => p.nonneg x) : (0:ℝ) ≤ ∑ x ∈ B, p.mass x).lt_or_eq with h | h
  · exact h
  · exact absurd (sum_absCont hac B h.symm) hqB.ne'

theorem gibbs_term (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases hb.lt_or_eq with hbpos | hb0
  · rcases ha.lt_or_eq with hapos | ha0
    · have htpos : 0 < b / a := div_pos hbpos hapos
      have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos htpos
      have hlog' : Real.log (a / b) = - Real.log (b / a) := by
        rw [← Real.log_inv, inv_div]
      have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) :=
        mul_le_mul_of_nonneg_left hlog hapos.le
      have hadiv : a * (b / a) = b := by field_simp
      have hexpand : a * (b / a - 1) = b - a := by rw [mul_sub, hadiv, mul_one]
      rw [hlog', mul_neg]
      rw [hexpand] at hmul
      linarith
    · simp only [← ha0, zero_mul, zero_sub]
      linarith [hbpos]
  · have ha0 : a = 0 := hac hb0.symm
    simp [ha0, hb0.symm]

theorem sum_mem_eq_cond_add {q p : FiniteLaw α} (hac : AbsCont q p) (A : Finset α)
    (hqA : 0 < ∑ x ∈ A, q.mass x) (hpA : 0 < ∑ x ∈ A, p.mass x) :
    (∑ x ∈ A, q.mass x * Real.log (q.mass x / p.mass x))
      = (∑ x ∈ A, q.mass x) * kl (cond q A hqA) (cond p A hpA)
        + (∑ x ∈ A, q.mass x) * Real.log ((∑ x ∈ A, q.mass x) / (∑ x ∈ A, p.mass x)) := by
  set qA := ∑ x ∈ A, q.mass x with hqAdef
  set pA := ∑ x ∈ A, p.mass x with hpAdef
  have hterm : ∀ x ∈ A, q.mass x * Real.log (q.mass x / p.mass x)
      = qA * ((cond q A hqA).mass x * Real.log ((cond q A hqA).mass x / (cond p A hpA).mass x))
        + q.mass x * Real.log (qA / pA) := by
    intro x hx
    rw [cond_apply_mem q A hqA hx, cond_apply_mem p A hpA hx, ← hqAdef, ← hpAdef]
    rcases (q.nonneg x).lt_or_eq with hqpos | hq0
    · have hppos : 0 < p.mass x := by
        rcases (p.nonneg x).lt_or_eq with h | h
        · exact h
        · exact (hqpos.ne' (hac x h.symm)).elim
      have hqA' : qA ≠ 0 := hqA.ne'
      have hpA' : pA ≠ 0 := hpA.ne'
      have hqx' : q.mass x ≠ 0 := hqpos.ne'
      have hpx' : p.mass x ≠ 0 := hppos.ne'
      have hrx : q.mass x / qA ≠ 0 := div_ne_zero hqx' hqA'
      have hry : p.mass x / pA ≠ 0 := div_ne_zero hpx' hpA'
      have hcancel : qA * (q.mass x / qA) = q.mass x := mul_div_cancel₀ (q.mass x) hqA'
      rw [Real.log_div hrx hry, Real.log_div hqx' hqA', Real.log_div hpx' hpA',
          Real.log_div hqx' hpx', Real.log_div hqA' hpA', ← mul_assoc, hcancel]
      ring
    · simp [← hq0]
  calc (∑ x ∈ A, q.mass x * Real.log (q.mass x / p.mass x))
      = ∑ x ∈ A, (qA * ((cond q A hqA).mass x * Real.log ((cond q A hqA).mass x / (cond p A
      hpA).mass x))
          + q.mass x * Real.log (qA / pA)) := Finset.sum_congr rfl hterm
    _ = qA * ∑ x ∈ A, (cond q A hqA).mass x * Real.log ((cond q A hqA).mass x / (cond p A hpA).mass
    x)
          + Real.log (qA / pA) * ∑ x ∈ A, q.mass x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ = qA * kl (cond q A hqA) (cond p A hpA) + qA * Real.log (qA / pA) := by
        have hkl : (∑ x ∈ A,
            (cond q A hqA).mass x * Real.log ((cond q A hqA).mass x / (cond p A hpA).mass x))
            = kl (cond q A hqA) (cond p A hpA) := by
          change _ = ∑ x : α, (cond q A hqA).mass x * Real.log ((cond q A hqA).mass x / (cond p A
              hpA).mass x)
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun x => x ∈ A)]
          have hAeq : Finset.univ.filter (fun x => x ∈ A) = A := by
            ext x; simp
          have hzero : (∑ x ∈ Finset.univ.filter (fun x => x ∉ A),
              (cond q A hqA).mass x * Real.log ((cond q A hqA).mass x / (cond p A hpA).mass x)) = 0
                  := by
            apply Finset.sum_eq_zero
            intro x hx
            have hxA : x ∉ A := (Finset.mem_filter.mp hx).2
            rw [cond_apply_not_mem q A hqA hxA]
            ring
          rw [hAeq, hzero, add_zero]
        rw [hkl]
        ring

theorem cond_absCont {q p : FiniteLaw α} (hac : AbsCont q p) (A : Finset α)
    (hqA : 0 < ∑ x ∈ A, q.mass x) (hpA : 0 < ∑ x ∈ A, p.mass x) :
    AbsCont (cond q A hqA) (cond p A hpA) := by
  intro x hx0
  by_cases hxA : x ∈ A
  · rw [cond_apply_mem p A hpA hxA] at hx0
    have hpx0 : p.mass x = 0 := (div_eq_zero_iff.mp hx0).resolve_right hpA.ne'
    rw [cond_apply_mem q A hqA hxA, hac x hpx0, zero_div]
  · rw [cond_apply_not_mem q A hqA hxA]

theorem kl_cond_le {q p : FiniteLaw α} (hac : AbsCont q p) (A : Finset α)
    (hqA : 0 < ∑ x ∈ A, q.mass x) (hpA : 0 < ∑ x ∈ A, p.mass x) :
    kl (cond q A hqA) (cond p A hpA) ≤ kl q p / (∑ x ∈ A, q.mass x) := by
  set qA := ∑ x ∈ A, q.mass x with hqAdef
  set pA := ∑ x ∈ A, p.mass x with hpAdef
  set qAc := ∑ x ∈ Aᶜ, q.mass x with hqAcdef
  set pAc := ∑ x ∈ Aᶜ, p.mass x with hpAcdef
  have hsplit_q : qA + qAc = 1 := by
    rw [hqAdef, hqAcdef, Finset.sum_add_sum_compl]; exact q.total
  have hsplit_p : pA + pAc = 1 := by
    rw [hpAdef, hpAcdef, Finset.sum_add_sum_compl]; exact p.total
  have hklsplit : kl q p = (∑ x ∈ A, q.mass x * Real.log (q.mass x / p.mass x))
      + ∑ x ∈ Aᶜ, q.mass x * Real.log (q.mass x / p.mass x) := by
    change (∑ x : α, q.mass x * Real.log (q.mass x / p.mass x)) = _
    rw [Finset.sum_add_sum_compl]
  have hcoarse : 0 ≤ qA * Real.log (qA / pA) + qAc * Real.log (qAc / pAc) := by
    have h1 := gibbs_term qA pA (Finset.sum_nonneg (fun x _ => q.nonneg x))
      (Finset.sum_nonneg (fun x _ => p.nonneg x)) (sum_absCont hac A)
    have h2 := gibbs_term qAc pAc (Finset.sum_nonneg (fun x _ => q.nonneg x))
      (Finset.sum_nonneg (fun x _ => p.nonneg x)) (sum_absCont hac Aᶜ)
    linarith [h1, h2]
  have hAterm : (∑ x ∈ A, q.mass x * Real.log (q.mass x / p.mass x))
      = qA * kl (cond q A hqA) (cond p A hpA) + qA * Real.log (qA / pA) :=
    sum_mem_eq_cond_add hac A hqA hpA
  have hActerm : qAc * Real.log (qAc / pAc) ≤ ∑ x ∈ Aᶜ, q.mass x * Real.log (q.mass x / p.mass x)
      := by
    rcases (Finset.sum_nonneg (fun x _ => q.nonneg x) : (0:ℝ) ≤ qAc).lt_or_eq with hqAcpos | hqAc0
    · have hpAcpos : 0 < pAc := mass_pos_of_absCont hac Aᶜ hqAcpos
      have heq := sum_mem_eq_cond_add hac Aᶜ hqAcpos hpAcpos
      have hklnn : 0 ≤ kl (cond q Aᶜ hqAcpos) (cond p Aᶜ hpAcpos) :=
        gibbs (cond q Aᶜ hqAcpos) (cond p Aᶜ hpAcpos) (cond_absCont hac Aᶜ hqAcpos hpAcpos)
      have hqAceq : (∑ x ∈ Aᶜ, q.mass x) = qAc := rfl
      have hpAceq : (∑ x ∈ Aᶜ, p.mass x) = pAc := rfl
      rw [hqAceq, hpAceq] at heq
      nlinarith [heq, hklnn]
    · have hqAc0' : qAc = 0 := hqAc0.symm
      have hallq0 : ∀ x ∈ (Aᶜ : Finset α), q.mass x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => q.nonneg x)).mp hqAc0'
      have hzero : (∑ x ∈ Aᶜ, q.mass x * Real.log (q.mass x / p.mass x)) = 0 :=
        Finset.sum_eq_zero (fun x hx => by rw [hallq0 x hx]; ring)
      have hlhs0 : qAc * Real.log (qAc / pAc) = 0 := by simp [hqAc0']
      calc qAc * Real.log (qAc / pAc) = 0 := hlhs0
        _ ≤ ∑ x ∈ Aᶜ, q.mass x * Real.log (q.mass x / p.mass x) := hzero.ge
  have hfinal : qA * kl (cond q A hqA) (cond p A hpA) ≤ kl q p := by
    rw [hklsplit, hAterm]
    linarith [hActerm, hcoarse]
  rw [le_div_iff₀ hqA]
  nlinarith [hfinal]

theorem tv_cond_le {q p : FiniteLaw α} (A : Finset α)
    (hqA : 0 < ∑ x ∈ A, q.mass x) (hpA : 0 < ∑ x ∈ A, p.mass x) :
    tv (cond q A hqA) (cond p A hpA) ≤ 2 * tv q p / (∑ x ∈ A, q.mass x) := by
  classical
  set qA := ∑ x ∈ A, q.mass x with hqAdef
  set pA := ∑ x ∈ A, p.mass x with hpAdef
  have hqApos : 0 < qA := hqA
  have hpApos : 0 < pA := hpA
  have hqA' : qA ≠ 0 := hqApos.ne'
  have hpA' : pA ≠ 0 := hpApos.ne'
  set S : ℝ := ∑ x ∈ A, |q.mass x - p.mass x| with hSdef
  have hSle : S ≤ 2 * tv q p := by
    have hsub : S ≤ ∑ x, |q.mass x - p.mass x| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun x _ _ => abs_nonneg _)
    have htv2 : (∑ x, |q.mass x - p.mass x|) = 2 * tv q p := by unfold tv; ring
    linarith [hsub, htv2]
  have hgapA : |pA - qA| ≤ S := by
    have heq : pA - qA = ∑ x ∈ A, (p.mass x - q.mass x) := by
      rw [hpAdef, hqAdef, Finset.sum_sub_distrib]
    rw [heq]
    calc |∑ x ∈ A, (p.mass x - q.mass x)| ≤ ∑ x ∈ A, |p.mass x - q.mass x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ A, |q.mass x - p.mass x| := by
          apply Finset.sum_congr rfl; intro x _; rw [abs_sub_comm]
      _ = S := hSdef.symm
  have hpoint : ∀ x ∈ A, (cond q A hqA).mass x - (cond p A hpA).mass x
      = (q.mass x - p.mass x) / qA + p.mass x * (pA - qA) / (qA * pA) := by
    intro x hx
    rw [cond_apply_mem q A hqA hx, cond_apply_mem p A hpA hx]
    field_simp
    ring
  have hbound : ∀ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|
      ≤ |q.mass x - p.mass x| / qA + p.mass x * |pA - qA| / (qA * pA) := by
    intro x hx
    rw [hpoint x hx]
    have h1 : |(q.mass x - p.mass x) / qA + p.mass x * (pA - qA) / (qA * pA)|
        ≤ |(q.mass x - p.mass x) / qA| + |p.mass x * (pA - qA) / (qA * pA)| := abs_add_le _ _
    have h2 : |(q.mass x - p.mass x) / qA| = |q.mass x - p.mass x| / qA := by
      rw [abs_div, abs_of_pos hqApos]
    have h3 : |p.mass x * (pA - qA) / (qA * pA)| = p.mass x * |pA - qA| / (qA * pA) := by
      rw [abs_div, abs_mul, abs_of_nonneg (p.nonneg x), abs_mul, abs_of_pos hqApos,
        abs_of_pos hpApos]
    rw [h2, h3] at h1
    exact h1
  have hsumbound : (∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|)
      ≤ S / qA + pA * |pA - qA| / (qA * pA) := by
    calc (∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|)
        ≤ ∑ x ∈ A, (|q.mass x - p.mass x| / qA + p.mass x * |pA - qA| / (qA * pA)) :=
          Finset.sum_le_sum hbound
      _ = (∑ x ∈ A, |q.mass x - p.mass x|) / qA + (∑ x ∈ A, p.mass x) * |pA - qA| / (qA * pA) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
      _ = S / qA + pA * |pA - qA| / (qA * pA) := by rw [← hSdef, ← hpAdef]
  have hcancel : pA * |pA - qA| / (qA * pA) = |pA - qA| / qA := by
    field_simp
  rw [hcancel] at hsumbound
  have hfinal2 : (∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|) ≤ 2 * S / qA := by
    have hstep : S / qA + |pA - qA| / qA ≤ S / qA + S / qA := by
      have h := div_le_div_of_nonneg_right hgapA hqApos.le
      linarith
    calc (∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|)
        ≤ S / qA + |pA - qA| / qA := hsumbound
      _ ≤ S / qA + S / qA := hstep
      _ = 2 * S / qA := by ring
  have houtside : (∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|)
      = ∑ x, |(cond q A hqA).mass x - (cond p A hpA).mass x| := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro x _ hxA
    rw [cond_apply_not_mem q A hqA hxA, cond_apply_not_mem p A hpA hxA]
    simp
  have htv : tv (cond q A hqA) (cond p A hpA)
      = (1/2) * ∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x| := by
    unfold tv
    rw [← houtside]
  rw [htv]
  calc (1:ℝ)/2 * ∑ x ∈ A, |(cond q A hqA).mass x - (cond p A hpA).mass x|
      ≤ (1:ℝ)/2 * (2 * S / qA) := by
        apply mul_le_mul_of_nonneg_left hfinal2 (by norm_num)
    _ = S / qA := by ring
    _ ≤ 2 * tv q p / qA := div_le_div_of_nonneg_right hSle hqApos.le

end Rhone.Probability.FiniteDivergence
