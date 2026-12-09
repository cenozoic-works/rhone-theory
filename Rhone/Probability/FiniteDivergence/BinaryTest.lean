/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Chain
public import Rhone.Probability.FiniteDivergence.SampleSize

/-! # The binary divergence of a test's power and size -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

noncomputable def binKL (b a : ℝ) : ℝ :=
  b * Real.log (b / a) + (1 - b) * Real.log ((1 - b) / (1 - a))

noncomputable def bernoulli (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : FiniteLaw Bool where
  mass z := if z then b else 1 - b
  nonneg z := by
    cases z
    · simpa using h1
    · simpa using h0
  total := by simp

theorem kl_bernoulli {b a : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    kl (bernoulli b hb0 hb1) (bernoulli a ha0 ha1) = binKL b a := by
  simp only [kl, bernoulli, binKL, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]

variable {X : Type*} [Fintype X]

noncomputable def testChannel (φ : X → ℝ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    X → FiniteLaw Bool :=
  fun x => bernoulli (φ x) (h0 x) (h1 x)

theorem push_fst_joinK_testChannel_true (q : FiniteLaw X) (φ : X → ℝ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1) :
    (push Prod.fst (joinK q (testChannel φ h0 h1))).mass true = ∑ x, φ x * q.mass x := by
  change (∑ zx : Bool × X, if zx.1 = true then
      q.mass zx.2 * (testChannel φ h0 h1 zx.2).mass zx.1 else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [testChannel, bernoulli, mul_comm]

theorem push_fst_joinK_testChannel_false (q : FiniteLaw X) (φ : X → ℝ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1) :
    (push Prod.fst (joinK q (testChannel φ h0 h1))).mass false = 1 - ∑ x, φ x * q.mass x := by
  have htot := (push Prod.fst (joinK q (testChannel φ h0 h1))).total
  rw [Fintype.sum_bool, push_fst_joinK_testChannel_true] at htot
  linarith

theorem binKL_le_kl (q p : FiniteLaw X) (hac : AbsCont q p) (φ : X → ℝ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1) :
    binKL (∑ x, φ x * q.mass x) (∑ x, φ x * p.mass x) ≤ kl q p := by
  have hdp := kl_pushK_le q p (testChannel φ h0 h1) hac
  unfold pushK at hdp
  have hk : kl (push Prod.fst (joinK q (testChannel φ h0 h1)))
      (push Prod.fst (joinK p (testChannel φ h0 h1))) =
        binKL (∑ x, φ x * q.mass x) (∑ x, φ x * p.mass x) := by
    unfold kl binKL
    rw [Fintype.sum_bool, push_fst_joinK_testChannel_true, push_fst_joinK_testChannel_true,
      push_fst_joinK_testChannel_false, push_fst_joinK_testChannel_false]
  rw [hk] at hdp
  exact hdp

variable {α : Type*} [Fintype α]

theorem exists_test_corner (q p : FiniteLaw α) (φ : α → ℝ) (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∀ x, φ x ≤ 1) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab : a₀ < b₀) (hb₀ : b₀ ≤ 1)
    (hsize : ∑ x, φ x * p.mass x ≤ a₀) (hpower : b₀ ≤ ∑ x, φ x * q.mass x) :
    ∃ ψ : α → ℝ, (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      ∑ x, ψ x * q.mass x = b₀ ∧ ∑ x, ψ x * p.mass x = a₀ := by
  set β := ∑ x, φ x * q.mass x with hβ
  set γ := ∑ x, φ x * p.mass x with hγ
  have hγ0 : 0 ≤ γ := sum_nonneg fun x _ => mul_nonneg (h0 x) (p.nonneg x)
  have hβ1 : β ≤ 1 :=
    (sum_le_sum fun x _ => mul_le_of_le_one_left (q.nonneg x) (h1 x)).trans_eq q.total
  have hgap : 0 < β - γ := by linarith
  set w := (b₀ - a₀) / (β - γ) with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hgap.le
  have hwgap : w * (β - γ) = b₀ - a₀ := div_mul_cancel₀ _ hgap.ne'
  have hwγ : w * γ ≤ a₀ := by
    have hkey : (b₀ - a₀) * γ ≤ a₀ * (β - γ) := by
      nlinarith [mul_le_mul_of_nonneg_left hsize (by linarith : (0 : ℝ) ≤ b₀),
        mul_le_mul_of_nonneg_left hpower ha₀]
    have hmul : w * γ * (β - γ) = (b₀ - a₀) * γ := by rw [mul_right_comm, hwgap]
    exact le_of_mul_le_mul_right (by linarith) hgap
  have hw1 : w * (1 - γ) ≤ 1 - a₀ := by
    have hkey : (b₀ - a₀) * (1 - γ) ≤ (1 - a₀) * (β - γ) := by
      nlinarith [mul_le_mul_of_nonneg_right hsize (by linarith : (0 : ℝ) ≤ 1 - b₀),
        mul_nonneg (by linarith : (0 : ℝ) ≤ β - b₀) (by linarith : (0 : ℝ) ≤ 1 - a₀)]
    have hmul : w * (1 - γ) * (β - γ) = (b₀ - a₀) * (1 - γ) := by rw [mul_right_comm, hwgap]
    exact le_of_mul_le_mul_right (by linarith) hgap
  have hmean : ∀ r : FiniteLaw α,
      ∑ x, (a₀ - w * γ + w * φ x) * r.mass x = a₀ - w * γ + w * ∑ x, φ x * r.mass x := by
    intro r
    have hsplit : ∑ x, (a₀ - w * γ + w * φ x) * r.mass x =
        ∑ x, ((a₀ - w * γ) * r.mass x + w * (φ x * r.mass x)) :=
      sum_congr rfl fun x _ => by ring
    rw [hsplit, sum_add_distrib, ← mul_sum, ← mul_sum, r.total, mul_one]
  refine ⟨fun x => a₀ - w * γ + w * φ x, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hw0 (h0 x)]
  · nlinarith [mul_le_mul_of_nonneg_left (h1 x) hw0]
  · change ∑ x, (a₀ - w * γ + w * φ x) * q.mass x = b₀
    rw [hmean q, ← hβ]
    linear_combination hwgap
  · change ∑ x, (a₀ - w * γ + w * φ x) * p.mass x = a₀
    rw [hmean p, ← hγ]
    ring

theorem binKL_le_mul_kl_prodN (q p : FiniteLaw α) (hac : AbsCont q p) (N : ℕ)
    (φ : (Fin N → α) → ℝ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hb₀ : b₀ ≤ 1)
    (hsize : ∑ x, φ x * (prodN p N).mass x ≤ a₀)
    (hpower : b₀ ≤ ∑ x, φ x * (prodN q N).mass x) :
    binKL b₀ a₀ ≤ N * kl q p := by
  obtain ⟨ψ, hψ0, hψ1, hq, hp⟩ :=
    exists_test_corner (prodN q N) (prodN p N) φ h0 h1 ha₀.le hab hb₀ hsize hpower
  have h := binKL_le_kl (prodN q N) (prodN p N) (absCont_prodN hac N) ψ hψ0 hψ1
  rwa [hq, hp, kl_prodN q p N hac] at h

end Rhone.Probability.FiniteDivergence
