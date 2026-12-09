/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.SimplexRepresentation
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Literal nested Möhle--Sagitov integral-rate polynomials -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.IntegralRates
open Finset

/-- Source: mohle_sagitov1999_preprint, eq. (13), p. 4. -/
def prefixResidue {r : ℕ} (g : ℕ) (x : FiniteCoalescentSimplex r) : ℝ :=
  1 - ∑ i : Fin r, if i.val < g then (x.val i : ℝ) else 0

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
def convolutionT (A : ℕ → ℝ) (r : ℕ) : ℕ → ℕ → ℝ
  | 0, s => A r ^ s
  | j + 1, s => -∑ i ∈ range (s - 1),
      (i + 1 : ℝ) * convolutionT A r j i * A (r - (j + 1)) ^ (s - 2 - i)

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
theorem convolutionT_vanish (A : ℕ → ℝ) (r j s : ℕ) (h : s < 2 * j) :
    convolutionT A r j s = 0 := by
  induction j generalizing s with
  | zero => omega
  | succ j ih =>
    rw [convolutionT]
    apply neg_eq_zero.mpr
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    rw [ih i (by omega)]
    ring

/-- Source: mohle_sagitov1999_preprint, eq. (13), p. 4. -/
theorem convolutionT_zero (A : ℕ → ℝ) (r j : ℕ) :
    convolutionT A r j 0 = if j = 0 then 1 else 0 := by
  cases j <;> simp [convolutionT]

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
theorem convolutionT_succ (A : ℕ → ℝ) (r j s : ℕ) :
    convolutionT A r (j + 1) (s + 1) =
      A (r - (j + 1)) * convolutionT A r (j + 1) s -
        (s : ℝ) * convolutionT A r j (s - 1) := by
  cases s with
  | zero => simp [convolutionT]
  | succ s =>
    simp only [convolutionT, Nat.succ_sub_one,
      show s + 1 + 1 - 2 = s by omega]
    rw [sum_range_succ]
    have he : ∑ i ∈ range s,
        (i + 1 : ℝ) * convolutionT A r j i * A (r - (j + 1)) ^ (s - i) =
        A (r - (j + 1)) * ∑ i ∈ range s,
          (i + 1 : ℝ) * convolutionT A r j i * A (r - (j + 1)) ^ (s - 1 - i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hpow : s - i = (s - 1 - i) + 1 := by have := mem_range.mp hi; omega
      rw [hpow, pow_succ]
      ring
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [he]
    push_cast
    ring

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
def literalChain (A : ℕ → ℝ) (r : ℕ) : ℕ → ℕ → ℝ
  | 0, s => A r ^ s
  | j + 1, s => ∑ i ∈ Icc (2 * j + 1) (s - 1),
      (i : ℝ) * literalChain A r j (i - 1) * A (r - (j + 1)) ^ (s - i - 1)

/-- Source: mohle_sagitov1999_preprint, eq. (12)--(14), pp. 3--4. -/
def sourceT (r g s : ℕ) (x : FiniteCoalescentSimplex r) : ℝ :=
  if g ≤ r then convolutionT (fun n => prefixResidue n x) r (r - g) s else 0

/-- Source: mohle_sagitov1999_preprint, eq. (12)--(14), pp. 3--4. -/
theorem sourceT_above (r g s : ℕ) (x : FiniteCoalescentSimplex r) (h : r < g) :
    sourceT r g s x = 0 := by simp [sourceT, Nat.not_le.mpr h]

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
theorem sourceT_vanish (r g s : ℕ) (x : FiniteCoalescentSimplex r)
    (h : s < 2 * (r - g)) : sourceT r g s x = 0 := by
  unfold sourceT
  split_ifs
  · exact convolutionT_vanish _ _ _ _ h
  · rfl

/-- Source: mohle_sagitov1999_preprint, eq. (13), p. 4. -/
theorem sourceT_diagonal (r s : ℕ) (x : FiniteCoalescentSimplex r) :
    sourceT r r s x = prefixResidue r x ^ s := by simp [sourceT, convolutionT]

/-- Source: mohle_sagitov1999_preprint, eq. (13)--(14), p. 4. -/
theorem sourceT_zero (r g : ℕ) (x : FiniteCoalescentSimplex r) :
    sourceT r g 0 x = if g = r then 1 else 0 := by
  simp only [sourceT, convolutionT_zero]
  by_cases h : g ≤ r
  · by_cases hgr : g = r
    · simp [hgr]
    · have : r - g ≠ 0 := by omega
      simp [h, hgr, this]
  · have hne : g ≠ r := by omega
    simp [h, hne]

/-- Source: mohle_sagitov1999_preprint, eq. (13)--(14), p. 4. -/
theorem sourceT_succ (r g s : ℕ) (x : FiniteCoalescentSimplex r) (h : g ≤ r) :
    sourceT r g (s + 1) x = prefixResidue g x * sourceT r g s x -
      (s : ℝ) * sourceT r (g + 1) (s - 1) x := by
  rcases h.eq_or_lt with h | h
  · subst r
    simp [sourceT, convolutionT, pow_succ, mul_comm]
  · obtain ⟨j, hj⟩ : ∃ j, r - g = j + 1 := by exact ⟨r - g - 1, by omega⟩
    have hn : r - (g + 1) = j := by omega
    have hr : r - (j + 1) = g := by omega
    simpa only [sourceT, show g ≤ r by omega, show g + 1 ≤ r by omega, ite_true, hj, hn, hr] using
      convolutionT_succ (fun n => prefixResidue n x) r j s

/-- Source: mohle_sagitov1999_preprint, eq. (13), p. 4. -/
theorem continuous_prefixResidue {r : ℕ} (g : ℕ) :
    Continuous (prefixResidue (r := r) g) := by
  unfold prefixResidue
  refine continuous_const.sub (continuous_finsetSum _ fun i _ => ?_)
  split_ifs
  · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  · exact continuous_const

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
theorem continuous_convolutionT {X : Type*} [TopologicalSpace X] (A : ℕ → X → ℝ)
    (hA : ∀ n, Continuous (A n)) (r j : ℕ) :
    ∀ s : ℕ, Continuous (fun x => convolutionT (fun n => A n x) r j s) := by
  induction j with
  | zero => intro s; exact (hA r).pow s
  | succ j ih =>
    intro s
    simp only [convolutionT]
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    exact (continuous_const.mul (ih i)).mul ((hA _).pow _)

/-- Source: mohle_sagitov1999_preprint, eq. (12)--(14), pp. 3--4. -/
theorem continuous_sourceT (r g s : ℕ) :
    Continuous (sourceT r g s : FiniteCoalescentSimplex r → ℝ) := by
  unfold sourceT
  by_cases h : g ≤ r
  · simp only [h, ite_true]
    exact continuous_convolutionT (fun n x => prefixResidue n x)
      (fun n => continuous_prefixResidue n) r (r - g) s
  · simp only [h, ite_false]
    exact continuous_const

/-- Source: mohle_sagitov1999_preprint, eq. (14), p. 4. -/
theorem convolutionT_eq_literal (A : ℕ → ℝ) (r : ℕ) :
    ∀ j s : ℕ, convolutionT A r j s = (-1) ^ j * literalChain A r j s := by
  intro j
  induction j with
  | zero => intro s; simp [convolutionT, literalChain]
  | succ j ih =>
    intro s
    have hlit0 : ∀ i, i < 2 * j → literalChain A r j i = 0 := by
      intro i hi
      have h := ih i
      rw [convolutionT_vanish A r j i hi] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
    simp only [convolutionT, literalChain]
    simp_rw [ih]
    have hshift : ∑ i ∈ range (s - 1),
        ((i : ℝ) + 1) * ((-1) ^ j * literalChain A r j i) * A (r - (j + 1)) ^ (s - 2 - i) =
        (-1) ^ j * ∑ i ∈ Icc 1 (s - 1),
          (i : ℝ) * literalChain A r j (i - 1) * A (r - (j + 1)) ^ (s - i - 1) := by
      rw [mul_sum]
      have hr : range (s - 1) = Ico 0 (s - 1) := range_eq_Ico _
      have hI : Icc 1 (s - 1) = Ico 1 (s - 1 + 1) := by
        ext i; simp only [mem_Icc, mem_Ico]; omega
      rw [hI, hr, ← Finset.sum_Ico_add' (fun i : ℕ => (-1 : ℝ) ^ j *
        ((i : ℝ) * literalChain A r j (i - 1) * A (r - (j + 1)) ^ (s - i - 1))) 0 (s - 1) 1]
      apply sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).2
      simp only [Nat.add_sub_cancel]
      rw [show s - (i + 1) - 1 = s - 2 - i by omega]
      push_cast
      ring
    rw [hshift]
    have hsub : ∑ i ∈ Icc 1 (s - 1),
        (i : ℝ) * literalChain A r j (i - 1) * A (r - (j + 1)) ^ (s - i - 1) =
        ∑ i ∈ Icc (2 * j + 1) (s - 1),
        (i : ℝ) * literalChain A r j (i - 1) * A (r - (j + 1)) ^ (s - i - 1) := by
      by_cases hj : j = 0
      · subst hj; rfl
      · symm
        apply sum_subset
        · intro i hi
          simp only [mem_Icc] at hi ⊢
          omega
        · intro i hi hni
          simp only [mem_Icc] at hi hni
          rw [hlit0 (i - 1) (by omega)]
          simp
    rw [hsub]
    ring

end Rhone.Coalescent.MohleSagitov.IntegralRates
