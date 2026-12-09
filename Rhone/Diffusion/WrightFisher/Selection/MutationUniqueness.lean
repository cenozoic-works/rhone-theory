/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationDuality
public import Rhone.Diffusion.FiniteDualVariation
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniqueness from bounded branching and coalescing moments -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability Polynomial
open scoped NNReal

theorem wfMomentSystem_boundary_bound
    (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (hzero : ∀ n, f n 0 = 0)
    (hbound : ∀ n u, 0 ≤ u → |f n u| ≤ 2)
    (hderiv : ∀ n u, 0 ≤ u → HasDerivWithinAt (f n)
      ((wfMomentRate n + (n : ℝ) * a / 2) *
          (f (n - 1) u - f n u) +
        b * (n : ℝ) * (f (n + 1) u - f n u) -
        (n : ℝ) * d / 2 * f n u) (Set.Ici u) u)
    (K : ℕ) (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |f n.val t| ≤ 2 * b * (K : ℝ) * t *
      Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  let R := wfTruncatedDualChain b a d hb ha hd K
  let top : wfTruncatedDualState K := some ⟨K, Nat.lt_succ_self K⟩
  let F : wfTruncatedDualState K → ℝ → ℝ := fun i u =>
    match i with
    | none => 0
    | some j => f j.val u
  let G : wfTruncatedDualState K → ℝ → ℝ :=
    fun i u => if i = top then b * (K : ℝ) * f (K + 1) u else 0
  have hFc : ∀ i, Continuous (F i) := by
    intro i
    cases i with
    | none => exact continuous_const
    | some j => exact hf j.val
  have hGc : ∀ i, Continuous (G i) := by
    intro i
    dsimp only [G]
    split_ifs
    · exact continuous_const.mul (hf (K + 1))
    · exact continuous_const
  have hDF : ∀ i u, 0 ≤ u → HasDerivWithinAt (F i)
      ((∑ j, R.Q i j * F j u) + G i u) (Ici u) u := by
    intro i u hu
    cases i with
    | none => simpa [F, G, top, R, wfTruncatedDualChain, wfTruncatedDualMatrix]
        using (hasDerivWithinAt_const u (Ici u) (0 : ℝ))
    | some j =>
      have heq : (∑ k, R.Q (some j) k * F k u) + G (some j) u =
          (wfMomentRate j.val + (j.val : ℝ) * a / 2) *
              (f (j.val - 1) u - f j.val u) +
            b * (j.val : ℝ) * (f (j.val + 1) u - f j.val u) -
            (j.val : ℝ) * d / 2 * f j.val u := by
        change (∑ k, wfTruncatedDualMatrix b a d K (some j) k * F k u) + _ = _
        rw [wfTruncatedDualMatrix_apply]
        have htop : (some j : wfTruncatedDualState K) = top ↔ j.val = K := by
          simp [top, Fin.ext_iff]
        by_cases hj : j.val = K
        · simp [F, G, wfTruncatedDualDown, wfTruncatedDualUp, htop, hj]
          ring
        · have hjlt : j.val < K := by omega
          simp [F, G, wfTruncatedDualDown, wfTruncatedDualUp, htop, hj, hjlt]
          ring
      rw [heq]
      exact hderiv j.val u hu
  have hv := rateChain_variation_of_constants R F G hFc hGc hDF ht (some n)
  have heq : f n.val t = ∫ u in (0 : ℝ)..t,
      R.semigroup (t - u) (some n) top * (b * (K : ℝ) * f (K + 1) u) := by
    simpa [F, G, hzero, mul_ite] using hv
  let B : ℝ := 2 * b * (K : ℝ) * Real.exp ((b + 1 / 4) ^ 2 * t) *
    (2 : ℝ) ^ n.val / (2 : ℝ) ^ K
  have hIbound : ∀ u ∈ uIcc (0 : ℝ) t,
      ‖R.semigroup (t - u) (some n) top * (b * (K : ℝ) * f (K + 1) u)‖ ≤ B := by
    intro u hu
    rw [uIcc_of_le ht] at hu
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    have hP0 : 0 ≤ R.semigroup (t - u) (some n) top := R.semigroup_nonneg htu _ _
    have hP := wfTruncatedDualChain_top_entry_le b a d hb ha hd K n htu
    have he : Real.exp ((b + 1 / 4) ^ 2 * (t - u)) ≤
        Real.exp ((b + 1 / 4) ^ 2 * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self t hu.1) (sq_nonneg _))
    have hP' : R.semigroup (t - u) (some n) top ≤
        Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
      exact hP.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0, abs_mul,
      abs_of_nonneg (mul_nonneg hb (Nat.cast_nonneg K))]
    calc
      _ ≤ R.semigroup (t - u) (some n) top * (b * (K : ℝ) * 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbound (K + 1) u hu.1)
            (mul_nonneg hb (Nat.cast_nonneg K))) hP0
      _ ≤ (Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K) *
          (b * (K : ℝ) * 2) := mul_le_mul_of_nonneg_right hP' (by positivity)
      _ = B := by dsimp only [B]; ring
  rw [heq]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := B)
    (fun u hu => hIbound u (uIoc_subset_uIcc hu))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hI
  convert hI using 1
  dsimp only [B]
  ring

theorem wfMomentSystem_eq_zero
    (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (hzero : ∀ n, f n 0 = 0)
    (hbound : ∀ n u, 0 ≤ u → |f n u| ≤ 2)
    (hderiv : ∀ n u, 0 ≤ u → HasDerivWithinAt (f n)
      ((wfMomentRate n + (n : ℝ) * a / 2) *
          (f (n - 1) u - f n u) +
        b * (n : ℝ) * (f (n + 1) u - f n u) -
        (n : ℝ) * d / 2 * f n u) (Set.Ici u) u) :
    ∀ n t, 0 ≤ t → f n t = 0 := by
  intro n t ht
  let C : ℝ := 2 * b * t * Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n
  have hlim : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K))
      atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  have hle : ∀ᶠ K : ℕ in atTop, |f n t| ≤ C * ((K : ℝ) * (1 / 2 : ℝ) ^ K) := by
    filter_upwards [eventually_ge_atTop n] with K hK
    have h := wfMomentSystem_boundary_bound b a d hb ha hd f hf hzero hbound hderiv
      K ⟨n, by omega⟩ ht
    convert h using 1
    dsimp only [C]
    simp only [div_eq_mul_inv, one_mul, ← inv_pow]
    ring
  exact abs_nonpos_iff.mp (ge_of_tendsto hlim hle)

end Rhone.Diffusion
