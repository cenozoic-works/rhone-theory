/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationUniqueness

/-! # Quantitative cap approximation of the branching and coalescing moment system -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Set Filter Topology Rhone.MarkovChain

def wfCapPayoff (K : ℕ) (v : ℕ → ℝ) : wfTruncatedDualState K → ℝ
  | none => 0
  | some j => v j.val

noncomputable def wfCapExpectation (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (K : ℕ) (v : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if hn : n ≤ K then
    ∑ j, (wfTruncatedDualChain b a d hb ha hd K).semigroup t (some ⟨n, by omega⟩) j *
      wfCapPayoff K v j
  else 0

theorem wfCapExpectation_of_le (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (K : ℕ) (v : ℕ → ℝ) (n : Fin (K + 1)) (t : ℝ) :
    wfCapExpectation b a d hb ha hd K v n.val t =
      ∑ j, (wfTruncatedDualChain b a d hb ha hd K).semigroup t (some n) j * wfCapPayoff K v j := by
  rw [wfCapExpectation, dite_eq_left (show n.val ≤ K by omega)]

theorem abs_wfCapExpectation_le (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (K : ℕ) (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ n, |v n| ≤ B)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |wfCapExpectation b a d hb ha hd K v n t| ≤ B := by
  unfold wfCapExpectation
  split
  · rename_i hn
    let R := wfTruncatedDualChain b a d hb ha hd K
    let i : wfTruncatedDualState K := some ⟨n, by omega⟩
    have hR j := R.semigroup_nonneg ht i j
    calc
      _ ≤ ∑ j, |R.semigroup t i j * wfCapPayoff K v j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, R.semigroup t i j * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hR j)]
        apply mul_le_mul_of_nonneg_left _ (hR j)
        cases j with
        | none => simpa [wfCapPayoff] using hB
        | some m => exact hv m.val
      _ = B := by rw [← Finset.sum_mul, R.semigroup_row_sum, one_mul]
  · simpa using hB

theorem wfTruncatedDualChain_overflow_bound (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (K : ℕ) (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (wfTruncatedDualChain b a 0 hb ha le_rfl K).semigroup t (some n) none ≤
      b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  let R := wfTruncatedDualChain b a 0 hb ha le_rfl K
  let top : wfTruncatedDualState K := some (Fin.last K)
  have hQ (i : wfTruncatedDualState K) :
      R.Q i none = if i = top then b * (K : ℝ) else 0 := by
    cases i with
    | none => simp [R, top, wfTruncatedDualChain, wfTruncatedDualMatrix]
    | some i =>
      have hi : (some i : wfTruncatedDualState K) = top ↔ i.val = K := by
        simp [top, Fin.ext_iff]
      by_cases he : i.val = K
      · simp [R, wfTruncatedDualChain, wfTruncatedDualMatrix, wfTruncatedDualUp,
          wfTruncatedDualDown, he, hi]
      · have hlt : i.val < K := by omega
        simp [R, wfTruncatedDualChain, wfTruncatedDualMatrix, wfTruncatedDualUp,
          wfTruncatedDualDown, hlt, he, hi]
  have hDeriv (u : ℝ) : HasDerivAt (fun u => R.semigroup u (some n) none)
      (R.semigroup u (some n) top * (b * (K : ℝ))) u := by
    convert R.hasDerivAt_semigroup u (some n) none using 1
    simp [Matrix.mul_apply, hQ, mul_ite]
  have hC : Continuous (fun u => R.semigroup u (some n) top) :=
    continuous_iff_continuousAt.mpr fun u => (R.hasDerivAt_semigroup u (some n) top).continuousAt
  have hInt : IntervalIntegrable (fun u => R.semigroup u (some n) top * (b * (K : ℝ))) volume 0 t :=
    (hC.mul continuous_const).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDeriv u) hInt
  have hZero : R.semigroup 0 (some n) none = 0 := by simp [R.semigroup_zero]
  rw [hZero, sub_zero] at h
  change R.semigroup t (some n) none ≤ _
  rw [← h]
  let C := Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K * (b * K)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := C)
    (f := fun u => R.semigroup u (some n) top * (b * (K : ℝ))) (fun u hu => by
      have hu' := uIoc_subset_uIcc hu
      rw [uIcc_of_le ht] at hu'
      have hu₀ : 0 ≤ u := hu'.1
      have hTop := wfTruncatedDualChain_top_entry_le b a 0 hb ha le_rfl K n hu₀
      have hExp : Real.exp ((b + 1 / 4) ^ 2 * u) ≤ Real.exp ((b + 1 / 4) ^ 2 * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 (sq_nonneg _))
      have hTop' : R.semigroup u (some n) top ≤
          Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K :=
        hTop.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (by positivity))
          (by positivity))
      have hK : 0 ≤ b * (K : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (R.semigroup_nonneg hu₀ (some n) top) hK)]
      exact mul_le_mul_of_nonneg_right hTop' hK)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hI
  refine (le_abs_self _).trans (hI.trans_eq ?_)
  dsimp only [C]
  ring

theorem wfMomentSystem_cap_approximation (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (B : ℝ)
    (hbound : ∀ n u, 0 ≤ u → |f n u| ≤ B)
    (K : ℕ)
    (hderiv : ∀ n ≤ K, ∀ u, 0 ≤ u → HasDerivWithinAt (f n)
      ((wfMomentRate n + (n : ℝ) * a / 2) * (f (n - 1) u - f n u) +
        b * (n : ℝ) * (f (n + 1) u - f n u) - (n : ℝ) * d / 2 * f n u) (Ici u) u)
    (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |f n.val t - wfCapExpectation b a d hb ha hd K (fun j => f j 0) n.val t| ≤
      B * b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2 * t) *
        (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  let R := wfTruncatedDualChain b a d hb ha hd K
  let top : wfTruncatedDualState K := some (Fin.last K)
  let F (i : wfTruncatedDualState K) (u : ℝ) :=
    match i with
    | none => 0
    | some j => f j.val u
  let G (i : wfTruncatedDualState K) (u : ℝ) :=
    if i = top then b * (K : ℝ) * f (K + 1) u else 0
  have hFc (i : wfTruncatedDualState K) : Continuous (F i) := by
    cases i with
    | none => exact continuous_const
    | some j => exact hf j.val
  have hGc (i : wfTruncatedDualState K) : Continuous (G i) := by
    dsimp only [G]
    split
    · exact continuous_const.mul (hf (K + 1))
    · exact continuous_const
  have hD (i : wfTruncatedDualState K) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (F i) ((∑ j, R.Q i j * F j u) + G i u) (Ici u) u := by
    cases i with
    | none => simpa [F, G, top, R, wfTruncatedDualChain, wfTruncatedDualMatrix]
        using (hasDerivWithinAt_const u (Ici u) (0 : ℝ))
    | some j =>
      have heq : (∑ k, R.Q (some j) k * F k u) + G (some j) u =
          (wfMomentRate j.val + (j.val : ℝ) * a / 2) * (f (j.val - 1) u - f j.val u) +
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
      exact hderiv j.val (by omega) u hu
  have hv := rateChain_variation_of_constants R F G hFc hGc hD ht (some n)
  have heq :
      f n.val t - wfCapExpectation b a d hb ha hd K (fun j => f j 0) n.val t =
        ∫ u in (0 : ℝ)..t, R.semigroup (t - u) (some n) top * (b * (K : ℝ) * f (K + 1) u) := by
    rw [wfCapExpectation_of_le]
    change F (some n) t - (∑ j, R.semigroup t (some n) j * F j 0) = _
    rw [hv, add_sub_cancel_left]
    simp [G, mul_ite]
  let C := Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K *
    (b * (K : ℝ) * B)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbound 0 0 le_rfl)
  have hIbound (u) (hu : u ∈ uIcc (0 : ℝ) t) :
      ‖R.semigroup (t - u) (some n) top * (b * (K : ℝ) * f (K + 1) u)‖ ≤ C := by
    rw [uIcc_of_le ht] at hu
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    have hP0 := R.semigroup_nonneg htu (some n) top
    have hP := wfTruncatedDualChain_top_entry_le b a d hb ha hd K n htu
    have he : Real.exp ((b + 1 / 4) ^ 2 * (t - u)) ≤ Real.exp ((b + 1 / 4) ^ 2 * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self t hu.1) (sq_nonneg _))
    have hP' : R.semigroup (t - u) (some n) top ≤
        Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n.val / (2 : ℝ) ^ K :=
      hP.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0, abs_mul,
      abs_of_nonneg (mul_nonneg hb (Nat.cast_nonneg K))]
    calc
      _ ≤ R.semigroup (t - u) (some n) top * (b * (K : ℝ) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hbound (K + 1) u hu.1) (by positivity)) hP0
      _ ≤ C := mul_le_mul_of_nonneg_right hP' (by positivity)
  rw [heq]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := C) (fun u hu => hIbound u (uIoc_subset_uIcc hu))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hI
  refine hI.trans_eq ?_
  dsimp only [C]
  ring

end Rhone.Diffusion
