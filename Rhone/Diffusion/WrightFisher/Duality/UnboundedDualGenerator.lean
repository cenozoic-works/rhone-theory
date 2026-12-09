/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualSemigroup

/-! # The initial derivative of the conservative countable moment semigroup -/

@[expose] public section

namespace Rhone.Diffusion

open Set Filter Topology Rhone.MarkovChain

theorem eventually_wfTruncatedDualChain_overflow_lt
    (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (n : ℕ) {T ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ i : Fin (K + 1), i.val = n → ∀ t ∈ Icc 0 T,
      (wfTruncatedDualChain b a 0 hb ha le_rfl K).semigroup t (some i) none < ε := by
  let C : ℝ := b * max T 0 * Real.exp ((b + 1 / 4) ^ 2 * max T 0) * (2 : ℝ) ^ n
  have hlim : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  filter_upwards [hlim.eventually_lt_const hε] with K hK i hi t ht
  have h := wfTruncatedDualChain_overflow_bound b a hb ha K i ht.1
  have ht' : t ≤ max T 0 := ht.2.trans (le_max_left _ _)
  have he : Real.exp ((b + 1 / 4) ^ 2 * t) ≤
      Real.exp ((b + 1 / 4) ^ 2 * max T 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
  rw [hi] at h
  refine h.trans_lt (_root_.lt_of_le_of_lt ?_ hK)
  calc
    _ ≤ b * (K : ℝ) * max T 0 * Real.exp ((b + 1 / 4) ^ 2 * max T 0) *
        (2 : ℝ) ^ n / (2 : ℝ) ^ K := by gcongr
    _ = _ := by
      dsimp only [C]
      simp only [div_eq_mul_inv, ← inv_pow]
      ring

theorem hasDerivWithinAt_wfUnboundedExpectation_zero (b a : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ m, |v m| ≤ B) (n : ℕ) :
    HasDerivWithinAt (wfUnboundedExpectation b a 0 hb ha le_rfl v n)
      ((wfMomentRate n + (n : ℝ) * a / 2) * (v (n - 1) - v n) +
        b * (n : ℝ) * (v (n + 1) - v n)) (Ici 0) 0 := by
  let f := wfUnboundedExpectation b a 0 hb ha le_rfl v n
  let g (K : ℕ) := wfCapExpectation b a 0 hb ha le_rfl K v n
  let D := (wfMomentRate n + (n : ℝ) * a / 2) * (v (n - 1) - v n) +
    b * (n : ℝ) * (v (n + 1) - v n)
  change HasDerivWithinAt f D (Ici 0) 0
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := B * b * Real.exp ((b + 1 / 4) ^ 2) * (2 : ℝ) ^ n
  have hlim : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  obtain ⟨K, hK, hErr⟩ :=
    ((eventually_gt_atTop n).and (hlim.eventually_lt_const (half_pos hε))).exists
  have hCap (m : ℕ) (hm : m ≤ K) : wfCapExpectation b a 0 hb ha le_rfl K v m 0 = v m :=
    wfCapExpectation_zero_time b a 0 hb ha le_rfl K v hm
  have hD : HasDerivAt (g K) D 0 := by
    have h := hasDerivAt_wfCapExpectation b a 0 hb ha le_rfl K v hK 0
    simpa [hCap (n - 1) (by omega), hCap n hK.le, hCap (n + 1) (by omega), g, D] using h
  have hNear : Tendsto (slope (g K) 0) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp
      (hD.hasDerivWithinAt (s := Ici (0 : ℝ)))
    rwa [Ici_sdiff_left] at h
  have hOne' : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds zero_lt_one
  have hOne : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 := hOne'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hOne, self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hNear) (ε / 2) (half_pos hε)] with t ht₁ ht hG
  have ht₀ : 0 < t := ht
  have hf0 : f 0 = v n := wfUnboundedExpectation_zero_time b a hb ha v hB hv n
  have hg0 : g K 0 = v n := hCap n hK.le
  have hDiff : dist (slope f 0 t) (slope (g K) 0 t) < ε / 2 := by
    rw [Real.dist_eq, slope_def_field, slope_def_field, sub_zero, hf0, hg0,
      ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht₀]
    apply (div_lt_iff₀ ht₀).2
    have hA := abs_sub_wfUnboundedExpectation_cap_le b a hb ha K v hB hv
      ⟨n, by omega⟩ ht₀.le
    have hExp : Real.exp ((b + 1 / 4) ^ 2 * t) ≤ Real.exp ((b + 1 / 4) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) ht₁.le)
    have hBound : B * b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2 * t) *
        (2 : ℝ) ^ n / (2 : ℝ) ^ K ≤ t * (C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) := by
      calc
        _ ≤ B * b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2) *
            (2 : ℝ) ^ n / (2 : ℝ) ^ K := by gcongr
        _ = _ := by
          dsimp only [C]
          simp only [div_eq_mul_inv, ← inv_pow]
          ring
    exact hA.trans_lt (hBound.trans_lt (by
      rw [mul_comm (ε / 2) t]
      exact mul_lt_mul_of_pos_left hErr ht₀))
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end Rhone.Diffusion
