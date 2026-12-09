/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationChain

/-!
# The classical Wright–Fisher chain with selection followed by mutation

Source: lucon2009_selection, Definitions 1.2–1.3, eq. (1)–(2), pp. 1–2. -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MarkovChain

noncomputable def wfClassicalSMProb (s theta1 theta2 : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ theta1 ∧ 0 ≤ theta2 ∧ 2 * wfSMBound s theta1 theta2 + 1 ≤ (N : ℝ)
  then (x * (1 + s / N) * (1 - theta2 / (2 * N)) +
    (1 - x) * theta1 / (2 * N)) / (1 + s * x / N)
  else x

noncomputable def wfClassicalSMKernel (s theta1 theta2 : ℝ) (N : ℕ) : CountKernel N :=
  fun i j => binomRow N (wfClassicalSMProb s theta1 theta2 N (((i : ℕ) : ℝ) / N)) j

theorem wfClassicalSMProb_mem_Icc (s theta1 theta2 : ℝ) (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wfClassicalSMProb s theta1 theta2 N x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold wfClassicalSMProb
  split_ifs with h
  · rcases h with ⟨htheta1, htheta2, hN⟩
    let B := wfSMBound s theta1 theta2
    have hB : 0 ≤ B := wfSMBound_nonneg s theta1 theta2
    have hBe : B = |s| + (theta1 + theta2) / 2 := by
      simp only [B, wfSMBound, abs_of_nonneg htheta1, abs_of_nonneg htheta2]
    have hsB : |s| ≤ B := by rw [hBe]; linarith
    have htheta1B : theta1 ≤ 2 * B := by rw [hBe]; linarith [abs_nonneg s]
    have htheta2B : theta2 ≤ 2 * B := by rw [hBe]; linarith [abs_nonneg s]
    have hBN : 2 * B + 1 ≤ (N : ℝ) := hN
    have hNp : (0 : ℝ) < N := by linarith
    have hS : |s / (N : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hNp]
      apply (div_le_iff₀ hNp).2
      linarith
    have ha : (1 / 2 : ℝ) ≤ 1 + s / N := by linarith [neg_abs_le (s / (N : ℝ))]
    have hx0 : 0 ≤ x := hx.1
    have hxc : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hSX : |s * x / (N : ℝ)| ≤ 1 / 2 := by
      rw [show s * x / (N : ℝ) = (s / N) * x by ring, abs_mul, abs_of_nonneg hx0]
      calc |s / (N : ℝ)| * x ≤ (1 / 2) * 1 :=
            mul_le_mul hS hx.2 hx0 (by norm_num)
           _ = 1 / 2 := by ring
    have hD : (1 / 2 : ℝ) ≤ 1 + s * x / N := by
      linarith [neg_abs_le (s * x / (N : ℝ))]
    have hDp : 0 < 1 + s * x / (N : ℝ) := by linarith
    have hu : theta1 / (2 * (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < 2 * N)).2 ?_⟩
      linarith
    have hv : theta2 / (2 * (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < 2 * N)).2 ?_⟩
      linarith
    have hu0 := hu.1
    have hv0 := hv.1
    have huc : 0 ≤ 1 - theta1 / (2 * (N : ℝ)) := sub_nonneg.mpr hu.2
    have hvc : 0 ≤ 1 - theta2 / (2 * (N : ℝ)) := sub_nonneg.mpr hv.2
    have ha0 : 0 ≤ 1 + s / (N : ℝ) := by linarith
    refine ⟨div_nonneg (by positivity) hDp.le, (div_le_one hDp).2 ?_⟩
    have hcomp :
        (1 + s * x / (N : ℝ)) -
          (x * (1 + s / N) * (1 - theta2 / (2 * N)) +
            (1 - x) * theta1 / (2 * N)) =
        x * (1 + s / N) * (theta2 / (2 * N)) +
          (1 - x) * (1 - theta1 / (2 * N)) := by ring
    have hnonneg : 0 ≤ (1 + s * x / (N : ℝ)) -
        (x * (1 + s / N) * (1 - theta2 / (2 * N)) +
          (1 - x) * theta1 / (2 * N)) := by
      rw [hcomp]
      positivity
    exact sub_nonneg.mp hnonneg
  · exact hx

theorem wfClassicalSMProb_eventually_eq (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      wfClassicalSMProb s theta1 theta2 N x =
        (x * (1 + s / N) * (1 - theta2 / (2 * N)) +
          (1 - x) * theta1 / (2 * N)) / (1 + s * x / N) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 * wfSMBound s theta1 theta2 + 1)] with N hN x
  simp [wfClassicalSMProb, htheta1, htheta2, hN]

theorem wfClassicalSMProb_drift_error_le
    (s : ℝ) {theta1 theta2 x : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 2 * wfSMBound s theta1 theta2 + 1 ≤ (N : ℝ)) :
    |(N : ℝ) * (wfClassicalSMProb s theta1 theta2 N x - x) -
        wfSMDrift s theta1 theta2 x| ≤ 4 * wfSMBound s theta1 theta2 ^ 2 / N := by
  let B := wfSMBound s theta1 theta2
  let b := wfSMDrift s theta1 theta2 x
  let D := 1 + s * x / (N : ℝ)
  have hB : 0 ≤ B := wfSMBound_nonneg s theta1 theta2
  have hBe : B = |s| + (theta1 + theta2) / 2 := by
    simp only [B, wfSMBound, abs_of_nonneg htheta1, abs_of_nonneg htheta2]
  have hsB : |s| ≤ B := by rw [hBe]; linarith
  have htheta2B : theta2 / 2 ≤ B := by rw [hBe]; linarith [abs_nonneg s]
  have hBN : 2 * B + 1 ≤ (N : ℝ) := hN
  have hNp : (0 : ℝ) < N := by linarith
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have hSX : |s * x| ≤ B := by
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg s)).trans (by simpa using hsB)
  have hSXd : |s * x / (N : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hNp]
    apply (div_le_iff₀ hNp).2
    linarith
  have hD : (1 / 2 : ℝ) ≤ D := by
    dsimp only [D]
    linarith [neg_abs_le (s * x / (N : ℝ))]
  have hDp : 0 < D := by linarith
  have hD0 : 1 + s * x / (N : ℝ) ≠ 0 := ne_of_gt hDp
  have hb : |b| ≤ B := abs_wfSMDrift_le s theta1 theta2 hx
  have ht : |theta2 / 2| ≤ B := by
    rw [abs_of_nonneg (div_nonneg htheta2 (by norm_num))]
    exact htheta2B
  have hbt : |b + theta2 / 2| ≤ 2 * B := by
    have h := (abs_add_le b (theta2 / 2)).trans (add_le_add hb ht)
    linarith
  have hsum0 : x * s + (N : ℝ) ≠ 0 := by
    have hp : 0 < (N : ℝ) * D := mul_pos hNp hDp
    have hi : (N : ℝ) * D = x * s + N := by
      dsimp only [D]
      field_simp [hN0]
      ring
    rw [hi] at hp
    exact hp.ne'
  have he : (N : ℝ) * (wfClassicalSMProb s theta1 theta2 N x - x) - b =
      -(s * x * (b + theta2 / 2)) / ((N : ℝ) * D) := by
    have hguard : 0 ≤ theta1 ∧ 0 ≤ theta2 ∧
        2 * wfSMBound s theta1 theta2 + 1 ≤ (N : ℝ) := ⟨htheta1, htheta2, hN⟩
    simp only [wfClassicalSMProb, ite_eq_left hguard]
    dsimp only [b, D]
    unfold wfSMDrift
    field_simp [hN0, hD0]
    ring_nf
    field_simp [hsum0]
    ring
  change |(N : ℝ) * (wfClassicalSMProb s theta1 theta2 N x - x) - b| ≤ 4 * B ^ 2 / N
  rw [he, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hNp hDp)]
  have hprod : |s * x| * |b + theta2 / 2| ≤ B * (2 * B) :=
    mul_le_mul hSX hbt (abs_nonneg _) hB
  calc |s * x| * |b + theta2 / 2| / ((N : ℝ) * D) ≤
        B * (2 * B) / ((N : ℝ) * D) :=
          div_le_div_of_nonneg_right hprod (mul_pos hNp hDp).le
       _ ≤ B * (2 * B) / ((N : ℝ) * (1 / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hD hNp.le)
       _ = 4 * B ^ 2 / N := by field_simp; ring

theorem wfClassicalSMProb_shift_eventually
    (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |wfClassicalSMProb s theta1 theta2 N x - x| ≤
        (3 * wfSMBound s theta1 theta2) / N := by
  let B := wfSMBound s theta1 theta2
  have hB : 0 ≤ B := wfSMBound_nonneg s theta1 theta2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * B + 1)]
    with N hN x hx
  have hNp : (0 : ℝ) < N := by linarith
  have he := wfClassicalSMProb_drift_error_le s htheta1 htheta2 hx hN
  have hb := abs_wfSMDrift_le s theta1 theta2 hx
  let δ := wfClassicalSMProb s theta1 theta2 N x - x
  let b := wfSMDrift s theta1 theta2 x
  have htri : |(N : ℝ) * δ| ≤ 4 * B ^ 2 / N + B := by
    calc |(N : ℝ) * δ| = |((N : ℝ) * δ - b) + b| := by congr 1; ring
         _ ≤ |(N : ℝ) * δ - b| + |b| := abs_add_le _ _
         _ ≤ 4 * B ^ 2 / N + B := add_le_add he hb
  have herror : 4 * B ^ 2 / (N : ℝ) ≤ 2 * B := by
    apply (div_le_iff₀ hNp).2
    nlinarith [mul_nonneg hB (show 0 ≤ (N : ℝ) - 2 * B by linarith)]
  have hend : |(N : ℝ) * δ| ≤ 3 * B := htri.trans (by linarith)
  apply (le_div_iff₀ hNp).2
  simpa only [abs_mul, abs_of_pos hNp, mul_comm] using hend

theorem wfClassicalSMKernel_isStochastic (s theta1 theta2 : ℝ) (N : ℕ) :
    (wfClassicalSMKernel s theta1 theta2 N).IsStochastic := by
  have hf (i : Fin (N + 1)) : (((i : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact freq_mem_Icc hN i
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · exact binomRow_nonneg (wfClassicalSMProb_mem_Icc s theta1 theta2 N (hf i)).1
      (wfClassicalSMProb_mem_Icc s theta1 theta2 N (hf i)).2 j
  · unfold wfClassicalSMKernel
    rw [Fin.sum_univ_eq_sum_range, sum_binomRow]

noncomputable def wfClassicalSMChain (s theta1 theta2 : ℝ) (N : ℕ) :
    FinChain (Fin (N + 1)) :=
  (wfClassicalSMKernel s theta1 theta2 N).toFinChain
    (wfClassicalSMKernel_isStochastic s theta1 theta2 N)

end Rhone.Diffusion
