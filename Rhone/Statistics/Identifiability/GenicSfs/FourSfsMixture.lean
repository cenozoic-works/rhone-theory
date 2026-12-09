/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsThreshold

/-! # Exact neutral-epoch matching of finite genic spectrum mixtures -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped Interval NNReal

noncomputable def genicPrfMixtureBin {ι : Type*} [Fintype ι]
    (w s : ι → ℝ) (i : ℕ) : ℝ :=
  ∑ j, w j * genicPrfBin (s j) 4 i

/-- Source: wakeley2009, sec. 3.2. -/
def FourSampleEpochSfsMatch (p₁ p₂ p₃ : ℝ) : Prop :=
  ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
    (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = p₁ ∧
    (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = p₂ ∧
    (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = p₃

private theorem fourSampleEpochSfsMatch_iff_clock_coordinates (p₁ p₂ p₃ : ℝ) :
    FourSampleEpochSfsMatch p₁ p₂ p₃ ↔
      let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
      let B := (p₁ - p₃) / 2
      let C := (p₁ + p₃) / 2 - p₂
      0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2 := by
  rw [FourSampleEpochSfsMatch, exists_positive_epoch_four_sfs_iff]
  dsimp only
  generalize (p₁ + p₃) / 2 + 2 / 3 * p₂ = A
  generalize (p₁ - p₃) / 2 = B
  generalize (p₁ + p₃) / 2 - p₂ = C
  have hform (q : ℝ) (hA : 0 < A) (hq : 0 < q) (hC : 0 < C) (hBq : B = A * q ^ 2) :
      A * q ^ 5 < C ↔ B ^ 5 < A ^ 3 * C ^ 2 := by
    rw [hBq, ← sq_lt_sq₀ (by positivity : 0 ≤ A * q ^ 5) hC.le]
    rw [show (A * q ^ 2) ^ 5 = A ^ 3 * (A * q ^ 5) ^ 2 by ring,
      mul_lt_mul_iff_of_pos_left (pow_pos hA 3)]
  constructor
  · rintro ⟨hA, q, hq, hq1, hBq, hCq, hCB⟩
    have hC := (by positivity : 0 < A * q ^ 5).trans hCq
    have hB : B < A := by
      rw [hBq]
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (pow_lt_one₀ hq.le hq1 (show (2 : ℕ) ≠ 0 by decide)) hA
    exact ⟨hC, hCB, hB, (hform q hA hq hC hBq).mp hCq⟩
  · rintro ⟨hC, hCB, hBA, hpoly⟩
    have hB := hC.trans hCB
    have hA := hB.trans hBA
    let q := Real.sqrt (B / A)
    have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hB hA)
    have hq1 : q < 1 := by
      simpa [q] using Real.sqrt_lt_sqrt (div_pos hB hA).le ((div_lt_one hA).mpr hBA)
    have hBq : B = A * q ^ 2 := by
      dsimp [q]
      rw [Real.sq_sqrt (div_pos hB hA).le]
      field_simp
    exact ⟨hA, q, hq, hq1, hBq, (hform q hA hq hC hBq).mpr hpoly, hCB⟩

private theorem genicPrf_four_positive_bins_for_positive_exponent (s : ℝ) (hs : 0 < s) :
    0 < genicPrfBin s 4 2 ∧ 0 < genicPrfBin s 4 3 ∧ genicPrfBin s 4 3 < genicPrfBin s 4 1 := by
  let D := 1 - Real.exp (-s)
  let W (x : ℝ) := (1 - Real.exp (-s * (1 - x))) / D
  have hD : 0 < D := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have hW : StrictAnti W := by
    intro x y hxy
    unfold W
    exact (div_lt_div_iff_of_pos_right hD).mpr
      (sub_lt_sub_left (Real.exp_lt_exp.mpr (by nlinarith)) _)
  have hW0 : W 1 = 0 := by simp [W]
  have hWn {x : ℝ} (hx : x ≤ 1) : 0 ≤ W x := hW0 ▸ hW.antitone hx
  have hWp {x : ℝ} (hx : x < 1) : 0 < W x := hW0 ▸ hW hx
  have h₂ : genicPrfBin s 4 2 = ∫ x in (0 : ℝ)..1, 6 * x * (1 - x) * W x := by
    unfold genicPrfBin
    norm_num [hs.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [W, D, neg_mul, mul_assoc]
  have h₁ : genicPrfBin s 4 1 = ∫ x in (0 : ℝ)..1, 4 * (1 - x) ^ 2 * W x := by
    unfold genicPrfBin
    norm_num [hs.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [W, D, neg_mul, mul_assoc]
  have h₃ : genicPrfBin s 4 3 = ∫ x in (0 : ℝ)..1, 4 * x ^ 2 * W x := by
    unfold genicPrfBin
    norm_num [hs.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [W, D, neg_mul, mul_assoc]
  rw [h₁, h₂, h₃]
  refine ⟨?_, ?_, ?_⟩
  · apply intervalIntegral.integral_pos (by norm_num)
    · apply Continuous.continuousOn
      dsimp [W]
      fun_prop
    · intro x hx
      have := hWn hx.2
      have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have := hx.1.le
      positivity
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have := hWp (by norm_num : (1 / 2 : ℝ) < 1)
      positivity
  · apply intervalIntegral.integral_pos (by norm_num)
    · apply Continuous.continuousOn
      dsimp [W]
      fun_prop
    · intro x hx
      have := hWn hx.2
      positivity
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have := hWp (by norm_num : (1 / 2 : ℝ) < 1)
      positivity
  · apply sub_pos.mp
    rw [← intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; dsimp [W]; fun_prop)
      (by apply Continuous.intervalIntegrable; dsimp [W]; fun_prop)]
    have hdiff (x : ℝ) : 4 * (1 - x) ^ 2 * W x - 4 * x ^ 2 * W x =
        4 * (1 - 2 * x) * (W x - W (1 / 2)) + 4 * W (1 / 2) * (1 - 2 * x) := by ring
    simp_rw [hdiff]
    rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; dsimp [W]; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have hzero : (∫ x in (0 : ℝ)..1, 4 * W (1 / 2) * (1 - 2 * x)) = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (intervalIntegrable_const (c := (1 : ℝ)))
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num
    rw [hzero, add_zero]
    apply intervalIntegral.integral_pos (by norm_num)
    · apply Continuous.continuousOn
      dsimp [W]
      fun_prop
    · intro x _
      by_cases hx : x ≤ 1 / 2
      · have h₁ : 0 ≤ 1 - 2 * x := by linarith
        have h₂ := sub_nonneg.mpr (hW.antitone hx)
        positivity
      · have hx' : 1 / 2 ≤ x := le_of_lt (lt_of_not_ge hx)
        apply mul_nonneg_of_nonpos_of_nonpos
        · linarith
        · exact sub_nonpos.mpr (hW.antitone hx')
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      have h : 0 < W 0 - W (1 / 2) := sub_pos.mpr (hW (by norm_num))
      simpa using mul_pos (by norm_num : (0 : ℝ) < 4) h

private theorem genicFour_components_strict_except_upper (s : ℝ) :
    let p₁ := genicPrfBin s 4 1
    let p₂ := genicPrfBin s 4 2
    let p₃ := genicPrfBin s 4 3
    let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
    let B := (p₁ - p₃) / 2
    let C := (p₁ + p₃) / 2 - p₂
    0 < B ∧ B < A ∧ 0 < C ∧ B ^ 5 < A ^ 3 * C ^ 2 := by
  obtain ⟨r, hr, _, heq, hbelow, habove⟩ := genicPrf_four_upper_face_crossing
  have hr0 := (by norm_num : (0 : ℝ) < 743381 / 100000).trans hr
  let p₁ := genicPrfBin s 4 1
  let p₂ := genicPrfBin s 4 2
  let p₃ := genicPrfBin s 4 3
  let A := (p₁ + p₃) / 2 + 2 / 3 * p₂
  let B := (p₁ - p₃) / 2
  let C := (p₁ + p₃) / 2 - p₂
  change 0 < B ∧ B < A ∧ 0 < C ∧ B ^ 5 < A ^ 3 * C ^ 2
  by_cases hs : s < r
  · have hm : FourSampleEpochSfsMatch p₁ p₂ p₃ := by
      by_cases hz : 0 < s
      · exact (genicPrf_four_positive_epoch_iff_upper_face s hz).mpr (hbelow s hz hs)
      · obtain ⟨c, hc, _, h⟩ := genicPrf_four_epoch_threshold
        have hc0 := (by norm_num : (0 : ℝ) < 743381 / 100000).trans hc
        exact (h s).mpr ((le_of_not_gt hz).trans_lt hc0)
    obtain ⟨hC, hCB, hBA, hp⟩ := (fourSampleEpochSfsMatch_iff_clock_coordinates p₁ p₂ p₃).mp hm
    exact ⟨hC.trans hCB, hBA, hC, hp⟩
  · have hs0 : 0 < s := hr0.trans_le (le_of_not_gt hs)
    obtain ⟨hp₂, hp₃, hp₁⟩ := genicPrf_four_positive_bins_for_positive_exponent s hs0
    change 0 < p₂ at hp₂
    change 0 < p₃ at hp₃
    change p₃ < p₁ at hp₁
    have h23 : p₂ ≤ p₃ := by
      rcases (le_of_not_gt hs).eq_or_lt with rfl | h
      · exact heq.le
      · exact (habove s h).le
    have hB : 0 < B := by dsimp only [B]; linarith
    have hBA : B < A := by dsimp only [B, A]; linarith
    have hBC : B ≤ C := by dsimp only [B, C]; linarith
    have hC := hB.trans_le hBC
    have hA := hB.trans hBA
    refine ⟨hB, hBA, hC, ?_⟩
    calc
      B ^ 5 = B ^ 3 * B ^ 2 := by ring
      _ < A ^ 3 * B ^ 2 := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hBA hB.le (by decide)) (pow_pos hB 2)
      _ ≤ A ^ 3 * C ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB.le hBC 2) (pow_nonneg hA.le 3)

private theorem mixture_moment_tangent {A B C q : ℝ}
    (hB : 0 < B) (hBA : B < A) (hC : 0 < C) (hpol : B ^ 5 < A ^ 3 * C ^ 2)
    (hq : 0 ≤ q) : 0 < 2 * C - 5 * q ^ 3 * B + 3 * q ^ 5 * A := by
  have hA := hB.trans hBA
  let z := Real.sqrt (B / A)
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hB hA)
  have hBz : B = A * z ^ 2 := by
    dsimp [z]
    rw [Real.sq_sqrt (div_pos hB hA).le]
    field_simp
  have hCz : A * z ^ 5 < C := by
    apply (sq_lt_sq₀ (by positivity) hC.le).mp
    apply (mul_lt_mul_iff_of_pos_left (pow_pos hA 3)).mp
    convert hpol using 1
    rw [hBz]
    ring
  have h :
      2 * C - 5 * q ^ 3 * B + 3 * q ^ 5 * A =
        2 * (C - A * z ^ 5) +
        A * (z - q) ^ 2 * (2 * z ^ 3 + 4 * q * z ^ 2 + 6 * q ^ 2 * z + 3 * q ^ 3) := by
    rw [hBz]
    ring
  rw [h]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sub_pos.mpr hCz)) (by positivity)

private theorem weighted_sum_pos {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∃ j, 0 < w j) (hf : ∀ j, 0 < f j) :
    0 < ∑ j, w j * f j := by
  obtain ⟨j, hj⟩ := hw'
  exact sum_pos' (fun k _ => mul_nonneg (hw k) (hf k).le)
    ⟨j, mem_univ j, mul_pos hj (hf j)⟩

private theorem mixture_partial_cone {ι : Type*} [Fintype ι] {w A B C : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw' : ∃ j, 0 < w j)
    (h : ∀ j, 0 < B j ∧ B j < A j ∧ 0 < C j ∧ B j ^ 5 < A j ^ 3 * C j ^ 2) :
    let a := ∑ j, w j * A j
    let b := ∑ j, w j * B j
    let c := ∑ j, w j * C j
    0 < b ∧ b < a ∧ 0 < c ∧ b ^ 5 < a ^ 3 * c ^ 2 := by
  let a := ∑ j, w j * A j
  let b := ∑ j, w j * B j
  let c := ∑ j, w j * C j
  have hb : 0 < b := weighted_sum_pos hw hw' fun j => (h j).1
  have hba : b < a := by
    have hp := weighted_sum_pos hw hw' fun j => sub_pos.mpr (h j).2.1
    simp_rw [mul_sub, sum_sub_distrib] at hp
    exact sub_pos.mp hp
  have hc : 0 < c := weighted_sum_pos hw hw' fun j => (h j).2.2.1
  have ha := hb.trans hba
  let q := Real.sqrt (b / a)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hbq : b = a * q ^ 2 := by
    dsimp [q]
    rw [Real.sq_sqrt (div_pos hb ha).le]
    field_simp
  have hsum := weighted_sum_pos hw hw' fun j => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h j
    exact mixture_moment_tangent h₁ h₂ h₃ h₄ hq
  have heq :
      ∑ j, w j * (2 * C j - 5 * q ^ 3 * B j + 3 * q ^ 5 * A j) =
        2 * c - 5 * q ^ 3 * b + 3 * q ^ 5 * a := by
    have hi (j : ι) :
        w j * (2 * C j - 5 * q ^ 3 * B j + 3 * q ^ 5 * A j) =
          2 * (w j * C j) - (5 * q ^ 3) * (w j * B j) + (3 * q ^ 5) * (w j * A j) := by ring
    simp_rw [hi, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  rw [heq, hbq] at hsum
  have hcq : a * q ^ 5 < c := by linarith
  refine ⟨hb, hba, hc, ?_⟩
  change b ^ 5 < a ^ 3 * c ^ 2
  rw [hbq, show (a * q ^ 2) ^ 5 = a ^ 3 * (a * q ^ 5) ^ 2 by ring]
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by positivity) hc.le).mpr hcq) (pow_pos ha _)

theorem genicPrf_four_mixture_matches_iff {ι : Type*} [Fintype ι] (w s : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw' : ∃ j, 0 < w j) :
    FourSampleEpochSfsMatch (genicPrfMixtureBin w s 1) (genicPrfMixtureBin w s 2)
      (genicPrfMixtureBin w s 3) ↔
    ∑ j, w j * genicPrfBin (s j) 4 3 < ∑ j, w j * genicPrfBin (s j) 4 2 := by
  let p₁ := genicPrfMixtureBin w s 1
  let p₂ := genicPrfMixtureBin w s 2
  let p₃ := genicPrfMixtureBin w s 3
  let A (j : ι) := (genicPrfBin (s j) 4 1 + genicPrfBin (s j) 4 3) / 2 +
    (2 / 3) * genicPrfBin (s j) 4 2
  let B (j : ι) := (genicPrfBin (s j) 4 1 - genicPrfBin (s j) 4 3) / 2
  let C (j : ι) := (genicPrfBin (s j) 4 1 + genicPrfBin (s j) 4 3) / 2 - genicPrfBin (s j) 4 2
  let a := (p₁ + p₃) / 2 + (2 / 3) * p₂
  let b := (p₁ - p₃) / 2
  let c := (p₁ + p₃) / 2 - p₂
  have ha_sum : a = ∑ j, w j * A j := by
    dsimp only [a, p₁, p₂, p₃, genicPrfMixtureBin, A]
    rw [← sum_add_distrib, sum_div, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hb_sum : b = ∑ j, w j * B j := by
    dsimp only [b, p₁, p₃, genicPrfMixtureBin, B]
    rw [← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro j _
    ring
  have hc_sum : c = ∑ j, w j * C j := by
    dsimp only [c, p₁, p₂, p₃, genicPrfMixtureBin, C]
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hcone : 0 < b ∧ b < a ∧ 0 < c ∧ b ^ 5 < a ^ 3 * c ^ 2 := by
    rw [ha_sum, hb_sum, hc_sum]
    exact mixture_partial_cone hw hw' fun j => genicFour_components_strict_except_upper (s j)
  change FourSampleEpochSfsMatch p₁ p₂ p₃ ↔ p₃ < p₂
  rw [fourSampleEpochSfsMatch_iff_clock_coordinates]
  change (0 < c ∧ c < b ∧ b < a ∧ b ^ 5 < a ^ 3 * c ^ 2) ↔ p₃ < p₂
  have hplane : c < b ↔ p₃ < p₂ := by
    change (p₁ + p₃) / 2 - p₂ < (p₁ - p₃) / 2 ↔ _
    constructor <;> intro h <;> linarith
  exact ⟨fun h => hplane.mp h.2.1, fun h => ⟨hcone.2.2.1, hplane.mpr h,
    hcone.2.1, hcone.2.2.2⟩⟩

theorem genicPrf_four_mixture_threshold_sides :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ {ι : Type*} [Fintype ι] (w s : ι → ℝ), (∀ j, 0 ≤ w j) → (∃ j, 0 < w j) →
        ((∀ j, 0 < w j → s j < c) →
          FourSampleEpochSfsMatch (genicPrfMixtureBin w s 1) (genicPrfMixtureBin w s 2)
            (genicPrfMixtureBin w s 3)) ∧
        ((∀ j, 0 < w j → c ≤ s j) →
          ¬ FourSampleEpochSfsMatch (genicPrfMixtureBin w s 1) (genicPrfMixtureBin w s 2)
            (genicPrfMixtureBin w s 3)) := by
  obtain ⟨c, hc₁, hc₂, heq, hbelow, habove⟩ := genicPrf_four_upper_face_crossing
  refine ⟨c, hc₁, hc₂, fun {ι} [Fintype ι] w s hw hw' => ?_⟩
  have hlow (a : ℝ) (ha : a < c) : genicPrfBin a 4 3 < genicPrfBin a 4 2 := by
    by_cases hap : 0 < a
    · exact hbelow a hap ha
    · obtain ⟨r, hr, _, hm⟩ := genicPrf_four_epoch_threshold
      have hr0 := (by norm_num : (0 : ℝ) < 743381 / 100000).trans hr
      have h := (genicPrf_four_positive_epoch_overlap_iff a).mp
        ((hm a).mpr ((le_of_not_gt hap).trans_lt hr0))
      have h' := h.2.1
      linarith
  have hhigh (a : ℝ) (ha : c ≤ a) : genicPrfBin a 4 2 ≤ genicPrfBin a 4 3 := by
    rcases ha.eq_or_lt with rfl | h
    · exact heq.le
    · exact (habove a h).le
  constructor
  · intro h
    apply (genicPrf_four_mixture_matches_iff w s hw hw').mpr
    apply sub_pos.mp
    simp only [← sum_sub_distrib, ← mul_sub]
    apply sum_pos'
    · intro j _
      by_cases hpos : 0 < w j
      · exact mul_nonneg (hw j) (sub_nonneg.mpr (hlow (s j) (h j hpos)).le)
      · have hj : w j = 0 := le_antisymm (le_of_not_gt hpos) (hw j)
        simp only [hj, zero_mul, le_refl]
    · obtain ⟨j, hj⟩ := hw'
      exact ⟨j, mem_univ j, mul_pos hj (sub_pos.mpr (hlow (s j) (h j hj)))⟩
  · intro h hm
    have hbad := (genicPrf_four_mixture_matches_iff w s hw hw').mp hm
    apply not_lt_of_ge _ hbad
    apply sum_le_sum
    intro j _
    by_cases hpos : 0 < w j
    · exact mul_le_mul_of_nonneg_left (hhigh (s j) (h j hpos)) (hw j)
    · have hj : w j = 0 := le_antisymm (le_of_not_gt hpos) (hw j)
      simp only [hj, zero_mul, le_refl]

theorem genicPrf_four_two_component_mix_iff
    (a b weight : ℝ) (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1)
    (ha : genicPrfBin a 4 3 < genicPrfBin a 4 2)
    (hb : genicPrfBin b 4 2 < genicPrfBin b 4 3) :
    let p (i : ℕ) := weight * genicPrfBin a 4 i + (1 - weight) * genicPrfBin b 4 i
    let d₁ := genicPrfBin a 4 2 - genicPrfBin a 4 3
    let d₂ := genicPrfBin b 4 3 - genicPrfBin b 4 2
    FourSampleEpochSfsMatch (p 1) (p 2) (p 3) ↔ d₂ / (d₁ + d₂) < weight := by
  let w : Fin 2 → ℝ := ![weight, 1 - weight]
  let s : Fin 2 → ℝ := ![a, b]
  have hw (j : Fin 2) : 0 ≤ w j := by
    fin_cases j
    · exact hw₀
    · exact sub_nonneg.mpr hw₁
  have hw' : ∃ j, 0 < w j := by
    by_cases hp : 0 < weight
    · exact ⟨0, hp⟩
    · exact ⟨1, by change 0 < 1 - weight; linarith⟩
  have h := genicPrf_four_mixture_matches_iff w s hw hw'
  simp only [genicPrfMixtureBin, Fin.sum_univ_two, w, s,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  dsimp only
  rw [h, div_lt_iff₀ (add_pos (sub_pos.mpr ha) (sub_pos.mpr hb))]
  constructor <;> intro hh <;> linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_folded_bin_bounds (s : ℝ) :
    0 < genicPrfBin s 4 2 ∧ 2 * genicPrfBin s 4 2 < genicPrfBin s 4 1 + genicPrfBin s 4 3 := by
  have hC := (genicFour_components_strict_except_upper s).2.2.1
  change 0 < (genicPrfBin s 4 1 + genicPrfBin s 4 3) / 2 - genicPrfBin s 4 2 at hC
  refine ⟨?_, by linarith⟩
  by_cases hs : 0 < s
  · exact (genicPrf_four_positive_bins_for_positive_exponent s hs).1
  · obtain ⟨c, hc, _, hmatching⟩ := genicPrf_four_epoch_threshold
    have hc0 := (by norm_num : (0 : ℝ) < 743381 / 100000).trans hc
    have h := (genicPrf_four_positive_epoch_overlap_iff s).mp
      ((hmatching s).mpr ((le_of_not_gt hs).trans_lt hc0))
    have hCA := h.2.1.trans h.2.2.1
    change (genicPrfBin s 4 1 + genicPrfBin s 4 3) / 2 - genicPrfBin s 4 2 <
      (genicPrfBin s 4 1 + genicPrfBin s 4 3) / 2 + 2 / 3 * genicPrfBin s 4 2 at hCA
    linarith

theorem genicPrf_four_mixture_folded_bin_bounds {ι : Type*} [Fintype ι] (w s : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw' : ∃ j, 0 < w j) :
    0 < genicPrfMixtureBin w s 2 ∧
      2 * genicPrfMixtureBin w s 2 < genicPrfMixtureBin w s 1 + genicPrfMixtureBin w s 3 := by
  refine ⟨weighted_sum_pos hw hw' fun j => (genicPrf_four_folded_bin_bounds (s j)).1, ?_⟩
  have h := weighted_sum_pos hw hw' fun j =>
    sub_pos.mpr (genicPrf_four_folded_bin_bounds (s j)).2
  simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_left_comm (w _), ← mul_sum] at h
  exact sub_pos.mp h

end Rhone.Statistics.Identifiability
