/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.FourSfsMixture

/-! # Exact positive neutral epoch matching for folded four-sample spectra -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent MeasureTheory
open scoped NNReal

/-- Source: wakeley2009, sec. 3.2. -/
def FourSampleFoldedEpochSfsMatch (u v : ℝ) : Prop :=
  ∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
    ((∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) +
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1)) = u ∧
    (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = v

private theorem integrable_piecewise_four_fold {K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) :
    IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K c a) t)) (Set.Ioi 0) := by
  simpa only [one_mul] using (integral_exp_neg_cumIntensity_piecewiseSize h
    (show (0 : ℝ) < 1 by norm_num)).1

private theorem exists_four_folded_clock_two_epochs {A C : ℝ} (hC : 0 < C) (hCA : C < A) :
    ∃ a c : ℕ → ℝ, IsEpochSchedule 1 c a ∧
      clockLaplace (piecewiseSize 1 c a) 1 = A ∧ clockLaplace (piecewiseSize 1 c a) 6 = C := by
  have hA : 0 < A := hC.trans hCA
  have hratio0 := div_pos hC hA
  have hratio1 := (div_lt_one hA).mpr hCA
  have hcont : Continuous (fun q : ℝ => q ^ 5) := continuous_id.pow 5
  have hmem : C / A ∈ Set.Icc ((0 : ℝ) ^ 5) ((1 : ℝ) ^ 5) := by
    simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0), one_pow] using ⟨hratio0.le, hratio1.le⟩
  obtain ⟨q, hq, hqratio⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn hmem
  have hq5 : q ^ 5 = C / A := hqratio
  have hq0 : 0 < q := by
    refine lt_of_le_of_ne hq.1 ?_
    intro he
    rw [← he] at hq5
    norm_num at hq5
    linarith
  have hq1 : q < 1 := by
    refine lt_of_le_of_ne hq.2 ?_
    intro he
    rw [he, one_pow] at hq5
    linarith
  let lo := q ^ 5 / 6
  let hi := (1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5) / 6
  have hlo : lo < C / A := by rw [← hq5]; dsimp [lo]; linarith [pow_pos hq0 5]
  have hhi : C / A < hi := by
    rw [← hq5]
    have h (i : ℕ) (h₅ : i ≤ 5) : q ^ 5 ≤ q ^ i :=
      pow_le_pow_of_le_one hq0.le hq1.le h₅
    have h₀ : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
    dsimp [hi]
    linarith [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  have hd := hlo.trans hhi
  let w := (C - A * lo) / (hi - lo)
  have hw : 0 < w := by
    apply div_pos _ (sub_pos.mpr hd)
    have h := (lt_div_iff₀ hA).mp hlo
    nlinarith
  have hwA : w < A := by
    apply (div_lt_iff₀ (sub_pos.mpr hd)).mpr
    have h := (div_lt_iff₀ hA).mp hhi
    linarith only [h]
  let x (e : ℕ) : ℝ := if e = 0 then 0 else -Real.log q
  let a (e : ℕ) : ℝ := if e = 0 then w / (1 - q) else (A - w) / q
  have hx₀ : x 0 = 0 := by simp [x]
  have hx₁ : x 1 = -Real.log q := by simp [x]
  have hx (e : ℕ) (he : e < 1) : x e < x (e + 1) := by
    obtain rfl : e = 0 := by omega
    rw [hx₀, zero_add, hx₁]
    exact neg_pos.mpr (Real.log_neg hq0 hq1)
  have ha (e : ℕ) (_ : e ≤ 1) : 0 < a e := by
    unfold a
    split_ifs
    · exact div_pos hw (sub_pos.mpr hq1)
    · exact div_pos (sub_pos.mpr hwA) hq0
  let c := gridChangePoint x a
  have hs : IsEpochSchedule 1 c a := isEpochSchedule_gridChangePoint hx ha
  have hclock (r : ℕ) (hr : 0 < r) :
      clockLaplace (piecewiseSize 1 c a) (r : ℝ) =
        (1 / (r : ℝ)) * (a 0 * (1 - q ^ r) + a 1 * q ^ r) := by
    have hrc : (0 : ℝ) < r := by exact_mod_cast hr
    have hgrid (e : ℕ) (he : e ≤ 1) : epochIntensity c a e = x e :=
      epochIntensity_gridChangePoint hx₀ ha he
    have htail : Real.exp (-((r : ℝ) * x 1)) = q ^ r := by
      rw [hx₁, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hq0]
    rw [clockLaplace_piecewiseSize hs hrc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [epochWeight_congr hgrid _ (e := 0) (by decide), epochWeight_congr hgrid _ (e := 1) le_rfl]
    simp only [epochWeight, zero_lt_one, ite_true, lt_irrefl, ite_false, hx₀, mul_zero, neg_zero,
      Real.exp_zero, htail]
  have ha₀ : a 0 * (1 - q) = w := by
    simp only [a, ite_true, div_mul_cancel₀ _ (sub_pos.mpr hq1).ne']
  have ha₁ : a 1 * q = A - w := by
    simp only [a, one_ne_zero, ite_false, div_mul_cancel₀ _ hq0.ne']
  have h₁ : clockLaplace (piecewiseSize 1 c a) 1 = A := by
    rw [← Nat.cast_one (R := ℝ)]
    rw [hclock 1 (by decide)]
    simp only [Nat.cast_one, div_one, one_mul, pow_one, ha₀, ha₁]
    ring
  have h₆ : clockLaplace (piecewiseSize 1 c a) 6 = C := by
    have hh : 1 - q ^ 6 = 6 * hi * (1 - q) := by dsimp [hi]; ring
    have hl : q ^ 6 = 6 * lo * q := by dsimp [lo]; ring
    have hW : w * (hi - lo) = C - A * lo := div_mul_cancel₀ _ (sub_pos.mpr hd).ne'
    calc
      _ = (1 / 6) * (a 0 * (1 - q ^ 6) + a 1 * q ^ 6) := by
        simpa only [Nat.cast_ofNat] using hclock 6 (by decide)
      _ = hi * (a 0 * (1 - q)) + lo * (a 1 * q) := by rw [hh, hl]; ring
      _ = C := by rw [ha₀, ha₁]; linarith only [hW]
  exact ⟨a, c, hs, h₁, h₆⟩

/-- Source: wakeley2009, sec. 3.2. -/
theorem exists_positive_two_epoch_four_folded_sfs {u v : ℝ} (hv : 0 < v) (hu : 2 * v < u) :
    ∃ c a : ℕ → ℝ, IsEpochSchedule 1 c a ∧
      ((∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize 1 c a) 1) +
        (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize 1 c a) 1)) = u ∧
      (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize 1 c a) 1) = v := by
  let A := u / 2 + (2 / 3) * v
  let C := u / 2 - v
  have hC : 0 < C := by dsimp [C]; linarith
  have hCA : C < A := by dsimp [C, A]; linarith
  obtain ⟨a, c, h, h₁, h₃⟩ := exists_four_folded_clock_two_epochs hC hCA
  obtain ⟨H₁, H₂, H₃⟩ := variableSizeMarkedLaw_four_bin_formulas (isSizeFunction_piecewiseSize h)
    (integrable_piecewise_four_fold h) 1
  simp only [NNReal.coe_one, one_mul, h₁, h₃] at H₁ H₂ H₃
  refine ⟨c, a, h, ?_, ?_⟩
  · rw [H₁, H₃]
    dsimp only [A, C]
    ring
  · rw [H₂]
    dsimp only [A, C]
    ring

/-- Source: wakeley2009, sec. 3.2. -/
theorem fourSampleFoldedEpochSfsMatch_iff (u v : ℝ) :
    FourSampleFoldedEpochSfsMatch u v ↔ 0 < v ∧ 2 * v < u := by
  constructor
  · rintro ⟨K, c, a, h, hu, hv⟩
    let ν := piecewiseSize K c a
    let A := clockLaplace ν 1
    let B := clockLaplace ν 3
    let C := clockLaplace ν 6
    obtain ⟨hA, q, hq0, hq1, hBq, hCq, hCB⟩ :=
      neutral_four_clock_strict_moments (isSizeFunction_piecewiseSize h)
        (integrable_piecewise_four_fold h)
    change B = A * q ^ 2 at hBq
    change A * q ^ 5 < C at hCq
    change C < B at hCB
    have hBA : B < A := by
      rw [hBq]
      have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
      simpa only [mul_one] using mul_lt_mul_of_pos_left hq2 hA
    have hCA := hCB.trans hBA
    have hC := (by positivity : 0 < A * q ^ 5).trans hCq
    obtain ⟨H₁, H₂, H₃⟩ := variableSizeMarkedLaw_four_bin_formulas
      (isSizeFunction_piecewiseSize h) (integrable_piecewise_four_fold h) 1
    rw [H₁, H₃] at hu
    rw [H₂] at hv
    simp only [NNReal.coe_one, one_mul] at hu hv
    change (3 / 5 * A + B + 2 / 5 * C) + (3 / 5 * A - B + 2 / 5 * C) = u at hu
    change 3 / 5 * A - 3 / 5 * C = v at hv
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv, hu⟩
    obtain ⟨c, a, h, h₁, h₂⟩ := exists_positive_two_epoch_four_folded_sfs hv hu
    exact ⟨1, c, a, h, h₁, h₂⟩

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_folded_epoch_matches (s : ℝ) :
    FourSampleFoldedEpochSfsMatch (genicPrfBin s 4 1 + genicPrfBin s 4 3) (genicPrfBin s 4 2) :=
  (fourSampleFoldedEpochSfsMatch_iff _ _).mpr (genicPrf_four_folded_bin_bounds s)

theorem genicPrf_four_mixture_folded_epoch_matches {ι : Type*} [Fintype ι] (w s : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw' : ∃ j, 0 < w j) :
    FourSampleFoldedEpochSfsMatch (genicPrfMixtureBin w s 1 + genicPrfMixtureBin w s 3)
      (genicPrfMixtureBin w s 2) :=
  (fourSampleFoldedEpochSfsMatch_iff _ _).mpr (genicPrf_four_mixture_folded_bin_bounds w s hw hw')

theorem genicPrf_four_folded_matches_beyond_unfolded_crossing :
    ∃ c : ℝ, (743381 / 100000 : ℝ) < c ∧ c < 371691 / 50000 ∧
      ∀ s, c ≤ s →
        FourSampleFoldedEpochSfsMatch (genicPrfBin s 4 1 + genicPrfBin s 4 3) (genicPrfBin s 4 2) ∧
        ¬ FourSampleEpochSfsMatch (genicPrfBin s 4 1) (genicPrfBin s 4 2) (genicPrfBin s 4 3) := by
  obtain ⟨c, hc₁, hc₂, h⟩ := genicPrf_four_epoch_threshold
  refine ⟨c, hc₁, hc₂, fun s hs => ⟨genicPrf_four_folded_epoch_matches s, ?_⟩⟩
  intro hmatch
  exact not_lt_of_ge hs ((h s).mp hmatch)

end Rhone.Statistics.Identifiability
