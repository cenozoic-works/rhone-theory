/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisherGeneratorLimitForces
public import Rhone.MarkovChain.CoreBridge
public import Rhone.MarkovChain.WrightFisherGeneratorLimitMoments

/-!
# A binomial approximation of the selected Wright–Fisher diffusion

Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MarkovChain

/-- Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/
noncomputable def wfSMDrift (s theta1 theta2 x : ℝ) : ℝ :=
  s * x * (1 - x) + (theta1 * (1 - x) - theta2 * x) / 2

noncomputable def wfSMBound (s theta1 theta2 : ℝ) : ℝ :=
  |s| + (|theta1| + |theta2|) / 2

noncomputable def wfSMProb (s theta1 theta2 : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ theta1 ∧ 0 ≤ theta2 ∧ wfSMBound s theta1 theta2 ≤ (N : ℝ) ∧ 1 ≤ N
  then x + wfSMDrift s theta1 theta2 x / (N : ℝ)
  else x

noncomputable def wfSMKernel (s theta1 theta2 : ℝ) (N : ℕ) : CountKernel N :=
  fun i j => binomRow N (wfSMProb s theta1 theta2 N (((i : ℕ) : ℝ) / (N : ℝ))) j

theorem wfSMBound_nonneg (s theta1 theta2 : ℝ) : 0 ≤ wfSMBound s theta1 theta2 := by
  unfold wfSMBound
  positivity

theorem abs_wfSMDrift_le (s theta1 theta2 : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |wfSMDrift s theta1 theta2 x| ≤ wfSMBound s theta1 theta2 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hy0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hy1 : 1 - x ≤ 1 := by linarith
  have hs : |s * x * (1 - x)| ≤ |s| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hy0]
    calc |s| * x * (1 - x) ≤ |s| * 1 * 1 := by gcongr
         _ = |s| := by ring
  have h1 : |theta1 * (1 - x)| ≤ |theta1| := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact mul_le_of_le_one_right (abs_nonneg _) hy1
  have h2 : |theta2 * x| ≤ |theta2| := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  unfold wfSMDrift wfSMBound
  calc
    |s * x * (1 - x) + (theta1 * (1 - x) - theta2 * x) / 2|
        ≤ |s * x * (1 - x)| + |(theta1 * (1 - x) - theta2 * x) / 2| := abs_add_le _ _
    _ ≤ |s| + (|theta1| + |theta2|) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub : |theta1 * (1 - x) - theta2 * x| ≤
          |theta1 * (1 - x)| + |theta2 * x| := by
        simpa using abs_sub_le (theta1 * (1 - x)) 0 (theta2 * x)
      linarith

theorem wfSMProb_mem_Icc (s theta1 theta2 : ℝ) (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wfSMProb s theta1 theta2 N x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold wfSMProb
  split_ifs with h
  · rcases h with ⟨h1, h2, hB, hN⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hB' : |s| + (theta1 + theta2) / 2 ≤ (N : ℝ) := by
      simpa [wfSMBound, abs_of_nonneg h1, abs_of_nonneg h2] using hB
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hlo : 0 ≤ (N : ℝ) + s * (1 - x) - theta2 / 2 := by
      nlinarith [mul_nonneg (abs_nonneg s) hx0,
        mul_nonneg (by linarith [neg_abs_le s] : 0 ≤ s + |s|) hy0]
    have hhi : 0 ≤ (N : ℝ) - s * x - theta1 / 2 := by
      nlinarith [mul_nonneg (abs_nonneg s) hy0,
        mul_nonneg (by linarith [le_abs_self s] : 0 ≤ |s| - s) hx0]
    have e0 : x + wfSMDrift s theta1 theta2 x / (N : ℝ) =
        (x * ((N : ℝ) + s * (1 - x) - theta2 / 2) + theta1 * (1 - x) / 2) / N := by
      unfold wfSMDrift
      field_simp
      ring
    have e1 : 1 - (x + wfSMDrift s theta1 theta2 x / (N : ℝ)) =
        ((1 - x) * ((N : ℝ) - s * x - theta1 / 2) + theta2 * x / 2) / N := by
      unfold wfSMDrift
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · rw [e0]
      positivity
    · have hcomp : 0 ≤ 1 - (x + wfSMDrift s theta1 theta2 x / (N : ℝ)) := by
        rw [e1]
        positivity
      linarith
  · exact hx

theorem wfSMProb_eventually_eq (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x : ℝ,
      wfSMProb s theta1 theta2 N x = x + wfSMDrift s theta1 theta2 x / (N : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (wfSMBound s theta1 theta2)] with N hN hB x
  simp [wfSMProb, htheta1, htheta2, hN, hB]

theorem wfSMKernel_isStochastic (s theta1 theta2 : ℝ) (N : ℕ) :
    (wfSMKernel s theta1 theta2 N).IsStochastic := by
  have hf (i : Fin (N + 1)) : (((i : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact freq_mem_Icc hN i
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · exact binomRow_nonneg (wfSMProb_mem_Icc s theta1 theta2 N (hf i)).1
      (wfSMProb_mem_Icc s theta1 theta2 N (hf i)).2 j
  · unfold wfSMKernel
    rw [Fin.sum_univ_eq_sum_range, sum_binomRow]

noncomputable def wfSMChain (s theta1 theta2 : ℝ) (N : ℕ) : FinChain (Fin (N + 1)) :=
  (wfSMKernel s theta1 theta2 N).toFinChain (wfSMKernel_isStochastic s theta1 theta2 N)

theorem wfSMChain_expect_sub (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i : Fin (N + 1),
      (wfSMChain s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) i
        - ((i : ℕ) : ℝ) / N = wfSMDrift s theta1 theta2 (((i : ℕ) : ℝ) / N) / N := by
  filter_upwards [wfSMProb_eventually_eq s htheta1 htheta2, eventually_ge_atTop 1]
    with N hq hN i
  change (wfSMKernel s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) i -
    ((i : ℕ) : ℝ) / N = _
  unfold CountKernel.expect wfSMKernel
  simp only []
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N
    (wfSMProb s theta1 theta2 N (((i : ℕ) : ℝ) / N)) j * ((j : ℝ) / N))]
  let x : ℝ := ((i : ℕ) : ℝ) / N
  let q := wfSMProb s theta1 theta2 N x
  change (∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N)) - x = _
  calc
    (∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N)) - x =
        ∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - x) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_binomRow, one_mul]
    _ = q - x := sum_binomRow_freq_sub hN q x
    _ = wfSMDrift s theta1 theta2 x / N := by dsimp [q]; rw [hq]; ring

theorem wfSMChain_drift_eventually (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i : Fin (N + 1),
      |(wfSMChain s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) i
        - ((i : ℕ) : ℝ) / N| ≤ wfSMBound s theta1 theta2 / N := by
  filter_upwards [wfSMChain_expect_sub s htheta1 htheta2, eventually_ge_atTop 1]
    with N he hN i
  rw [he i, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  exact div_le_div_of_nonneg_right (abs_wfSMDrift_le s theta1 theta2 (freq_mem_Icc hN i))
    (Nat.cast_nonneg N)

theorem wfSMChain_secondMoment_eventually (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i : Fin (N + 1),
      (wfSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) ^ 2) i
        ≤ (1 / 4 + wfSMBound s theta1 theta2 ^ 2) / N := by
  filter_upwards [wfSMProb_eventually_eq s htheta1 htheta2, eventually_ge_atTop 1]
    with N he hN i
  let x : ℝ := ((i : ℕ) : ℝ) / N
  let q := wfSMProb s theta1 theta2 N x
  let B := wfSMBound s theta1 theta2
  let b := wfSMDrift s theta1 theta2 x
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc hN i
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := wfSMProb_mem_Icc s theta1 theta2 N hx
  have hB : 0 ≤ B := wfSMBound_nonneg s theta1 theta2
  have hb : |b| ≤ B := abs_wfSMDrift_le s theta1 theta2 hx
  have hb2 : b ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hden : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have heq : q - x = b / N := by dsimp [q, b]; rw [he]; ring
  change (wfSMKernel s theta1 theta2 N).expect
    (fun j => (((j : ℕ) : ℝ) / N - x) ^ 2) i ≤ _
  unfold CountKernel.expect wfSMKernel
  simp only []
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N q j * ((j : ℝ) / N - x) ^ 2),
    sum_binomRow_freq_sub_sq hN]
  change q * (1 - q) / N + (q - x) ^ 2 ≤ (1 / 4 + B ^ 2) / N
  rw [heq, div_pow]
  have hvar : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hshift : b ^ 2 / (N : ℝ) ^ 2 ≤ B ^ 2 / N := by
    calc b ^ 2 / (N : ℝ) ^ 2 ≤ B ^ 2 / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hb2 (sq_nonneg _)
         _ ≤ B ^ 2 / N := div_le_div_of_nonneg_left (sq_nonneg B) hNp hden
  calc q * (1 - q) / N + b ^ 2 / (N : ℝ) ^ 2 ≤ (1 / 4) / N + B ^ 2 / N :=
        add_le_add (div_le_div_of_nonneg_right hvar hNp.le) hshift
       _ = (1 / 4 + B ^ 2) / N := by ring

theorem sum_binomRow_freq_sub_pow_four_shift_le {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    ∑ j ∈ Finset.range (N + 1), binomRow N q j * ((j : ℝ) / N - x) ^ 4 ≤
      8 * (3 / (16 * (N : ℝ) ^ 2) + (q - x) ^ 4) := by
  have hp (j : ℕ) : ((j : ℝ) / N - x) ^ 4 ≤
      8 * (((j : ℝ) / N - q) ^ 4 + (q - x) ^ 4) := by
    have hh := (show Even (4 : ℕ) by decide).add_pow_le
      (a := (j : ℝ) / N - q) (b := q - x)
    have e : ((j : ℝ) / N - q) + (q - x) = (j : ℝ) / N - x := by ring
    simpa only [e, show 2 ^ ((4 : ℕ) - 1) = (8 : ℝ) by norm_num] using hh
  calc
    (∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - x) ^ 4) ≤
        ∑ j ∈ range (N + 1), binomRow N q j *
          (8 * (((j : ℝ) / N - q) ^ 4 + (q - x) ^ 4)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (binomRow_nonneg hq.1 hq.2 j)
    _ = 8 * ((∑ j ∈ range (N + 1), binomRow N q j * ((j : ℝ) / N - q) ^ 4)
          + (q - x) ^ 4) := by
      have e (j : ℕ) : binomRow N q j *
          (8 * (((j : ℝ) / N - q) ^ 4 + (q - x) ^ 4)) =
          8 * (binomRow N q j * ((j : ℝ) / N - q) ^ 4) +
            (8 * (q - x) ^ 4) * binomRow N q j := by ring
      simp_rw [e]
      simp only [sum_add_distrib, ← mul_sum, sum_binomRow, mul_one]
      ring
    _ ≤ 8 * (3 / (16 * (N : ℝ) ^ 2) + (q - x) ^ 4) := by
      gcongr
      exact sum_binomRow_freq_sub_pow_four_le hN hq.1 hq.2

theorem wfSMChain_fourthMoment_eventually (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i : Fin (N + 1),
      (wfSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) ^ 4) i
        ≤ (3 / 2 + 8 * wfSMBound s theta1 theta2 ^ 4) / (N : ℝ) ^ 2 := by
  filter_upwards [wfSMProb_eventually_eq s htheta1 htheta2, eventually_ge_atTop 1]
    with N he hN i
  let x : ℝ := ((i : ℕ) : ℝ) / N
  let q := wfSMProb s theta1 theta2 N x
  let B := wfSMBound s theta1 theta2
  let b := wfSMDrift s theta1 theta2 x
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc hN i
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := wfSMProb_mem_Icc s theta1 theta2 N hx
  have hb : |b| ≤ B := abs_wfSMDrift_le s theta1 theta2 hx
  have hb4 : b ^ 4 ≤ B ^ 4 := by
    simpa only [pow_abs, abs_of_nonneg (show 0 ≤ b ^ 4 by positivity)] using
      pow_le_pow_left₀ (abs_nonneg b) hb 4
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hN2p : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNp
  have hden : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have hNN : 0 ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) hNN]
  have heq : q - x = b / N := by dsimp [q, b]; rw [he]; ring
  have hshift : (q - x) ^ 4 ≤ B ^ 4 / (N : ℝ) ^ 2 := by
    rw [heq, div_pow]
    calc b ^ 4 / (N : ℝ) ^ 4 ≤ B ^ 4 / (N : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hb4 (by positivity)
         _ ≤ B ^ 4 / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hN2p hden
  change (wfSMKernel s theta1 theta2 N).expect
    (fun j => (((j : ℕ) : ℝ) / N - x) ^ 4) i ≤ _
  unfold CountKernel.expect wfSMKernel
  simp only []
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N q j * ((j : ℝ) / N - x) ^ 4)]
  calc _ ≤ 8 * (3 / (16 * (N : ℝ) ^ 2) + (q - x) ^ 4) :=
          sum_binomRow_freq_sub_pow_four_shift_le hN hq x
       _ ≤ 8 * (3 / (16 * (N : ℝ) ^ 2) + B ^ 4 / (N : ℝ) ^ 2) := by gcongr
       _ = (3 / 2 + 8 * B ^ 4) / (N : ℝ) ^ 2 := by ring

end Rhone.Diffusion
