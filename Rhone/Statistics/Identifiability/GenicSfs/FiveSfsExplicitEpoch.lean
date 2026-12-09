/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsSeparator
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockEpochCorrection

/-! # An explicit positive four-epoch match of the five-sample genic spectrum -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory
open scoped Interval NNReal Topology

private theorem cubic_exp_one_integral (u v w z : ℝ) :
    (∫ x in (0 : ℝ)..1, (u * x ^ 3 + v * x ^ 2 + w * x + z) * (Real.exp 1 - Real.exp x)) =
      (9 * u / 4 - 2 * v / 3 + w / 2) * Real.exp 1 - 6 * u + 2 * v - w + z := by
  let P (x : ℝ) := u * x ^ 3 + v * x ^ 2 + w * x + z
  let Q (x : ℝ) := u * x ^ 3 + (v - 3 * u) * x ^ 2 + (w - 2 * v + 6 * u) * x +
    (z - w + 2 * v - 6 * u)
  let G (x : ℝ) := (u / 4) * x ^ 4 + (v / 3) * x ^ 3 + (w / 2) * x ^ 2 + z * x
  have hd (x : ℝ) :
      HasDerivAt (fun t => Real.exp 1 * G t - Q t * Real.exp t)
        (P x * (Real.exp 1 - Real.exp x)) x := by
    have hi := hasDerivAt_id x
    have hG : HasDerivAt G (P x) x := by
      convert (((((hi.pow 4).const_mul (u / 4)).add ((hi.pow 3).const_mul (v / 3))).add
        ((hi.pow 2).const_mul (w / 2))).add (hi.const_mul z)) using 1
      · rfl
      · norm_num [P]
        ring
    have hQ : HasDerivAt Q (3 * u * x ^ 2 + 2 * (v - 3 * u) * x + (w - 2 * v + 6 * u)) x := by
      convert (((((hi.pow 3).const_mul u).add ((hi.pow 2).const_mul (v - 3 * u))).add
        (hi.const_mul (w - 2 * v + 6 * u))).add_const (z - w + 2 * v - 6 * u)) using 1
      · rfl
      · norm_num
        ring
    convert (hG.const_mul (Real.exp 1)).sub (hQ.mul (Real.hasDerivAt_exp x)) using 1
    dsimp [P, Q]
    ring
  change (∫ x in (0 : ℝ)..1, P x * (Real.exp 1 - Real.exp x)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; unfold P; fun_prop)]
  norm_num [G, Q]
  ring

private theorem genic_one_scaled_bin (i : ℕ) :
    (Real.exp 1 - 1) * genicPrfBin 1 5 i =
      ∫ x in (0 : ℝ)..1, ((5 : ℕ).choose i : ℝ) *
        (x ^ (i - 1) * (1 - x) ^ (5 - i - 1)) * (Real.exp 1 - Real.exp x) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hd : 1 - Real.exp (-1) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).ne'
  unfold genicPrfBin
  norm_num only [one_ne_zero, ite_false, neg_mul, one_mul]
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have hex : Real.exp (-(1 - x)) = Real.exp x / Real.exp 1 := by
    rw [show -(1 - x) = x + -1 by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  dsimp only
  rw [hex, Real.exp_neg]
  have hn : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr he).ne'
  field_simp [hn]

private theorem genic_one_scaled_bins :
    let e := Real.exp 1
    let p := genicPrfBin 1 5
    (e - 1) * p 1 = -115 / 4 * e + 80 ∧
    (e - 1) * p 2 = 245 / 6 * e - 110 ∧
    (e - 1) * p 3 = -175 / 6 * e + 80 ∧
    (e - 1) * p 4 = 45 / 4 * e - 30 := by
  dsimp only
  have h₁ := cubic_exp_one_integral (-5) 15 (-15) 5
  have h₂ := cubic_exp_one_integral 10 (-20) 10 0
  have h₃ := cubic_exp_one_integral (-10) 10 0 0
  have h₄ := cubic_exp_one_integral 5 0 0 0
  norm_num at h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genic_one_scaled_bin]
    refine Eq.trans ?_ (h₁.trans (by ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp 1 - Real.exp x))
    norm_num [Nat.choose]
    ring
  · rw [genic_one_scaled_bin]
    refine Eq.trans ?_ (h₂.trans (by ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp 1 - Real.exp x))
    norm_num [Nat.choose]
    ring
  · rw [genic_one_scaled_bin]
    refine Eq.trans ?_ (h₃.trans (by ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp 1 - Real.exp x))
    norm_num [Nat.choose]
    ring
  · rw [genic_one_scaled_bin]
    refine Eq.trans ?_ (h₄.trans (by ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp 1 - Real.exp x))
    norm_num [Nat.choose]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def genicOneFiveEpochGrid (j : ℕ) : ℝ :=
  -Real.log (1 - (j : ℝ) / 4)

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def genicOneFiveEpochSizeNumerators (e : ℝ) : Fin 4 → ℝ :=
  ![2 * (1289700011 - 474266190 * e) / 596715,
    2 * (2794125090 * e - 7594672213) / 596715,
    2 * (15102703403 - 5555873010 * e) / 596715,
    2 * (154095910 * e - 418825921) / 28415]

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def genicOneFiveEpochSize (j : ℕ) : ℝ :=
  if h : j < 4 then
    genicOneFiveEpochSizeNumerators (Real.exp 1) ⟨j, h⟩ / (Real.exp 1 - 1) else 1

private theorem genicOneFiveEpochSizeNumerators_pos (j : Fin 4) :
    0 < genicOneFiveEpochSizeNumerators (Real.exp 1) j := by
  fin_cases j <;> norm_num [genicOneFiveEpochSizeNumerators] <;>
    linarith only [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

private theorem genicOneFiveEpochSize_pos (j : ℕ) : 0 < genicOneFiveEpochSize j := by
  unfold genicOneFiveEpochSize
  split_ifs with h
  · exact div_pos (genicOneFiveEpochSizeNumerators_pos _)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  · norm_num

private theorem genicOneFiveEpochGrid_zero : genicOneFiveEpochGrid 0 = 0 := by
  norm_num [genicOneFiveEpochGrid]

private theorem genicOneFiveEpochGrid_lt (j : ℕ) (hj : j < 3) :
    genicOneFiveEpochGrid j < genicOneFiveEpochGrid (j + 1) := by
  unfold genicOneFiveEpochGrid
  have hc : (j : ℝ) < 3 := by exact_mod_cast hj
  push_cast
  exact neg_lt_neg (Real.log_lt_log (by linarith) (by linarith))

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicOneFiveEpoch_schedule :
    IsEpochSchedule 3 (gridChangePoint genicOneFiveEpochGrid genicOneFiveEpochSize)
      genicOneFiveEpochSize :=
  isEpochSchedule_gridChangePoint genicOneFiveEpochGrid_lt (fun j _ => genicOneFiveEpochSize_pos j)

private theorem exp_intensity_grid (r j : ℕ) (hj : j ≤ 3) :
    Real.exp (-((r : ℝ) * genicOneFiveEpochGrid j)) = (1 - (j : ℝ) / 4) ^ r := by
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  unfold genicOneFiveEpochGrid
  rw [show -((r : ℝ) * -Real.log (1 - (j : ℝ) / 4)) =
      (r : ℝ) * Real.log (1 - (j : ℝ) / 4) by ring, Real.exp_nat_mul,
    Real.exp_log (by linarith)]

private def rates : Fin 4 → ℕ := ![1, 3, 6, 10]

private noncomputable def targetNumerators (e : ℝ) : Fin 4 → ℝ :=
  ![2, 6 - 2 * e, 32 - 35 / 3 * e, 272 - 100 * e]

private theorem genicOneFiveEpoch_clock (i : Fin 4) :
    (Real.exp 1 - 1) * clockLaplace (piecewiseSize 3
      (gridChangePoint genicOneFiveEpochGrid genicOneFiveEpochSize) genicOneFiveEpochSize)
        (rates i) = targetNumerators (Real.exp 1) i := by
  have hr (i : Fin 4) : 0 < (rates i : ℝ) := by fin_cases i <;> norm_num [rates]
  have he := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1))).ne'
  rw [clockLaplace_piecewiseSize genicOneFiveEpoch_schedule (hr i)]
  have hweight :
      (∑ j ∈ range (3 + 1), genicOneFiveEpochSize j *
        epochWeight 3 (epochIntensity (gridChangePoint genicOneFiveEpochGrid genicOneFiveEpochSize)
          genicOneFiveEpochSize) (rates i) j) =
      ∑ j ∈ range (3 + 1), genicOneFiveEpochSize j *
        epochWeight 3 genicOneFiveEpochGrid (rates i) j := by
    apply sum_congr rfl
    intro j hj
    rw [epochWeight_congr (fun _ h => epochIntensity_gridChangePoint genicOneFiveEpochGrid_zero
      (fun k _ => genicOneFiveEpochSize_pos k) h) (rates i) (by have := mem_range.mp hj; omega)]
  rw [hweight]
  rw [show (3 + 1 : ℕ) = 4 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, epochWeight]
  norm_num only [Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]
  rw [exp_intensity_grid (rates i) 0 (by decide), exp_intensity_grid (rates i) 1 (by decide),
    exp_intensity_grid (rates i) 2 (by decide), exp_intensity_grid (rates i) 3 (by decide)]
  fin_cases i <;>
    norm_num [rates, genicOneFiveEpochSize, genicOneFiveEpochSizeNumerators, targetNumerators] <;>
    field_simp [he] <;> ring

/-- Source: sawyer_hartl1992, eq. (11)–(12); wakeley2009, sec. 3.2. -/
theorem genicPrf_one_five_explicit_epoch_match :
    let ν := piecewiseSize 3
      (gridChangePoint genicOneFiveEpochGrid genicOneFiveEpochSize) genicOneFiveEpochSize
    ∀ i, 0 < i → i < 5 →
      (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν 1) = genicPrfBin 1 5 i := by
  let ν := piecewiseSize 3
    (gridChangePoint genicOneFiveEpochGrid genicOneFiveEpochSize) genicOneFiveEpochSize
  have hs := genicOneFiveEpoch_schedule
  have hν := isSizeFunction_piecewiseSize hs
  have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
    (show (0 : ℝ) < 1 by norm_num)).1
  simp only [one_mul] at hI
  have h₁ := genicOneFiveEpoch_clock 0
  have h₃ := genicOneFiveEpoch_clock 1
  have h₆ := genicOneFiveEpoch_clock 2
  have h₁₀ := genicOneFiveEpoch_clock 3
  norm_num [rates, targetNumerators] at h₁ h₃ h₆ h₁₀
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := genic_one_scaled_bins
  obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ := variableSizeMarkedLaw_five_bin_formulas hν hI (1 : ℝ≥0)
  simp only [NNReal.coe_one, one_mul] at hm₁ hm₂ hm₃ hm₄
  change ∀ i, 0 < i → i < 5 →
    (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν 1) = genicPrfBin 1 5 i
  intro i hi hin
  apply (mul_left_cancel₀ (show Real.exp 1 - 1 ≠ 0 from
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'))
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl
  · rw [hm₁, hp₁]
    linarith only [h₁, h₃, h₆, h₁₀]
  · rw [hm₂, hp₂]
    linarith only [h₁, h₃, h₆, h₁₀]
  · rw [hm₃, hp₃]
    linarith only [h₁, h₃, h₆, h₁₀]
  · rw [hm₄, hp₄]
    linarith only [h₁, h₃, h₆, h₁₀]

private def active : Fin 4 ↪ Fin (3 + 1) := Function.Embedding.refl _

private noncomputable def responseTable : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 4, 1 / 4, 1 / 4, 1 / 4;
    37 / 192, 19 / 192, 7 / 192, 1 / 192;
    3367 / 24576, 665 / 24576, 21 / 8192, 1 / 24576;
    989527 / 10485760, 11605 / 2097152, 1023 / 10485760, 1 / 10485760]

private theorem response_eq_table :
    epochMomentResponse (fun i => (rates i : ℝ)) genicOneFiveEpochGrid active = responseTable := by
  ext i j
  change epochWeight 3 genicOneFiveEpochGrid (rates i) j.val / (rates i : ℝ) =
    responseTable i j
  have he₀ := exp_intensity_grid (rates i) 0 (by decide)
  have he₁ := exp_intensity_grid (rates i) 1 (by decide)
  have he₂ := exp_intensity_grid (rates i) 2 (by decide)
  have he₃ := exp_intensity_grid (rates i) 3 (by decide)
  fin_cases j
  · rw [epochWeight, ite_eq_left (by decide), he₀, he₁]
    fin_cases i <;> norm_num [rates, responseTable]
  · rw [epochWeight, ite_eq_left (by decide), he₁, he₂]
    fin_cases i <;> norm_num [rates, responseTable]
  · rw [epochWeight, ite_eq_left (by decide), he₂, he₃]
    fin_cases i <;> norm_num [rates, responseTable]
  · rw [epochWeight, ite_eq_right (by decide), he₃]
    fin_cases i <;> norm_num [rates, responseTable]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
private theorem genicOneFiveEpoch_response_det :
    (epochMomentResponse (fun i => (rates i : ℝ)) genicOneFiveEpochGrid active).det =
      39781 / 4294967296 := by
  rw [response_eq_table, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [responseTable, Fin.succAbove, Fin.lt_def]

private noncomputable def genicFiveClockTarget (a : ℝ) : Fin 4 → ℝ :=
  let p := genicPrfBin a 5
  ![(2 * p 1 + 3 * p 2 + 3 * p 3 + 2 * p 4) / 5,
    (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5,
    (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5,
    (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5]

private theorem continuous_genicFiveClockTarget : Continuous genicFiveClockTarget := by
  apply continuous_pi
  intro i
  have h₁ := continuous_genicPrfBin 5 1
  have h₂ := continuous_genicPrfBin 5 2
  have h₃ := continuous_genicPrfBin 5 3
  have h₄ := continuous_genicPrfBin 5 4
  fin_cases i <;> simp only [genicFiveClockTarget] <;>
    fun_prop

private theorem genicFiveClockTarget_matches {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {a : ℝ} (h : ∀ i, clockLaplace ν (rates i) = genicFiveClockTarget a i) :
    ∀ j, 0 < j → j < 5 →
      (∫ x, markedKingmanSfs 5 j x ∂variableSizeMarkedLaw 5 ν 1) = genicPrfBin a 5 j := by
  let p := genicPrfBin a 5
  have h₁ : clockLaplace ν 1 = (2 * p 1 + 3 * p 2 + 3 * p 3 + 2 * p 4) / 5 := by
    simpa [rates, genicFiveClockTarget] using h 0
  have h₃ : clockLaplace ν 3 = (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5 := by
    simpa [rates, genicFiveClockTarget] using h 1
  have h₆ : clockLaplace ν 6 = (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5 := by
    simpa [rates, genicFiveClockTarget] using h 2
  have h₁₀ : clockLaplace ν 10 = (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5 := by
    simpa [rates, genicFiveClockTarget] using h 3
  obtain ⟨hbin1, hbin2, hbin3, hbin4⟩ := variableSizeMarkedLaw_five_bin_formulas hν hI (1 : ℝ≥0)
  simp only [NNReal.coe_one, one_mul] at hbin1 hbin2 hbin3 hbin4
  intro j hj hj'
  change (∫ x, markedKingmanSfs 5 j x ∂variableSizeMarkedLaw 5 ν 1) = p j
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
  · rw [hbin1, h₁, h₃, h₆, h₁₀]
    ring
  · rw [hbin2, h₁, h₃, h₆, h₁₀]
    ring
  · rw [hbin3, h₁, h₃, h₆, h₁₀]
    ring
  · rw [hbin4, h₁, h₃, h₆, h₁₀]
    ring

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem eventually_genicPrf_five_matches_fixed_epoch_grid :
    ∀ᶠ a : ℝ in 𝓝 1, ∃ b : ℕ → ℝ,
      IsEpochSchedule 3 (gridChangePoint genicOneFiveEpochGrid b) b ∧
      ∀ i, 0 < i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5
          (piecewiseSize 3 (gridChangePoint genicOneFiveEpochGrid b) b) 1) =
          genicPrfBin a 5 i := by
  let ν := piecewiseSize 3
    (gridChangePoint genicOneFiveEpochGrid genicOneFiveEpochSize) genicOneFiveEpochSize
  have hp := genic_one_scaled_bins
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
  have he : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'
  have hcenter : (fun i : Fin 4 => clockLaplace ν (rates i)) = genicFiveClockTarget 1 := by
    funext i
    apply mul_left_cancel₀ he
    calc
      _ = targetNumerators (Real.exp 1) i := genicOneFiveEpoch_clock i
      _ = _ := by
        fin_cases i
        · norm_num [genicFiveClockTarget, targetNumerators]
          linear_combination -(2 * hp₁ + 3 * hp₂ + 3 * hp₃ + 2 * hp₄) / 5
        · norm_num [genicFiveClockTarget, targetNumerators]
          linear_combination -(2 * hp₁ + hp₂ - hp₃ - 2 * hp₄) / 5
        · norm_num [genicFiveClockTarget, targetNumerators]
          linear_combination -(2 * hp₁ - 2 * hp₂ - 2 * hp₃ + 2 * hp₄) / 5
        · norm_num [genicFiveClockTarget, targetNumerators]
          linear_combination -(2 * hp₁ - 6 * hp₂ + 6 * hp₃ - 2 * hp₄) / 5
  have hdet : IsUnit
      (epochMomentResponse (fun i => (rates i : ℝ)) genicOneFiveEpochGrid active).det := by
    rw [genicOneFiveEpoch_response_det, isUnit_iff_ne_zero]
    norm_num
  have hc := eventually_exists_neutral_clock_moments_around_grid
    (fun i => (rates i : ℝ)) (by intro i; fin_cases i <;> norm_num [rates])
    genicOneFiveEpochGrid genicOneFiveEpochSize genicOneFiveEpochGrid_zero genicOneFiveEpochGrid_lt
    (fun e _ => genicOneFiveEpochSize_pos e) active hdet
  change ∀ᶠ y in 𝓝 (fun i : Fin 4 => clockLaplace ν (rates i)), _ at hc
  rw [hcenter] at hc
  filter_upwards [continuous_genicFiveClockTarget.continuousAt.tendsto.eventually hc] with a ha
  obtain ⟨b, hb, _, hm⟩ := ha
  refine ⟨b, hb, genicFiveClockTarget_matches (isSizeFunction_piecewiseSize hb) ?_ hm⟩
  simpa only [one_mul] using
    (integral_exp_neg_cumIntensity_piecewiseSize hb (show (0 : ℝ) < 1 by norm_num)).1

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_genicPrf_five_matches_fixed_epoch_interval :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ a ∈ Set.Ioo (1 - ε) (1 + ε), ∃ b : ℕ → ℝ,
        IsEpochSchedule 3 (gridChangePoint genicOneFiveEpochGrid b) b ∧
        ∀ i, 0 < i → i < 5 →
          (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5
            (piecewiseSize 3 (gridChangePoint genicOneFiveEpochGrid b) b) 1) =
            genicPrfBin a 5 i := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp eventually_genicPrf_five_matches_fixed_epoch_grid
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun a ha => ?_⟩
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq]
  exact (abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩).trans_le (min_le_left _ _)

end Rhone.Statistics.Identifiability

namespace Rhone.Statistics.Identifiability

open Coalescent Finset Matrix MeasureTheory
open scoped Interval NNReal

private theorem abs_exp_sub_exp_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have h (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0) :
      Real.exp t - Real.exp s ≤ t - s := by
    have he : Real.exp s = Real.exp t * Real.exp (s - t) := by
      rw [← Real.exp_add, show t + (s - t) = s by ring]
    rw [he, ← mul_one_sub]
    have hm : 1 - Real.exp (s - t) ≤ t - s := by linarith [Real.add_one_le_exp (s - t)]
    exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hst) (Real.exp_le_one_iff.mpr ht))
  rcases le_total u v with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
    exact h u v hle hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h v u hle hu

private noncomputable def genicWeightNearOne (a y : ℝ) : ℝ :=
  (1 - Real.exp (-a * y)) / (1 - Real.exp (-a))

private theorem denominator_lower {a : ℝ} (ha : 1 / 2 ≤ a) :
    1 / 3 ≤ 1 - Real.exp (-a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left (show (3 / 2 : ℝ) ≤ a + 1 by linarith)
    (Real.exp_pos (-a)).le
  linarith

private theorem genicWeightNearOne_lipschitz {a y : ℝ} (ha : 1 / 2 ≤ a)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |genicWeightNearOne a y - genicWeightNearOne 1 y| ≤ 6 * |a - 1| := by
  let N (s : ℝ) := 1 - Real.exp (-s * y)
  let D (s : ℝ) := 1 - Real.exp (-s)
  let V := N 1 / D 1
  have hD : 1 / 3 ≤ D a := denominator_lower ha
  have hD₁ : 1 / 3 ≤ D 1 := denominator_lower (by norm_num)
  have hDa : 0 < D a := by linarith
  have hD₁' : 0 < D 1 := by linarith
  have ha₀ : 0 ≤ a := by linarith
  have hN : |N a - N 1| ≤ |a - 1| := by
    have h := abs_exp_sub_exp_of_nonpos
      (neg_nonpos.mpr (mul_nonneg ha₀ hy0)) (neg_nonpos.mpr (mul_nonneg zero_le_one hy0))
    change |Real.exp (-(a * y)) - Real.exp (-(1 * y))| ≤ |-(a * y) - -(1 * y)| at h
    dsimp [N]
    simp only [neg_mul]
    rw [show 1 - Real.exp (-(a * y)) - (1 - Real.exp (-(1 * y))) =
      -(Real.exp (-(a * y)) - Real.exp (-(1 * y))) by ring, abs_neg]
    refine h.trans ?_
    rw [show -(a * y) - -(1 * y) = -((a - 1) * y) by ring, abs_neg, abs_mul, abs_of_nonneg hy0]
    exact mul_le_of_le_one_right (abs_nonneg _) hy1
  have hDdiff : |D 1 - D a| ≤ |a - 1| := by
    have h := abs_exp_sub_exp_of_nonpos (neg_nonpos.mpr ha₀) (by norm_num : (-1 : ℝ) ≤ 0)
    dsimp [D]
    rw [show 1 - Real.exp (-1) - (1 - Real.exp (-a)) = Real.exp (-a) - Real.exp (-1) by ring]
    exact h.trans_eq (by rw [show -a - -1 = -(a - 1) by ring, abs_neg])
  have hV₀ : 0 ≤ V := by
    apply div_nonneg _ hD₁'.le
    apply sub_nonneg.mpr (Real.exp_le_one_iff.mpr _)
    nlinarith
  have hV₁ : V ≤ 1 := by
    apply (div_le_one hD₁').mpr
    dsimp [N, D]
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (by linarith)
  have he : genicWeightNearOne a y - genicWeightNearOne 1 y =
      (N a - N 1 + V * (D 1 - D a)) / D a := by
    dsimp [genicWeightNearOne, V, N, D] at *
    field_simp [hDa.ne', hD₁'.ne']
    ring
  rw [he, abs_div, abs_of_nonneg hDa.le]
  apply (div_le_iff₀ hDa).mpr
  calc
    _ ≤ |N a - N 1| + |V * (D 1 - D a)| := abs_add_le _ _
    _ ≤ |a - 1| + |a - 1| := by
      rw [abs_mul, abs_of_nonneg hV₀]
      exact add_le_add hN ((mul_le_of_le_one_left (abs_nonneg _) hV₁).trans hDdiff)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hD (show 0 ≤ 6 * |a - 1| by positivity)
      linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem abs_genicPrf_five_bin_sub_one_le {a : ℝ} (ha : 1 / 2 ≤ a) (i : Fin 4) :
    |genicPrfBin a 5 (i.val + 1) - genicPrfBin 1 5 (i.val + 1)| ≤ 60 * |a - 1| := by
  let p (x : ℝ) := x ^ i.val * (1 - x) ^ (5 - (i.val + 1) - 1)
  let f (s x : ℝ) := p x * genicWeightNearOne s (1 - x)
  let J := ((5 : ℕ).choose (i.val + 1) : ℝ)
  have ha' : a ≠ 0 := by linarith
  have hp (s : ℝ) (hs : s ≠ 0) : genicPrfBin s 5 (i.val + 1) = J * ∫ x in (0 : ℝ)..1, f s x := by
    unfold genicPrfBin
    simp only [ite_eq_right hs, Nat.add_sub_cancel]
    rfl
  have hint (s : ℝ) : IntervalIntegrable (f s) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f p genicWeightNearOne
    fun_prop
  have hJ : 0 ≤ J := by unfold J; positivity
  have hJ₁ : J ≤ 10 := by unfold J; fin_cases i <;> norm_num [Nat.choose]
  have hnorm : |∫ x in (0 : ℝ)..1, f a x - f 1 x| ≤ 6 * |a - 1| := by
    simpa [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun x => f a x - f 1 x) (C := 6 * |a - 1|) (by
        intro x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        have h₀ : 0 ≤ p x := mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
        have h₁ : p x ≤ 1 := by
          apply (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hx.2) _)
            (pow_le_one₀ hx.1.le hx.2)).trans
          exact pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
        change ‖p x * genicWeightNearOne a (1 - x) - p x * genicWeightNearOne 1 (1 - x)‖ ≤ _
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
        have hb := genicWeightNearOne_lipschitz ha (sub_nonneg.mpr hx.2)
          (show 1 - x ≤ 1 by linarith [hx.1])
        exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans hb))
  rw [hp a ha', hp 1 one_ne_zero, ← mul_sub, ← intervalIntegral.integral_sub (hint a) (hint 1),
    abs_mul, abs_of_nonneg hJ]
  have h := mul_le_mul hJ₁ hnorm (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)
  linarith

private noncomputable def fiveBinToEpochCoefficients : Matrix (Fin 4) (Fin 4) ℝ :=
  !![14661022 / 2983575, -17762789 / 994525, 21273351 / 994525, -25226458 / 2983575;
    -35331746 / 2983575, 90026907 / 994525, -152828633 / 994525, 224414374 / 2983575;
    55423246 / 2983575, -157536837 / 994525, 324083023 / 994525, -560869754 / 2983575;
    -1427562 / 142075, 12522797 / 142075, -27162983 / 142075, 52350794 / 426225]

private noncomputable def estimatedFiveEpochSize (a : ℝ) (i : Fin 4) : ℝ :=
  ∑ j, fiveBinToEpochCoefficients i j * genicPrfBin a 5 (j.val + 1)

private theorem response_estimatedFiveEpochSize (a : ℝ) :
    epochMomentResponse (fun i => (rates i : ℝ)) genicOneFiveEpochGrid active *ᵥ
      estimatedFiveEpochSize a = genicFiveClockTarget a := by
  rw [response_eq_table]
  funext i
  fin_cases i <;>
    norm_num [estimatedFiveEpochSize, fiveBinToEpochCoefficients, responseTable,
      genicFiveClockTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

private theorem estimatedFiveEpochSize_one (i : Fin 4) :
    estimatedFiveEpochSize 1 i = genicOneFiveEpochSize i.val := by
  let d := Real.exp 1 - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hbase : d * genicOneFiveEpochSize i.val =
      genicOneFiveEpochSizeNumerators (Real.exp 1) i := by
    unfold genicOneFiveEpochSize
    rw [dite_eq_left i.isLt]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hd.ne'
  apply mul_left_cancel₀ hd.ne'
  rw [hbase]
  have hdist : d * estimatedFiveEpochSize 1 i =
      ∑ j, fiveBinToEpochCoefficients i j * (d * genicPrfBin 1 5 (j.val + 1)) := by
    simp only [estimatedFiveEpochSize, mul_sum, mul_left_comm d]
  rw [hdist]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := genic_one_scaled_bins
  simp only [Fin.sum_univ_four]
  change fiveBinToEpochCoefficients i 0 * (d * genicPrfBin 1 5 1) +
      fiveBinToEpochCoefficients i 1 * (d * genicPrfBin 1 5 2) +
      fiveBinToEpochCoefficients i 2 * (d * genicPrfBin 1 5 3) +
      fiveBinToEpochCoefficients i 3 * (d * genicPrfBin 1 5 4) = _
  dsimp only [d]
  rw [h₁, h₂, h₃, h₄]
  fin_cases i <;> norm_num [fiveBinToEpochCoefficients, genicOneFiveEpochSizeNumerators] <;> ring

private theorem genicOneFiveEpochSize_gt_half (i : Fin 4) :
    1 / 2 < genicOneFiveEpochSize i.val := by
  unfold genicOneFiveEpochSize
  rw [dite_eq_left i.isLt]
  apply (lt_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))).mpr
  fin_cases i <;> norm_num [genicOneFiveEpochSizeNumerators] <;>
    linarith only [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

private theorem estimatedFiveEpochSize_lipschitz {a : ℝ} (ha : 1 / 2 ≤ a) (i : Fin 4) :
    |estimatedFiveEpochSize a i - estimatedFiveEpochSize 1 i| ≤ 42000 * |a - 1| := by
  have hrow : ∑ j, |fiveBinToEpochCoefficients i j| ≤ (700 : ℝ) := by
    fin_cases i <;> norm_num [fiveBinToEpochCoefficients, Fin.sum_univ_four]
  have hdiff : estimatedFiveEpochSize a i - estimatedFiveEpochSize 1 i =
      ∑ j, fiveBinToEpochCoefficients i j *
        (genicPrfBin a 5 (j.val + 1) - genicPrfBin 1 5 (j.val + 1)) := by
    simp only [estimatedFiveEpochSize, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  calc
    _ ≤ ∑ j : Fin 4, |fiveBinToEpochCoefficients i j *
        (genicPrfBin a 5 (j.val + 1) - genicPrfBin 1 5 (j.val + 1))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 4, |fiveBinToEpochCoefficients i j| * (60 * |a - 1|) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_genicPrf_five_bin_sub_one_le ha j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      have h := mul_le_mul_of_nonneg_right hrow (show 0 ≤ 60 * |a - 1| by positivity)
      linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicPrf_five_matches_fixed_epoch_of_abs_sub_one_le {a : ℝ}
    (ha : |a - 1| ≤ 1 / 100000) :
    ∃ b : ℕ → ℝ, IsEpochSchedule 3 (gridChangePoint genicOneFiveEpochGrid b) b ∧
      ∀ i, 0 < i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5
          (piecewiseSize 3 (gridChangePoint genicOneFiveEpochGrid b) b) 1) =
          genicPrfBin a 5 i := by
  have ha' : 1 / 2 ≤ a := by
    have hh := (abs_le.mp ha).1
    linarith
  have hp (i : Fin 4) : 0 < estimatedFiveEpochSize a i := by
    have h := estimatedFiveEpochSize_lipschitz ha' i
    have hb := genicOneFiveEpochSize_gt_half i
    rw [estimatedFiveEpochSize_one] at h
    have hl := (abs_le.mp h).1
    linarith
  let b (e : ℕ) := if he : e < 4 then estimatedFiveEpochSize a ⟨e, he⟩ else 1
  have hb (e : ℕ) (he : e ≤ 3) : 0 < b e := by
    unfold b
    exact (dite_eq_left (by omega : e < 4)).symm ▸ hp ⟨e, by omega⟩
  have h := isEpochSchedule_gridChangePoint genicOneFiveEpochGrid_lt hb
  let ν := piecewiseSize 3 (gridChangePoint genicOneFiveEpochGrid b) b
  have hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize h (show (0 : ℝ) < 1 by norm_num)).1
  refine ⟨b, h, genicFiveClockTarget_matches (isSizeFunction_piecewiseSize h) hint ?_⟩
  intro i
  have hr : 0 < (rates i : ℝ) := by fin_cases i <;> norm_num [rates]
  have hweight (e : ℕ) (he : e ≤ 3) :
      epochWeight 3 (epochIntensity (gridChangePoint genicOneFiveEpochGrid b) b) (rates i) e =
        epochWeight 3 genicOneFiveEpochGrid (rates i) e :=
    epochWeight_congr
      (fun _ hk => epochIntensity_gridChangePoint genicOneFiveEpochGrid_zero hb hk) _ he
  change clockLaplace (piecewiseSize 3 (gridChangePoint genicOneFiveEpochGrid b) b) (rates i) = _
  rw [clockLaplace_piecewiseSize h hr]
  have hsum : (∑ e ∈ range (3 + 1), b e *
      epochWeight 3 (epochIntensity (gridChangePoint genicOneFiveEpochGrid b) b) (rates i) e) =
      ∑ e ∈ range (3 + 1), b e * epochWeight 3 genicOneFiveEpochGrid (rates i) e := by
    apply sum_congr rfl
    intro e he
    rw [hweight e (by have := mem_range.mp he; omega)]
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  have hsolution := congrFun (response_estimatedFiveEpochSize a) i
  rw [← hsolution]
  change 1 / (rates i : ℝ) *
      (∑ e : Fin 4, b e.val * epochWeight 3 genicOneFiveEpochGrid (rates i) e.val) =
      ∑ e : Fin 4, (epochWeight 3 genicOneFiveEpochGrid (rates i) e.val / (rates i : ℝ)) *
        estimatedFiveEpochSize a e
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hb' : b j.val = estimatedFiveEpochSize a j := dite_eq_left j.isLt
  rw [hb']
  ring

end Rhone.Statistics.Identifiability
