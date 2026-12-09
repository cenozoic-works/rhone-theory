/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsMomentCone

/-! # An explicit finite neutral mean match for the five-sample genic exponent 3.97 -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Finset Matrix MeasureTheory
open scoped Interval NNReal

private theorem cubic_exp_integral (s u v w z : ℝ) (hs : s ≠ 0) :
    (∫ x in (0 : ℝ)..1,
      (u * x ^ 3 + v * x ^ 2 + w * x + z) * (Real.exp s - Real.exp (s * x))) =
      (u / 4 + v / 3 + w / 2 + z -
        ((u + v + w + z) / s - (3 * u + 2 * v + w) / s ^ 2 +
          (6 * u + 2 * v) / s ^ 3 - 6 * u / s ^ 4)) * Real.exp s +
        (z / s - w / s ^ 2 + 2 * v / s ^ 3 - 6 * u / s ^ 4) := by
  let P (x : ℝ) := u * x ^ 3 + v * x ^ 2 + w * x + z
  let P₁ (x : ℝ) := 3 * u * x ^ 2 + 2 * v * x + w
  let P₂ (x : ℝ) := 6 * u * x + 2 * v
  let Q (x : ℝ) := P x / s - P₁ x / s ^ 2 + P₂ x / s ^ 3 - 6 * u / s ^ 4
  let G (x : ℝ) := (u / 4) * x ^ 4 + (v / 3) * x ^ 3 + (w / 2) * x ^ 2 + z * x
  have hd (x : ℝ) :
      HasDerivAt (fun t => Real.exp s * G t - Q t * Real.exp (s * t))
        (P x * (Real.exp s - Real.exp (s * x))) x := by
    have hi := hasDerivAt_id x
    have hP : HasDerivAt P (P₁ x) x := by
      convert (((((hi.pow 3).const_mul u).add ((hi.pow 2).const_mul v)).add
        (hi.const_mul w)).add_const z) using 1
      · rfl
      · norm_num [P₁]
        ring
    have hP₁ : HasDerivAt P₁ (P₂ x) x := by
      convert ((((hi.pow 2).const_mul (3 * u)).add (hi.const_mul (2 * v))).add_const w) using 1
      · rfl
      · norm_num [P₂]
        ring
    have hP₂ : HasDerivAt P₂ (6 * u) x := by
      convert (hi.const_mul (6 * u)).add_const (2 * v) using 1
      · rfl
      · ring
    have hG : HasDerivAt G (P x) x := by
      convert (((((hi.pow 4).const_mul (u / 4)).add ((hi.pow 3).const_mul (v / 3))).add
        ((hi.pow 2).const_mul (w / 2))).add (hi.const_mul z)) using 1
      · rfl
      · norm_num [P]
        ring
    have hQ : HasDerivAt Q (P₁ x / s - P₂ x / s ^ 2 + 6 * u / s ^ 3) x :=
      (((hP.div_const s).sub (hP₁.div_const (s ^ 2))).add (hP₂.div_const (s ^ 3))).sub_const _
    have hE : HasDerivAt (fun t => Real.exp (s * t)) (s * Real.exp (s * x)) x := by
      simpa only [id, mul_one, mul_comm] using (hi.const_mul s).exp
    convert (hG.const_mul (Real.exp s)).sub (hQ.mul hE) using 1
    dsimp [Q]
    field_simp [hs]
    ring
  change (∫ x in (0 : ℝ)..1, P x * (Real.exp s - Real.exp (s * x))) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; unfold P; fun_prop)]
  norm_num [G, Q, P, P₁, P₂]
  ring

private theorem genic_scaled_bin_exp (s : ℝ) (hs : 0 < s) (i : ℕ) :
    (Real.exp s - 1) * genicPrfBin s 5 i =
      ∫ x in (0 : ℝ)..1, ((5 : ℕ).choose i : ℝ) *
        (x ^ (i - 1) * (1 - x) ^ (5 - i - 1)) * (Real.exp s - Real.exp (s * x)) := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hd : 1 - Real.exp (-s) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  unfold genicPrfBin
  simp only [ite_eq_right hs.ne']
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have hex : Real.exp (-s * (1 - x)) = Real.exp (s * x) / Real.exp s := by
    rw [show -s * (1 - x) = s * x + -s by ring, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  dsimp only
  rw [hex, Real.exp_neg]
  have hn : Real.exp s - 1 ≠ 0 := (sub_pos.mpr he).ne'
  field_simp [hn]

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
noncomputable def fiveNearEdgeGenicExponent : ℝ := 397 / 100

private theorem witness_pos : 0 < fiveNearEdgeGenicExponent := by
  norm_num [fiveNearEdgeGenicExponent]

private theorem genic_near_edge_scaled_bins :
    let e := Real.exp fiveNearEdgeGenicExponent
    let p := genicPrfBin fiveNearEdgeGenicExponent 5
    (e - 1) * p 1 = 5 * (22440596881 * e + 55869389200) / 99362387524 ∧
    (e - 1) * p 2 = 5 * (22512596881 * e - 45169080000) / 149043581286 ∧
    (e - 1) * p 3 = 5 * (17783516881 * e + 16728000000) / 149043581286 ∧
    (e - 1) * p 4 = 15 * (3865789227 * e - 800000000) / 99362387524 := by
  let s := fiveNearEdgeGenicExponent
  have h₁ := cubic_exp_integral s (-5) 15 (-15) 5 witness_pos.ne'
  have h₂ := cubic_exp_integral s 10 (-20) 10 0 witness_pos.ne'
  have h₃ := cubic_exp_integral s (-10) 10 0 0 witness_pos.ne'
  have h₄ := cubic_exp_integral s 5 0 0 0 witness_pos.ne'
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genic_scaled_bin_exp _ witness_pos]
    refine Eq.trans ?_ (h₁.trans (by norm_num [s, fiveNearEdgeGenicExponent]; ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
    norm_num [Nat.choose]
    ring
  · rw [genic_scaled_bin_exp _ witness_pos]
    refine Eq.trans ?_ (h₂.trans (by norm_num [s, fiveNearEdgeGenicExponent]; ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
    norm_num [Nat.choose]
    ring
  · rw [genic_scaled_bin_exp _ witness_pos]
    refine Eq.trans ?_ (h₃.trans (by norm_num [s, fiveNearEdgeGenicExponent]; ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
    norm_num [Nat.choose]
    ring
  · rw [genic_scaled_bin_exp _ witness_pos]
    refine Eq.trans ?_ (h₄.trans (by norm_num [s, fiveNearEdgeGenicExponent]; ring))
    apply intervalIntegral.integral_congr
    intro x _
    apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
    norm_num [Nat.choose]

private theorem witness_exp_bounds : 52 < Real.exp fiveNearEdgeGenicExponent ∧
    Real.exp fiveNearEdgeGenicExponent < 53 := by
  let x : ℝ := 97 / 100
  have hx : 0 ≤ x := by norm_num [x]
  have hlo : (26 / 10 : ℝ) < Real.exp x := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg hx 7)
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hhi : Real.exp x < (2638 / 1000 : ℝ) := by
    apply lt_of_le_of_lt
      (Real.exp_bound' hx (show x ≤ 1 by norm_num [x]) (show 0 < 10 by decide))
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have heₗ : (2718 / 1000 : ℝ) < Real.exp 1 :=
    (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hep := pow_lt_pow_left₀ heₗ (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hep' := pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by decide : (3 : ℕ) ≠ 0)
  rw [show fiveNearEdgeGenicExponent = (3 : ℕ) * 1 + x by norm_num [fiveNearEdgeGenicExponent, x],
    Real.exp_add, Real.exp_nat_mul]
  constructor
  · calc
      _ < (2718 / 1000 : ℝ) ^ 3 * (26 / 10) := by norm_num
      _ < _ := mul_lt_mul'' hep hlo (by positivity) (by positivity)
  · calc
      _ < (2.7182818286 : ℝ) ^ 3 * (2638 / 1000) :=
        mul_lt_mul'' hep' hhi (by positivity) (by positivity)
      _ < _ := by norm_num

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveNearEdgeCutoff (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then 217 / 250 else if j = 2 then 108 / 125 else 1 / 500

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveNearEdgeGrid (j : ℕ) : ℝ := -Real.log (fiveNearEdgeCutoff j)

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveNearEdgeSizeNumerators (e : ℝ) : Fin 4 → ℝ :=
  ![8 * (13188137150942816638419369986127490703179325 -
      247460227215756930747112829428577022530061 * e) / 701353571292889264694462516803925066393931,
    8 * (58030169248357598347935661996125414816315051163 * e -
      1918792028456688939198449257280840291279104316475) /
        1996966148856096006059284622467078883740610627,
    (27407310241731226857773680181963703630851457671800 -
      516395786346397888830171636199625722267511636629 * e) /
        911321375460328989118113535358799881179979837898,
    (6984118902793491636733065368181465257345623 * e -
      71094242588846373455115483671804869947826600) / 9786014272645202947415581932621504361074]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def fiveNearEdgeSize (j : ℕ) : ℝ :=
  if h : j < 4 then
    fiveNearEdgeSizeNumerators (Real.exp fiveNearEdgeGenicExponent) ⟨j, h⟩ /
      (Real.exp fiveNearEdgeGenicExponent - 1)
  else 1

private theorem size_pos (j : ℕ) : 0 < fiveNearEdgeSize j := by
  have hpos (i : Fin 4) :
      0 < fiveNearEdgeSizeNumerators (Real.exp fiveNearEdgeGenicExponent) i := by
    fin_cases i <;> norm_num [fiveNearEdgeSizeNumerators] <;>
      linarith only [witness_exp_bounds.1, witness_exp_bounds.2]
  unfold fiveNearEdgeSize
  split_ifs
  · exact div_pos (hpos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr witness_pos))
  · norm_num

private theorem cutoff_pos (j : ℕ) : 0 < fiveNearEdgeCutoff j := by
  unfold fiveNearEdgeCutoff
  split_ifs <;> norm_num

private theorem grid_lt (e : ℕ) (he : e < 3) :
    fiveNearEdgeGrid e < fiveNearEdgeGrid (e + 1) := by
  apply neg_lt_neg
  apply Real.log_lt_log (cutoff_pos (e + 1))
  interval_cases e <;> norm_num [fiveNearEdgeCutoff]

private theorem grid_zero : fiveNearEdgeGrid 0 = 0 := by
  norm_num [fiveNearEdgeGrid, fiveNearEdgeCutoff]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem fiveNearEdgeEpochSchedule :
    IsEpochSchedule 3 (gridChangePoint fiveNearEdgeGrid fiveNearEdgeSize) fiveNearEdgeSize :=
  isEpochSchedule_gridChangePoint grid_lt (fun e _ => size_pos e)

private theorem exp_grid (r j : ℕ) :
    Real.exp (-((r : ℝ) * fiveNearEdgeGrid j)) = (fiveNearEdgeCutoff j) ^ r := by
  unfold fiveNearEdgeGrid
  rw [show -((r : ℝ) * -Real.log (fiveNearEdgeCutoff j)) =
      (r : ℝ) * Real.log (fiveNearEdgeCutoff j) by ring, Real.exp_nat_mul,
    Real.exp_log (cutoff_pos j)]

private def rates : Fin 4 → ℕ := ![1, 3, 6, 10]

private noncomputable def targetNumerators (e : ℝ) : Fin 4 → ℝ :=
  ![2 * (297 * e + 100) / 397,
    200 * (197 * e + 597) / 157609,
    (27105373 * e + 273665400) / 187712319,
    200 * (3462673 * e + 455158873) / 24840596881]

private theorem witness_clock (i : Fin 4) :
    (Real.exp fiveNearEdgeGenicExponent - 1) * clockLaplace
      (piecewiseSize 3 (gridChangePoint fiveNearEdgeGrid fiveNearEdgeSize) fiveNearEdgeSize)
        (rates i) = targetNumerators (Real.exp fiveNearEdgeGenicExponent) i := by
  have hr (i : Fin 4) : 0 < (rates i : ℝ) := by fin_cases i <;> norm_num [rates]
  have he := (sub_pos.mpr (Real.one_lt_exp_iff.mpr witness_pos)).ne'
  rw [clockLaplace_piecewiseSize fiveNearEdgeEpochSchedule (hr i)]
  have hweight :
      (∑ j ∈ range (3 + 1), fiveNearEdgeSize j *
        epochWeight 3 (epochIntensity (gridChangePoint fiveNearEdgeGrid fiveNearEdgeSize)
          fiveNearEdgeSize) (rates i) j) =
      ∑ j ∈ range (3 + 1), fiveNearEdgeSize j *
        epochWeight 3 fiveNearEdgeGrid (rates i) j := by
    apply sum_congr rfl
    intro j hj
    rw [epochWeight_congr (fun _ h => epochIntensity_gridChangePoint grid_zero
      (fun k _ => size_pos k) h) (rates i) (by have := mem_range.mp hj; omega)]
  rw [hweight]
  rw [show (3 + 1 : ℕ) = 4 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, epochWeight]
  norm_num only [Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]
  rw [exp_grid (rates i) 0, exp_grid (rates i) 1, exp_grid (rates i) 2, exp_grid (rates i) 3]
  fin_cases i <;>
    norm_num [rates, fiveNearEdgeCutoff, fiveNearEdgeSize, fiveNearEdgeSizeNumerators,
      targetNumerators] <;>
    field_simp [he] <;> ring

/-- Source: sawyer_hartl1992, eq. (11)–(12); wakeley2009, sec. 3.2. -/
theorem genicPrf_five_near_edge_explicit_epoch_match :
    let ν := piecewiseSize 3 (gridChangePoint fiveNearEdgeGrid fiveNearEdgeSize) fiveNearEdgeSize
    ∀ i, 0 < i → i < 5 →
      (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν 1) =
        genicPrfBin fiveNearEdgeGenicExponent 5 i := by
  let ν := piecewiseSize 3 (gridChangePoint fiveNearEdgeGrid fiveNearEdgeSize) fiveNearEdgeSize
  have hs := fiveNearEdgeEpochSchedule
  have hν := isSizeFunction_piecewiseSize hs
  have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
    (show (0 : ℝ) < 1 by norm_num)).1
  simp only [one_mul] at hI
  have h₁ := witness_clock 0
  have h₃ := witness_clock 1
  have h₆ := witness_clock 2
  have h₁₀ := witness_clock 3
  norm_num [rates, targetNumerators] at h₁ h₃ h₆ h₁₀
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := genic_near_edge_scaled_bins
  obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ := variableSizeMarkedLaw_five_bin_formulas hν hI (1 : ℝ≥0)
  simp only [NNReal.coe_one, one_mul] at hm₁ hm₂ hm₃ hm₄
  change ∀ i, 0 < i → i < 5 →
    (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 ν 1) =
      genicPrfBin fiveNearEdgeGenicExponent 5 i
  intro i hi hin
  apply (mul_left_cancel₀ (show Real.exp fiveNearEdgeGenicExponent - 1 ≠ 0 from
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr witness_pos)).ne'))
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl
  · rw [hm₁, hp₁]
    linarith only [h₁, h₃, h₆, h₁₀]
  · rw [hm₂, hp₂]
    linarith only [h₁, h₃, h₆, h₁₀]
  · rw [hm₃, hp₃]
    linarith only [h₁, h₃, h₆, h₁₀]
  · rw [hm₄, hp₄]
    linarith only [h₁, h₃, h₆, h₁₀]

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicPrf_five_near_edge_matches_and_exponent_four_separates :
    (∃ (K : ℕ) (b c : ℕ → ℝ), IsEpochSchedule K b c ∧
      ∀ i, 0 < i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize K b c) 1) =
          genicPrfBin (397 / 100) 5 i) ∧
    ¬ (∃ (K : ℕ) (b c : ℕ → ℝ), IsEpochSchedule K b c ∧
      ∀ i, 0 < i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize K b c) 1) =
          genicPrfBin 4 5 i) := by
  constructor
  · exact ⟨3, _, _, fiveNearEdgeEpochSchedule, genicPrf_five_near_edge_explicit_epoch_match⟩
  · rintro ⟨K, b, c, hs, hm⟩
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
      (show (0 : ℝ) < 1 by norm_num)).1
    simp only [one_mul] at hI
    apply genicPrf_four_exponent_separates_of_five_le le_rfl (isSizeFunction_piecewiseSize hs)
      hI (by norm_num : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ) < 1)
    simpa using hm

private noncomputable def tangentP (x : ℝ) : ℝ :=
  -22020096 * x ^ 3 + 22273664 * x ^ 2 - 5046382 * x + 245111

private noncomputable def tangentA (a : ℝ) : ℝ :=
  -1075648 / 3 * a ^ 4 + 4547703 * a ^ 3 - 26559342 * a ^ 2 + 87573248 * a - 132120576

private noncomputable def tangentB (a : ℝ) : ℝ :=
  245111 * a ^ 3 + 5046382 * a ^ 2 + 44547328 * a + 132120576

private theorem scaled_tangent_exp_integral (a : ℝ) (ha : 0 < a) :
    (Real.exp a - 1) * 262144 *
      fiveSpectrumTangent (7 / 8) (genicPrfBin a 5 1) (genicPrfBin a 5 2)
        (genicPrfBin a 5 3) (genicPrfBin a 5 4) =
      ∫ x in (0 : ℝ)..1, tangentP x * (Real.exp a - Real.exp (a * x)) := by
  let d : ℝ := Real.exp a - 1
  let f (i : ℕ) (x : ℝ) := ((5 : ℕ).choose i : ℝ) * (x ^ (i - 1) * (1 - x) ^ (5 - i - 1)) *
    (Real.exp a - Real.exp (a * x))
  have hscale (i : ℕ) : d * genicPrfBin a 5 i = ∫ x in (0 : ℝ)..1, f i x :=
    genic_scaled_bin_exp a ha i
  have hlin (p q r s : ℝ) : d * 262144 * fiveSpectrumTangent (7 / 8) p q r s =
      (245111 / 5) * (d * p) - (4311049 / 10) * (d * q) +
        (12916233 / 10) * (d * r) - (4547703 / 5) * (d * s) := by
    unfold fiveSpectrumTangent
    ring
  change d * 262144 * fiveSpectrumTangent (7 / 8) (genicPrfBin a 5 1) (genicPrfBin a 5 2)
    (genicPrfBin a 5 3) (genicPrfBin a 5 4) = _
  rw [hlin, hscale 1, hscale 2, hscale 3, hscale 4]
  let A (x : ℝ) := (245111 / 5) * f 1 x
  let B (x : ℝ) := (4311049 / 10) * f 2 x
  let C (x : ℝ) := (12916233 / 10) * f 3 x
  let D (x : ℝ) := (4547703 / 5) * f 4 x
  have hA : IntervalIntegrable A volume 0 1 :=
    (by unfold A f; fun_prop : Continuous A).intervalIntegrable _ _
  have hB : IntervalIntegrable B volume 0 1 :=
    (by unfold B f; fun_prop : Continuous B).intervalIntegrable _ _
  have hC : IntervalIntegrable C volume 0 1 :=
    (by unfold C f; fun_prop : Continuous C).intervalIntegrable _ _
  have hD : IntervalIntegrable D volume 0 1 :=
    (by unfold D f; fun_prop : Continuous D).intervalIntegrable _ _
  simp_rw [← intervalIntegral.integral_const_mul]
  change (∫ x in (0 : ℝ)..1, A x) - (∫ x in (0 : ℝ)..1, B x) +
    (∫ x in (0 : ℝ)..1, C x) - (∫ x in (0 : ℝ)..1, D x) = _
  rw [← intervalIntegral.integral_sub hA hB,
    ← intervalIntegral.integral_add (hA.sub hB) hC,
    ← intervalIntegral.integral_sub ((hA.sub hB).add hC) hD]
  apply intervalIntegral.integral_congr
  intro x _
  norm_num [A, B, C, D, f, Nat.choose, tangentP]
  ring

private theorem tangent_exp_integral_exact (a : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, tangentP x * (Real.exp a - Real.exp (a * x))) =
      (tangentA a * Real.exp a + tangentB a) / a ^ 4 := by
  rw [show (fun x => tangentP x * (Real.exp a - Real.exp (a * x))) =
    (fun x : ℝ => ((-22020096) * x ^ 3 + 22273664 * x ^ 2 - 5046382 * x + 245111) *
      (Real.exp a - Real.exp (a * x))) by rfl]
  have h := cubic_exp_integral a (-22020096) 22273664 (-5046382) 245111 ha.ne'
  simp only [sub_eq_add_neg, neg_mul] at h ⊢
  rw [h]
  unfold tangentA tangentB
  field_simp [ha.ne']
  ring

private theorem tangent_polynomial_negative {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * tangentA (t + 797 / 200) + (100 / 5377) * tangentB (t + 797 / 200) < 0 := by
  have hf : (1 + t) * tangentA (t + 797 / 200) + (100 / 5377) * tangentB (t + 797 / 200) =
      -(1075648 / 3 * t ^ 5 + 114459203 / 75 * t ^ 4 + 606334610691773 / 80655000 * t ^ 3 +
        71221765395163129 / 16131000000 * t ^ 2 +
        12754533838766999647 / 3226200000000 * t + 2061668148771347 / 3226200000000) := by
    unfold tangentA tangentB
    ring
  rw [hf]
  exact neg_lt_zero.mpr (by positivity)

private theorem tangent_cutoff_exp_lower : (5377 / 100 : ℝ) < Real.exp (797 / 200) := by
  let x : ℝ := 197 / 200
  have hx : 0 ≤ x := by norm_num [x]
  have hsmall : (26772 / 10000 : ℝ) < Real.exp x := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg hx 8)
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hpow := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  rw [show (797 / 200 : ℝ) = (3 : ℕ) * 1 + x by norm_num [x], Real.exp_add, Real.exp_nat_mul]
  calc
    _ < (2.7182818283 : ℝ) ^ 3 * (26772 / 10000) := by norm_num
    _ < _ := mul_lt_mul'' hpow hsmall (by positivity) (by positivity)

private theorem tangent_numerator_negative {a : ℝ} (ha : 797 / 200 ≤ a) :
    tangentA a * Real.exp a + tangentB a < 0 := by
  let t := a - 797 / 200
  have ht : 0 ≤ t := sub_nonneg.mpr ha
  have he : a = t + 797 / 200 := by unfold t; ring
  have hB : 0 < tangentB a := by
    have hapos : 0 < a := (by norm_num : (0 : ℝ) < 797 / 200).trans_le ha
    unfold tangentB
    positivity
  have hs : (1 + t) * tangentA a + (100 / 5377) * tangentB a < 0 := by
    rw [he]
    exact tangent_polynomial_negative ht
  have hA : tangentA a < 0 := by
    by_contra! hnon
    have hsum := add_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + t) hnon)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 5377) hB.le)
    exact (not_lt_of_ge hsum) hs
  have heb : (5377 / 100 : ℝ) * (1 + t) < Real.exp a := by
    rw [he, Real.exp_add]
    calc
      _ < Real.exp (797 / 200) * (1 + t) :=
          mul_lt_mul_of_pos_right tangent_cutoff_exp_lower (by positivity)
      _ ≤ _ := by
        rw [mul_comm (Real.exp t)]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
  have hh := mul_lt_mul_of_neg_left heb hA
  linarith

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicPrf_five_tangent_negative_of_797_div_200_le {a : ℝ} (ha : 797 / 200 ≤ a) :
    fiveSpectrumTangent (7 / 8) (genicPrfBin a 5 1) (genicPrfBin a 5 2)
      (genicPrfBin a 5 3) (genicPrfBin a 5 4) < 0 := by
  have ha' : 0 < a := (by norm_num : (0 : ℝ) < 797 / 200).trans_le ha
  have hneg := div_neg_of_neg_of_pos (tangent_numerator_negative ha) (pow_pos ha' 4)
  rw [← tangent_exp_integral_exact a ha', ← scaled_tangent_exp_integral a ha'] at hneg
  have hp : 0 < (Real.exp a - 1) * 262144 :=
    mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha')) (by norm_num)
  exact ((mul_neg_iff.mp hneg).resolve_right (fun h' => (not_lt_of_ge hp.le) h'.1)).2

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_separates_of_797_div_200_le_of_five_le
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 797 / 200 ≤ a) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {θ : ℝ≥0} (hθ : 0 < θ) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) := by
  intro hm
  have h₅ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs a hm
  have h := variableSizeMarkedLaw_five_strict_tangent hν hI hθ (by norm_num : (0 : ℝ) < 7 / 8)
  dsimp only at h
  rw [h₅ 1 (by decide) (by decide), h₅ 2 (by decide) (by decide), h₅ 3 (by decide) (by decide),
    h₅ 4 (by decide) (by decide)] at h
  have hlin (q s p₁ p₂ p₃ p₄ : ℝ) :
      fiveSpectrumTangent q (s * p₁) (s * p₂) (s * p₃) (s * p₄) =
        s * fiveSpectrumTangent q p₁ p₂ p₃ p₄ := by unfold fiveSpectrumTangent; ring
  rw [hlin] at h
  exact (not_lt_of_ge h.le)
    (mul_neg_of_pos_of_neg hθs (genicPrf_five_tangent_negative_of_797_div_200_le ha))

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
def positiveFiveGenicEpochOverlap : Set ℝ :=
  {a | 0 < a ∧ ∃ (K : ℕ) (c b : ℕ → ℝ), IsEpochSchedule K c b ∧
    ∀ i, 0 < i → i < 5 →
      (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize K c b) 1) =
        genicPrfBin a 5 i}

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem positive_five_genic_epoch_overlap_sup_bracket :
    (397 / 100 : ℝ) ≤ sSup positiveFiveGenicEpochOverlap ∧
      sSup positiveFiveGenicEpochOverlap ≤ 797 / 200 := by
  have hlo : (397 / 100 : ℝ) ∈ positiveFiveGenicEpochOverlap :=
    ⟨by norm_num, genicPrf_five_near_edge_matches_and_exponent_four_separates.1⟩
  have hlt (a : ℝ) (ha : a ∈ positiveFiveGenicEpochOverlap) : a < 797 / 200 := by
    by_contra! hn
    obtain ⟨_, K, c, b, hs, hm⟩ := ha
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs
      (show (0 : ℝ) < 1 by norm_num)).1
    simp only [one_mul] at hI
    apply genicPrf_separates_of_797_div_200_le_of_five_le le_rfl hn
      (isSizeFunction_piecewiseSize hs) hI (by norm_num : (0 : ℝ≥0) < 1)
      (by norm_num : (0 : ℝ) < 1)
    simpa using hm
  have hup : (797 / 200 : ℝ) ∈ upperBounds positiveFiveGenicEpochOverlap :=
    fun a ha => (hlt a ha).le
  exact ⟨le_csSup ⟨_, hup⟩ hlo, csSup_le ⟨_, hlo⟩ hup⟩

private noncomputable def scaledGenicClockA (s e : ℝ) : ℝ :=
  2 * e * s ^ 4 - 2 * e * s ^ 3 + 2 * s ^ 3

private noncomputable def scaledGenicClockB (s e : ℝ) : ℝ :=
  2 * e * s ^ 3 - 4 * e * s ^ 2 + 2 * s ^ 3 + 4 * s ^ 2

private noncomputable def scaledGenicClockC (s e : ℝ) : ℝ :=
  e * s ^ 4 / 3 - 2 * e * s ^ 3 + 10 * e * s ^ 2 - 20 * e * s +
    2 * s ^ 3 + 10 * s ^ 2 + 20 * s

private noncomputable def scaledGenicClockD (s e : ℝ) : ℝ :=
  2 * e * s ^ 3 - 18 * e * s ^ 2 + 84 * e * s - 168 * e + 2 * s ^ 3 + 18 * s ^ 2 + 84 * s + 168

private theorem genic_scaled_five_clock (s : ℝ) (hs : 0 < s) :
    let e := Real.exp s
    let k := (e - 1) * s ^ 4
    let p := genicPrfBin s 5
    k * ((2 * p 1 + 3 * p 2 + 3 * p 3 + 2 * p 4) / 5) = scaledGenicClockA s e ∧
    k * ((2 * p 1 + p 2 - p 3 - 2 * p 4) / 5) = scaledGenicClockB s e ∧
    k * ((2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5) = scaledGenicClockC s e ∧
    k * ((2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5) = scaledGenicClockD s e := by
  let e := Real.exp s
  let k := (e - 1) * s ^ 4
  let p := genicPrfBin s 5
  have h₁ : k * p 1 = 5 * e * s ^ 4 / 4 - 30 * e + 5 * s ^ 3 + 15 * s ^ 2 + 30 * s + 30 := by
    rw [show k * p 1 = s ^ 4 * ((e - 1) * p 1) by unfold k; ring, genic_scaled_bin_exp _ hs]
    have h := cubic_exp_integral s (-5) 15 (-15) 5 hs.ne'
    rw [show (∫ x in (0 : ℝ)..1, ((5 : ℕ).choose 1 : ℝ) *
          (x ^ (1 - 1) * (1 - x) ^ (5 - 1 - 1)) * (e - Real.exp (s * x))) = _ from
      (intervalIntegral.integral_congr (fun x _ => by
        apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
        norm_num [Nat.choose]
        ring)).trans h]
    field_simp [hs.ne']
    ring
  have h₂ : k * p 2 = 5 * e * s ^ 4 / 6 - 20 * e * s + 60 * e - 10 * s ^ 2 - 40 * s - 60 := by
    rw [show k * p 2 = s ^ 4 * ((e - 1) * p 2) by unfold k; ring, genic_scaled_bin_exp _ hs]
    have h := cubic_exp_integral s 10 (-20) 10 0 hs.ne'
    rw [show (∫ x in (0 : ℝ)..1, ((5 : ℕ).choose 2 : ℝ) *
          (x ^ (2 - 1) * (1 - x) ^ (5 - 2 - 1)) * (e - Real.exp (s * x))) = _ from
      (intervalIntegral.integral_congr (fun x _ => by
        apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
        norm_num [Nat.choose]
        ring)).trans h]
    field_simp [hs.ne']
    ring
  have h₃ : k * p 3 = 5 * e * s ^ 4 / 6 - 10 * e * s ^ 2 + 40 * e * s - 60 * e + 20 * s + 60 := by
    rw [show k * p 3 = s ^ 4 * ((e - 1) * p 3) by unfold k; ring, genic_scaled_bin_exp _ hs]
    have h := cubic_exp_integral s (-10) 10 0 0 hs.ne'
    rw [show (∫ x in (0 : ℝ)..1, ((5 : ℕ).choose 3 : ℝ) *
          (x ^ (3 - 1) * (1 - x) ^ (5 - 3 - 1)) * (e - Real.exp (s * x))) = _ from
      (intervalIntegral.integral_congr (fun x _ => by
        apply congrArg (fun v : ℝ => v * (Real.exp s - Real.exp (s * x)))
        norm_num [Nat.choose]
        ring)).trans h]
    field_simp [hs.ne']
    ring
  have h₄ : k * p 4 =
      5 * e * s ^ 4 / 4 - 5 * e * s ^ 3 + 15 * e * s ^ 2 - 30 * e * s + 30 * e - 30 := by
    rw [show k * p 4 = s ^ 4 * ((e - 1) * p 4) by unfold k; ring, genic_scaled_bin_exp _ hs]
    have h := cubic_exp_integral s 5 0 0 0 hs.ne'
    rw [show (∫ x in (0 : ℝ)..1, ((5 : ℕ).choose 4 : ℝ) *
          (x ^ (4 - 1) * (1 - x) ^ (5 - 4 - 1)) * (e - Real.exp (s * x))) = _ from
      (intervalIntegral.integral_congr (fun x _ => by norm_num [e, Nat.choose])).trans h]
    field_simp [hs.ne']
    ring
  change _ * ((2 * p 1 + 3 * p 2 + 3 * p 3 + 2 * p 4) / 5) = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold scaledGenicClockA
    linear_combination (2 * h₁ + 3 * h₂ + 3 * h₃ + 2 * h₄) / 5
  · unfold scaledGenicClockB
    linear_combination (2 * h₁ + h₂ - h₃ - 2 * h₄) / 5
  · unfold scaledGenicClockC
    linear_combination (2 * h₁ - 2 * h₂ - 2 * h₃ + 2 * h₄) / 5
  · unfold scaledGenicClockD
    linear_combination (2 * h₁ - 6 * h₂ + 6 * h₃ - 2 * h₄) / 5

private theorem principal_interior_of_near_boundary_bounds {b c d : ℝ}
    (hb : 17 / 100 < b) (hb' : b < 18 / 100)
    (hc : 11 / 100 < c) (hc' : c < 12 / 100)
    (hd : d < 7 / 100) (hdet : c ^ 7 < b ^ 4 * d ^ 3) :
    fiveClockPrincipalInterior b c d := by
  have hb0 : 0 < b := by linarith
  have hq : Real.sqrt b < 1 / 2 := by
    have h := Real.sqrt_lt_sqrt hb0.le (by linarith : b < (1 / 2 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hqc : Real.sqrt b ^ 5 < c :=
    (pow_lt_pow_left₀ hq (Real.sqrt_nonneg _) (by decide : (5 : ℕ) ≠ 0)).trans (by linarith)
  obtain ⟨s, t, wL, wU, hs, hsq, hqt, ht, hwL, hwL', hwU, hwU', hbL, hcL, hbU, hcU⟩ :=
    exists_five_clock_principal_pairs hb0 (by linarith) hqc (by linarith)
  have hst := hsq.trans hqt
  refine ⟨s, t, wL, wU, hs, hst, ht, hwL, hwL', hwU, hwU', hbL, hcL, hbU, hcU, ?_, ?_⟩
  · have he : c ^ 7 = b ^ 4 * (wL * t ^ 9) ^ 3 := by rw [← hbL, ← hcL]; ring
    have hh := lt_of_mul_lt_mul_left (he ▸ hdet) (pow_nonneg hb0.le 4)
    exact (Odd.strictMono_pow (by decide : Odd (3 : ℕ))).lt_iff_lt.mp hh
  · have hs1 := hst.trans ht
    have hbound : s ^ 2 * (1 - b) ≤ b - c := by
      rw [← hbU, ← hcU]
      have he : wU * s ^ 2 + (1 - wU) - (wU * s ^ 5 + (1 - wU)) -
          s ^ 2 * (1 - (wU * s ^ 2 + (1 - wU))) = wU * s ^ 4 * (1 - s) := by ring
      have hh : 0 ≤ wU * s ^ 4 * (1 - s) :=
        mul_nonneg (mul_nonneg hwU.le (pow_nonneg hs.le 4)) (sub_nonneg.mpr hs1.le)
      linarith only [he, hh]
    have hs2 : s ^ 2 < 9 / 100 := by
      have hh : (9 / 100 : ℝ) * (1 - b) > b - c := by linarith
      exact lt_of_mul_lt_mul_right (hbound.trans_lt hh) (by linarith : 0 ≤ 1 - b)
    have hh := mul_le_of_le_one_left (pow_nonneg hs.le 2) hwU'.le
    have hh' := mul_nonneg hwU.le (pow_nonneg hs.le 9)
    linarith only [hs2, hh, hh', hb, hd, hbU]

private noncomputable def expSeries14 (x : ℝ) : ℝ :=
  ∑ n ∈ range 14, x ^ n / n.factorial

private theorem exp3add_lower {x L : ℝ} (hx : 0 ≤ x) (hf : 0 < expSeries14 x)
    (hL : L ≤ (2.7182818283 : ℝ) ^ 3 * expSeries14 x) :
    L < Real.exp (3 + x) := by
  have hpow := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hsum := Real.sum_le_exp_of_nonneg hx 14
  rw [Real.exp_add, show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  exact hL.trans_lt ((mul_lt_mul_of_pos_right hpow hf).trans_le
    (mul_le_mul_of_nonneg_left hsum (pow_nonneg (Real.exp_pos _).le 3)))

private theorem exp3add_upper {x L : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hL : (2.7182818286 : ℝ) ^ 3 *
      (expSeries14 x + x ^ 14 * (14 + 1) / ((Nat.factorial 14 : ℝ) * 14)) ≤ L) :
    Real.exp (3 + x) < L := by
  have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le
    (by decide : (3 : ℕ) ≠ 0)
  have hs := Real.exp_bound' hx hx₁ (show 0 < 14 by decide)
  rw [Real.exp_add, show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  apply lt_of_lt_of_le _ hL
  calc
    _ < (2.7182818286 : ℝ) ^ 3 * Real.exp x := mul_lt_mul_of_pos_right hpow (Real.exp_pos _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

private theorem exp_inside_bounds :
    (53.4047663 : ℝ) < Real.exp 3.9779 ∧ Real.exp 3.9779 < 53.4047665 := by
  rw [show (3.9779 : ℝ) = 3 + 0.9779 by norm_num]
  constructor
  · apply exp3add_lower (by norm_num)
    · norm_num [expSeries14, Finset.sum_range_succ, Nat.factorial]
    · norm_num [expSeries14, Finset.sum_range_succ, Nat.factorial]
  · apply exp3add_upper (by norm_num) (by norm_num)
    norm_num [expSeries14, Finset.sum_range_succ, Nat.factorial]

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem genicPrf_five_39779_div_10000_epoch_match :
    ∃ c a : ℕ → ℝ, IsEpochSchedule 6 c a ∧
      ∀ i, 0 < i → i < 5 →
        (∫ x, markedKingmanSfs 5 i x ∂variableSizeMarkedLaw 5 (piecewiseSize 6 c a) 1) =
          genicPrfBin 3.9779 5 i := by
  let s : ℝ := 3.9779
  let e := Real.exp s
  let k := (e - 1) * s ^ 4
  let A := scaledGenicClockA s e
  let B := scaledGenicClockB s e
  let C := scaledGenicClockC s e
  let D := scaledGenicClockD s e
  let p := genicPrfBin s 5
  have hs : 0 < s := by norm_num [s]
  have hk : 0 < k := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)) (pow_pos hs 4)
  have he₁ : 53.4047663 < e := exp_inside_bounds.1
  have he₂ : e < 53.4047665 := exp_inside_bounds.2
  have hA : 20146.702 < A ∧ A < 20146.704 := by
    norm_num [A, scaledGenicClockA, s]
    constructor <;> linarith only [he₁, he₂]
  have hB : 3532.0745 < B ∧ B < 3532.0749 := by
    norm_num [B, scaledGenicClockB, s]
    constructor <;> linarith only [he₁, he₂]
  have hC : 2299.7049 < C ∧ C < 2299.7053 := by
    norm_num [C, scaledGenicClockC, s]
    constructor <;> linarith only [he₁, he₂]
  have hD : 1297.7645 < D ∧ D < 1297.7649 := by
    norm_num [D, scaledGenicClockD, s]
    constructor <;> linarith only [he₁, he₂]
  have hA₀ : 0 < A := by linarith [hA.1]
  have hdet : C ^ 7 < B ^ 4 * D ^ 3 := by
    calc
      _ < (2299.7053 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ hC.2 (by linarith [hC.1]) (by decide)
      _ < (3532.0745 : ℝ) ^ 4 * (1297.7645 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := by gcongr <;> first | exact hB.1.le | exact hD.1.le
  have h : fiveClockPrincipalInterior (B / A) (C / A) (D / A) := by
    apply principal_interior_of_near_boundary_bounds
    · exact (lt_div_iff₀ hA₀).mpr (by linarith [hA.2, hB.1])
    · exact (div_lt_iff₀ hA₀).mpr (by linarith [hA.1, hB.2])
    · exact (lt_div_iff₀ hA₀).mpr (by linarith [hA.2, hC.1])
    · exact (div_lt_iff₀ hA₀).mpr (by linarith [hA.1, hC.2])
    · exact (div_lt_iff₀ hA₀).mpr (by linarith [hA.1, hD.2])
    · calc
        _ = C ^ 7 / A ^ 7 := div_pow C A 7
        _ < (B ^ 4 * D ^ 3) / A ^ 7 := div_lt_div_of_pos_right hdet (pow_pos hA₀ 7)
        _ = _ := by rw [div_pow, div_pow]; field_simp [hA₀.ne']
  obtain ⟨h₁, h₂, h₃, h₄⟩ := genic_scaled_five_clock s hs
  set a₀ := (2 * p 1 + 3 * p 2 + 3 * p 3 + 2 * p 4) / 5
  set b₀ := (2 * p 1 + p 2 - p 3 - 2 * p 4) / 5
  set c₀ := (2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5
  set d₀ := (2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5
  change k * a₀ = A at h₁
  change k * b₀ = B at h₂
  change k * c₀ = C at h₃
  change k * d₀ = D at h₄
  have ha₀ : 0 < a₀ := pos_of_mul_pos_right (h₁ ▸ hA₀) hk.le
  have hrat (x : ℝ) : k * x / (k * a₀) = x / a₀ := by
    field_simp [hk.ne', ha₀.ne']
  rw [← h₁, ← h₂, ← h₃, ← h₄, hrat, hrat, hrat] at h
  obtain ⟨c, a, hSched, hA', hB', hC', hD'⟩ := exists_positive_seven_epochs_five_clock ha₀ h
  have hI := (integral_exp_neg_cumIntensity_piecewiseSize hSched (by norm_num : (0 : ℝ) < 1)).1
  simp only [one_mul] at hI
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ :=
    variableSizeMarkedLaw_five_bin_formulas (isSizeFunction_piecewiseSize hSched) hI 1
  simp only [NNReal.coe_one, one_mul, hA', hB', hC', hD'] at hp₁ hp₂ hp₃ hp₄
  refine ⟨c, a, hSched, ?_⟩
  intro i hi hin
  change _ = p i
  interval_cases i <;> first
    | rw [hp₁]; unfold a₀ b₀ c₀ d₀; ring
    | rw [hp₂]; unfold a₀ b₀ c₀ d₀; ring
    | rw [hp₃]; unfold a₀ b₀ c₀ d₀; ring
    | rw [hp₄]; unfold a₀ b₀ c₀ d₀; ring

private noncomputable def sharpNode : ℝ := 3467 / 4000

private noncomputable def sharpExpCoeff (s : ℝ) : ℝ :=
  4 * sharpNode ^ 7 * (2 * s ^ 3 - 4 * s ^ 2) -
    7 * sharpNode ^ 4 * (s ^ 4 / 3 - 2 * s ^ 3 + 10 * s ^ 2 - 20 * s) +
    3 * (2 * s ^ 3 - 18 * s ^ 2 + 84 * s - 168)

private noncomputable def sharpRem (s : ℝ) : ℝ :=
  4 * sharpNode ^ 7 * (2 * s ^ 3 + 4 * s ^ 2) -
    7 * sharpNode ^ 4 * (2 * s ^ 3 + 10 * s ^ 2 + 20 * s) +
    3 * (2 * s ^ 3 + 18 * s ^ 2 + 84 * s + 168)

private theorem sharpRem_pos {s : ℝ} (hs : 0 < s) : 0 < sharpRem s := by
  have h : sharpRem s =
      (2127070145836129622547523 / 2048000000000000000000000) * s ^ 3 +
      (20862003498425401622547523 / 1024000000000000000000000) * s ^ 2 +
      (2214222223024553 / 12800000000000) * s + 504 := by
    unfold sharpRem sharpNode
    ring
  rw [h]
  positivity

private theorem exp_outside_lower : (53.4053004 : ℝ) < Real.exp 3.97791 := by
  rw [show (3.97791 : ℝ) = 3 + 0.97791 by norm_num]
  apply exp3add_lower (by norm_num)
  · norm_num [expSeries14, Finset.sum_range_succ, Nat.factorial]
  · norm_num [expSeries14, Finset.sum_range_succ, Nat.factorial]

private theorem sharp_exp_affine_negative {t : ℝ} (ht : 0 ≤ t) :
    53.4053004 * (1 + t) * sharpExpCoeff (t + 3.97791) + sharpRem (t + 3.97791) < 0 := by
  unfold sharpExpCoeff sharpRem sharpNode
  ring_nf
  nlinarith only [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]

private theorem sharp_exp_numerator_negative {s : ℝ} (hs : 3.97791 ≤ s) :
    sharpExpCoeff s * Real.exp s + sharpRem s < 0 := by
  let t := s - 3.97791
  have ht : 0 ≤ t := sub_nonneg.mpr hs
  have he : s = t + 3.97791 := by unfold t; ring
  have hp : 0 < sharpRem s := sharpRem_pos ((by norm_num : (0 : ℝ) < 3.97791).trans_le hs)
  have hn := sharp_exp_affine_negative ht
  rw [← he] at hn
  have hm : 0 < (53.4053004 : ℝ) * (1 + t) := by positivity
  have hj : sharpExpCoeff s < 0 := by
    by_contra! hj
    linarith only [hn, hp, mul_nonneg hm.le hj]
  have hb : (53.4053004 : ℝ) * (1 + t) < Real.exp s := by
    rw [he, add_comm t, Real.exp_add]
    calc
      _ < Real.exp 3.97791 * (1 + t) :=
        mul_lt_mul_of_pos_right exp_outside_lower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp t)
        (Real.exp_pos _).le
  linarith only [hn, mul_lt_mul_of_neg_left hb hj]

private theorem sharp_genic_tangent_negative {s : ℝ} (hs : 3.97791 ≤ s) :
    fiveSpectrumTangent sharpNode (genicPrfBin s 5 1) (genicPrfBin s 5 2)
      (genicPrfBin s 5 3) (genicPrfBin s 5 4) < 0 := by
  have hs' := (by norm_num : (0 : ℝ) < 3.97791).trans_le hs
  let e := Real.exp s
  let k := (e - 1) * s ^ 4
  let p := genicPrfBin s 5
  have hk : 0 < k := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs')) (pow_pos hs' 4)
  obtain ⟨_, hB, hC, hD⟩ := genic_scaled_five_clock s hs'
  change k * ((2 * p 1 + p 2 - p 3 - 2 * p 4) / 5) = scaledGenicClockB s e at hB
  change k * ((2 * p 1 - 2 * p 2 - 2 * p 3 + 2 * p 4) / 5) = scaledGenicClockC s e at hC
  change k * ((2 * p 1 - 6 * p 2 + 6 * p 3 - 2 * p 4) / 5) = scaledGenicClockD s e at hD
  have he : k * fiveSpectrumTangent sharpNode (p 1) (p 2) (p 3) (p 4) =
      sharpExpCoeff s * e + sharpRem s := by
    unfold fiveSpectrumTangent sharpExpCoeff sharpRem
    unfold scaledGenicClockB at hB
    unfold scaledGenicClockC at hC
    unfold scaledGenicClockD at hD
    linear_combination 4 * sharpNode ^ 7 * hB - 7 * sharpNode ^ 4 * hC + 3 * hD
  have hn : k * fiveSpectrumTangent sharpNode (p 1) (p 2) (p 3) (p 4) < 0 :=
    he ▸ sharp_exp_numerator_negative hs
  exact ((mul_neg_iff.mp hn).resolve_right (fun h => hk.not_gt h.1)).2

/-- Source: kingman1982, Thm 3; sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_separates_of_397791_div_100000_le_of_five_le
    {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : 3.97791 ≤ a) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {θ : ℝ≥0} (hθ : 0 < θ) {θs : ℝ} (hθs : 0 < θs) :
    ¬ (∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) = θs * genicPrfBin a n i) := by
  intro hm
  have h₅ := variableSizeMarkedLaw_genicPrf_match_of_le hν hI hn θ θs a hm
  have h := variableSizeMarkedLaw_five_strict_tangent hν hI hθ
    (by norm_num [sharpNode] : 0 < sharpNode)
  dsimp only at h
  rw [h₅ 1 (by decide) (by decide), h₅ 2 (by decide) (by decide), h₅ 3 (by decide) (by decide),
    h₅ 4 (by decide) (by decide)] at h
  have hlin (q s p₁ p₂ p₃ p₄ : ℝ) :
      fiveSpectrumTangent q (s * p₁) (s * p₂) (s * p₃) (s * p₄) =
        s * fiveSpectrumTangent q p₁ p₂ p₃ p₄ := by unfold fiveSpectrumTangent; ring
  rw [hlin] at h
  exact (not_lt_of_ge (mul_neg_of_pos_of_neg hθs (sharp_genic_tangent_negative ha)).le) h

/-- Source: sawyer_hartl1992, eq. (11)–(12); myers_fefferman_patterson2008, secs. 3–5. -/
theorem positive_five_genic_epoch_overlap_sup_sharp_bracket :
    (3.9779 : ℝ) ≤ sSup positiveFiveGenicEpochOverlap ∧
      sSup positiveFiveGenicEpochOverlap ≤ 3.97791 := by
  have hlo : (3.9779 : ℝ) ∈ positiveFiveGenicEpochOverlap :=
    ⟨by norm_num, 6, genicPrf_five_39779_div_10000_epoch_match⟩
  have hlt (a : ℝ) (ha : a ∈ positiveFiveGenicEpochOverlap) : a < 3.97791 := by
    by_contra! hn
    obtain ⟨_, K, c, b, hs, hm⟩ := ha
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs (by norm_num : (0 : ℝ) < 1)).1
    simp only [one_mul] at hI
    apply genicPrf_separates_of_397791_div_100000_le_of_five_le le_rfl hn
      (isSizeFunction_piecewiseSize hs) hI (by norm_num : (0 : ℝ≥0) < 1)
      (by norm_num : (0 : ℝ) < 1)
    simpa using hm
  have hup : (3.97791 : ℝ) ∈ upperBounds positiveFiveGenicEpochOverlap :=
    fun a ha => (hlt a ha).le
  exact ⟨le_csSup ⟨_, hup⟩ hlo, csSup_le ⟨_, hlo⟩ hup⟩

end Rhone.Statistics.Identifiability
