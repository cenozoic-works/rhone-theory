/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.FiveSfsMomentBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Exact five-sample neutral moment cone -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory
open scoped Interval NNReal Topology

private def fiveRates : Fin 4 → ℕ := ![1, 3, 6, 10]

private noncomputable def atomMatrix (s t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, t ^ 2, s ^ 2, 0; 1, t ^ 5, s ^ 5, 0; 1, t ^ 9, s ^ 9, 0]

private theorem atomMatrix_det_pos {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    0 < (atomMatrix s t).det := by
  have ht₀ : 0 < t := hs.trans hst
  have h₁ : s ^ 3 < t ^ 3 := pow_lt_pow_left₀ hst hs.le (by decide)
  have h₂ : t ^ 3 < 1 := pow_lt_one₀ ht₀.le ht (by decide)
  have hrpow3 (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 : ℕ)) ^ (7 / 3 : ℝ) = x ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
  have hc := (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 7 / 3)).secant_strict_mono_aux1
    (x := s ^ 3) (y := t ^ 3) (z := 1)
    (by exact pow_nonneg hs.le 3) (by exact zero_le_one) h₁ h₂
  rw [hrpow3 s hs.le, hrpow3 t ht₀.le, Real.one_rpow] at hc
  have hh : 0 < (t ^ 3 - s ^ 3) * (1 - s ^ 7) - (1 - s ^ 3) * (t ^ 7 - s ^ 7) := by
    linarith only [hc, show
      (t ^ 3 - s ^ 3) * (1 - s ^ 7) - (1 - s ^ 3) * (t ^ 7 - s ^ 7) =
        (1 - t ^ 3) * s ^ 7 + (t ^ 3 - s ^ 3) * 1 - (1 - s ^ 3) * t ^ 7 by ring]
  have hdet : (atomMatrix s t).det =
      s ^ 2 * t ^ 2 * ((t ^ 3 - s ^ 3) * (1 - s ^ 7) - (1 - s ^ 3) * (t ^ 7 - s ^ 7)) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    norm_num [atomMatrix, Fin.succAbove, Fin.lt_def]
    ring
  rw [hdet]
  exact mul_pos (mul_pos (pow_pos hs 2) (pow_pos ht₀ 2)) hh

private theorem atoms_of_principal_interior {A B C D : ℝ} (hA : 0 < A)
    (h : fiveClockPrincipalInterior (B / A) (C / A) (D / A)) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ ∃ w : Fin 4 → ℝ,
      (∀ i, 0 < w i) ∧ atomMatrix s t *ᵥ w = ![A, B, C, D] := by
  obtain ⟨s, t, wL, wU, hs, hst, ht, hL0, hL1, hU0, hU1, hBL, hCL, hBU, hCU, hdL, hdU⟩ := h
  let lo := wL * t ^ 9
  let hi := wU * s ^ 9 + (1 - wU)
  let d := D / A
  let mix := (d - lo) / (hi - lo)
  have hspan : 0 < hi - lo := sub_pos.mpr (hdL.trans hdU)
  have hmixpos : 0 < mix := div_pos (sub_pos.mpr hdL) hspan
  have hmix' : mix < 1 := (div_lt_one hspan).mpr (sub_lt_sub_right hdU lo)
  have hmix : (1 - mix) * lo + mix * hi = d := by
    have hcancel : mix * (hi - lo) = d - lo := div_mul_cancel₀ _ hspan.ne'
    linarith only [hcancel, show (1 - mix) * lo + mix * hi = lo + mix * (hi - lo) by ring]
  let w : Fin 4 → ℝ := ![A * mix * (1 - wU), A * (1 - mix) * wL,
    A * mix * wU, A * (1 - mix) * (1 - wL)]
  have hw : ∀ i, 0 < w i := by
    intro i
    have hmix₀ := sub_pos.mpr hmix'
    have hU₀ := sub_pos.mpr hU1
    have hL₀ := sub_pos.mpr hL1
    fin_cases i
    · exact mul_pos (mul_pos hA hmixpos) hU₀
    · exact mul_pos (mul_pos hA hmix₀) hL0
    · exact mul_pos (mul_pos hA hmixpos) hU0
    · exact mul_pos (mul_pos hA hmix₀) hL₀
  refine ⟨s, t, hs, hst, ht, w, hw, ?_⟩
  have hB : (B / A) * A = B := div_mul_cancel₀ _ hA.ne'
  have hC : (C / A) * A = C := div_mul_cancel₀ _ hA.ne'
  have hD : d * A = D := div_mul_cancel₀ _ hA.ne'
  funext i
  fin_cases i
  · norm_num [atomMatrix, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · norm_num [atomMatrix, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination A * (1 - mix) * hBL + A * mix * hBU + hB
  · norm_num [atomMatrix, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination A * (1 - mix) * hCL + A * mix * hCU + hC
  · norm_num [atomMatrix, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination A * hmix + hD

private noncomputable def fiveWindowMoment (u v : ℝ) (i : Fin 4) : ℝ :=
  (∑ k ∈ range (fiveRates i), u ^ k * v ^ (fiveRates i - 1 - k)) / (fiveRates i : ℝ)

private theorem fiveWindowMoment_mul_width (u v : ℝ) (i : Fin 4) :
    fiveWindowMoment u v i * (u - v) = (u ^ fiveRates i - v ^ fiveRates i) / (fiveRates i : ℝ) := by
  unfold fiveWindowMoment
  rw [div_mul_eq_mul_div, geom_sum₂_mul]

private theorem fiveWindowMoment_self (x : ℝ) (i : Fin 4) :
    fiveWindowMoment x x i = x ^ (fiveRates i - 1) := by
  have hr : (fiveRates i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [fiveRates]
  unfold fiveWindowMoment
  rw [geom_sum₂_self, mul_div_cancel_left₀ _ hr]

private theorem continuous_fiveWindowMoment {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (i : Fin 4) :
    Continuous (fun d => fiveWindowMoment (u d) (v d) i) := by
  unfold fiveWindowMoment
  exact (continuous_finsetSum _ fun k _ =>
    (hu.pow k).mul (hv.pow (fiveRates i - 1 - k))).div_const _

private noncomputable def fiveWindowMatrix (s t d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ![fiveWindowMoment 1 (1 - d) i, fiveWindowMoment (t + d) (t - d) i,
    fiveWindowMoment (s + d) (s - d) i, fiveWindowMoment d 0 i] j

private theorem continuous_fiveWindowMatrix (s t : ℝ) : Continuous (fiveWindowMatrix s t) := by
  apply continuous_matrix
  intro i j
  fin_cases j
  · exact continuous_fiveWindowMoment continuous_const (by fun_prop) i
  · exact continuous_fiveWindowMoment (by fun_prop) (by fun_prop) i
  · exact continuous_fiveWindowMoment (by fun_prop) (by fun_prop) i
  · exact continuous_fiveWindowMoment continuous_id continuous_const i

private theorem fiveWindowMatrix_zero (s t : ℝ) : fiveWindowMatrix s t 0 = atomMatrix s t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveWindowMatrix, atomMatrix, fiveWindowMoment_self, fiveRates]

private noncomputable def fiveInactiveMoments (s t d : ℝ) (i : Fin 4) : ℝ :=
  d * ((1 - d - (t + d)) * fiveWindowMoment (1 - d) (t + d) i +
    (t - d - (s + d)) * fiveWindowMoment (t - d) (s + d) i +
    (s - d - d) * fiveWindowMoment (s - d) d i)

private theorem continuous_fiveInactiveMoments (s t : ℝ) :
    Continuous (fun d => fiveInactiveMoments s t d) := by
  apply continuous_pi
  intro i
  have h₁ := continuous_fiveWindowMoment
    (u := fun d : ℝ => 1 - d) (v := fun d : ℝ => t + d) (by fun_prop) (by fun_prop) i
  have h₂ := continuous_fiveWindowMoment
    (u := fun d : ℝ => t - d) (v := fun d : ℝ => s + d) (by fun_prop) (by fun_prop) i
  have h₃ := continuous_fiveWindowMoment
    (u := fun d : ℝ => s - d) (v := id) (by fun_prop) continuous_id i
  unfold fiveInactiveMoments
  fun_prop

private noncomputable def sevenEpochEndpoint (s t d : ℝ) (e : ℕ) : ℝ :=
  ![1, 1 - d, t + d, t - d, s + d, s - d, d, 0]
    (⟨e % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8)

private theorem five_clock_from_window_solution (s t d : ℝ) (hd : 0 < d)
    (hds : 2 * d < s) (hdst : 2 * d < t - s) (hd1 : 2 * d < 1 - t)
    (w y : Fin 4 → ℝ) (hw : ∀ j, 0 < w j)
    (hsol : ∀ i, (fiveWindowMatrix s t d *ᵥ w) i + fiveInactiveMoments s t d i = y i) :
    ∃ a c : ℕ → ℝ, IsEpochSchedule 6 c a ∧
      ∀ i : Fin 4, clockLaplace (piecewiseSize 6 c a) (fiveRates i) = y i := by
  let z := sevenEpochEndpoint s t d
  have hz01 : z 1 < z 0 := by norm_num [z, sevenEpochEndpoint]; linarith
  have hz12 : z 2 < z 1 := by norm_num [z, sevenEpochEndpoint]; linarith
  have hz23 : z 3 < z 2 := by norm_num [z, sevenEpochEndpoint]; linarith
  have hz34 : z 4 < z 3 := by norm_num [z, sevenEpochEndpoint]; linarith
  have hz45 : z 5 < z 4 := by norm_num [z, sevenEpochEndpoint]; linarith
  have hz56 : z 6 < z 5 := by norm_num [z, sevenEpochEndpoint]; linarith
  have hz : ∀ e < 6, z (e + 1) < z e := by
    intro e he
    interval_cases e <;> assumption
  have hzpos : ∀ e ≤ 6, 0 < z e := by
    intro e he
    interval_cases e <;> norm_num [z, sevenEpochEndpoint] <;> linarith
  let x (e : ℕ) := -Real.log (z e)
  have hx0 : x 0 = 0 := by norm_num [x, z, sevenEpochEndpoint]
  have hx (e : ℕ) (he : e < 6) : x e < x (e + 1) :=
    neg_lt_neg (Real.log_lt_log (hzpos (e + 1) (by omega)) (hz e he))
  let a (e : ℕ) : ℝ :=
    if e = 0 then w 0 / (z 0 - z 1) else if e = 2 then w 1 / (z 2 - z 3)
    else if e = 4 then w 2 / (z 4 - z 5) else if e = 6 then w 3 / z 6 else d
  have ha (e : ℕ) (he : e ≤ 6) : 0 < a e := by
    interval_cases e
    · simpa [a] using div_pos (hw 0) (sub_pos.mpr hz01)
    · simpa [a] using hd
    · simpa [a] using div_pos (hw 1) (sub_pos.mpr hz23)
    · simpa [a] using hd
    · simpa [a] using div_pos (hw 2) (sub_pos.mpr hz45)
    · simpa [a] using hd
    · simpa [a] using div_pos (hw 3) (hzpos 6 le_rfl)
  let c := gridChangePoint x a
  have hs : IsEpochSchedule 6 c a := isEpochSchedule_gridChangePoint hx ha
  refine ⟨a, c, hs, fun i => ?_⟩
  have hr : (0 : ℝ) < fiveRates i := by fin_cases i <;> norm_num [fiveRates]
  rw [clockLaplace_piecewiseSize hs hr]
  have hepoch (e : ℕ) (he : e ≤ 6) :
      epochWeight 6 (epochIntensity c a) (fiveRates i) e =
        z e ^ fiveRates i - z (e + 1) ^ fiveRates i := by
    rw [epochWeight_congr (fun j hj => epochIntensity_gridChangePoint hx0 ha hj) _ he]
    have hexp (j : ℕ) (hj : j ≤ 6) :
        Real.exp (-((fiveRates i : ℝ) * x j)) = z j ^ fiveRates i := by
      rw [← Real.exp_log (hzpos j hj), ← Real.exp_nat_mul]
      congr 1
      simp [x]
    unfold epochWeight
    split_ifs with h
    · rw [hexp e he, hexp (e + 1) (by omega)]
    · obtain rfl : e = 6 := by omega
      rw [hexp 6 le_rfl]
      have hz7 : z 7 = 0 := by norm_num [z, sevenEpochEndpoint]
      rw [hz7, zero_pow (by fin_cases i <;> decide), sub_zero]
  rw [mul_sum]
  have hpiece (e : ℕ) (he : e ∈ range (6 + 1)) :
      1 / (fiveRates i : ℝ) * (a e * epochWeight 6 (epochIntensity c a) (fiveRates i) e) =
        a e * (z e - z (e + 1)) * fiveWindowMoment (z e) (z (e + 1)) i := by
    rw [hepoch e (by have := mem_range.mp he; omega)]
    calc
      _ = a e * ((z e ^ fiveRates i - z (e + 1) ^ fiveRates i) / (fiveRates i : ℝ)) := by ring
      _ = _ := by rw [← fiveWindowMoment_mul_width]; ring
  rw [sum_congr rfl hpiece]
  have hz7 : z 7 = 0 := by norm_num [z, sevenEpochEndpoint]
  have h0 : a 0 * (z 0 - z 1) = w 0 := by
    simp only [a, ite_eq_left rfl, div_mul_cancel₀ _ (sub_pos.mpr hz01).ne']
  have h2 : a 2 * (z 2 - z 3) = w 1 := by
    norm_num [a]
    exact div_mul_cancel₀ _ (sub_pos.mpr hz23).ne'
  have h4 : a 4 * (z 4 - z 5) = w 2 := by
    norm_num [a]
    exact div_mul_cancel₀ _ (sub_pos.mpr hz45).ne'
  have h6 : a 6 * (z 6 - z 7) = w 3 := by
    rw [hz7, sub_zero]
    norm_num [a]
    exact div_mul_cancel₀ _ (hzpos 6 le_rfl).ne'
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h0, h2, h4, h6, ← hsol i]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fiveWindowMatrix, Matrix.of_apply,
    fiveInactiveMoments]
  norm_num [z, sevenEpochEndpoint, show a 1 = d by norm_num [a],
    show a 3 = d by norm_num [a], show a 5 = d by norm_num [a] ]
  ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_seven_epochs_five_clock {A B C D : ℝ} (hA : 0 < A)
    (h : fiveClockPrincipalInterior (B / A) (C / A) (D / A)) :
    ∃ c a : ℕ → ℝ, IsEpochSchedule 6 c a ∧
      clockLaplace (piecewiseSize 6 c a) 1 = A ∧ clockLaplace (piecewiseSize 6 c a) 3 = B ∧
      clockLaplace (piecewiseSize 6 c a) 6 = C ∧ clockLaplace (piecewiseSize 6 c a) 10 = D := by
  obtain ⟨s, t, hs, hst, ht, w, hw, hsol₀⟩ := atoms_of_principal_interior hA h
  let y : Fin 4 → ℝ := ![A, B, C, D]
  let M := fiveWindowMatrix s t
  let target (d : ℝ) := y - fiveInactiveMoments s t d
  let u (d : ℝ) := (M d)⁻¹ *ᵥ target d
  have hM : Continuous M := continuous_fiveWindowMatrix s t
  have hT : Continuous target := continuous_const.sub (continuous_fiveInactiveMoments s t)
  have hD : (M 0).det ≠ 0 := by
    change (fiveWindowMatrix s t 0).det ≠ 0
    rw [fiveWindowMatrix_zero]
    exact (atomMatrix_det_pos hs hst ht).ne'
  have hT₀ : target 0 = y := by
    ext i
    simp [target, Pi.sub_apply, fiveInactiveMoments]
  have hu (d : ℝ) (hd : (M d).det ≠ 0) : M d *ᵥ u d = target d := by
    rw [show u d = (M d)⁻¹ *ᵥ target d from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  have hu₀ : u 0 = w := by
    have hs₀ : M 0 *ᵥ w = y := by
      change fiveWindowMatrix s t 0 *ᵥ w = _
      rw [fiveWindowMatrix_zero]
      exact hsol₀
    have he := congrArg (fun b => (M 0)⁻¹ *ᵥ b) ((hu 0 hD).trans (hT₀.trans hs₀.symm))
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD),
      Matrix.one_mulVec] using he
  have hInv : ContinuousAt (Inv.inv : Matrix (Fin 4) (Fin 4) ℝ → _) (M 0) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hD)
  have hcont : ContinuousAt u 0 := by
    let F (p : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ)) := p.1 *ᵥ p.2
    have hF : Continuous F := continuous_fst.matrix_mulVec continuous_snd
    exact hF.continuousAt.comp ((hInv.comp hM.continuousAt).prodMk hT.continuousAt)
  have hgood : ∀ᶠ d : ℝ in 𝓝 0, (M d).det ≠ 0 ∧ ∀ i, 0 < u d i := by
    apply Filter.Eventually.and (hM.matrix_det.continuousAt.eventually_ne hD)
    apply Filter.eventually_all.mpr
    intro i
    have hc := (continuous_apply i).continuousAt.comp hcont
    apply hc.tendsto.eventually
    change ∀ᶠ v in 𝓝 (u 0 i), 0 < v
    rw [hu₀]
    exact lt_mem_nhds (hw i)
  let δ := min s (min (t - s) (1 - t)) / 2
  have hδ : 0 < δ := div_pos (lt_min hs (lt_min (sub_pos.mpr hst) (sub_pos.mpr ht))) (by norm_num)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < δ ∧
      (M d).det ≠ 0 ∧ ∀ i, 0 < u d i := by
    have hdpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    have hdlt : ∀ᶠ d : ℝ in 𝓝[>] 0, d < δ :=
      (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
    exact hdpos.and (hdlt.and (hgood.filter_mono nhdsWithin_le_nhds))
  obtain ⟨d, hd, hdδ, hdM, hdu⟩ := hsmall.exists
  have hds : 2 * d < s := by
    have h := min_le_left s (min (t - s) (1 - t))
    unfold δ at hdδ
    linarith
  have hdst : 2 * d < t - s := by
    have h := (min_le_right s (min (t - s) (1 - t))).trans (min_le_left _ _)
    unfold δ at hdδ
    linarith
  have hd1 : 2 * d < 1 - t := by
    have h := (min_le_right s (min (t - s) (1 - t))).trans (min_le_right _ _)
    unfold δ at hdδ
    linarith
  have hsol (i : Fin 4) :
      (fiveWindowMatrix s t d *ᵥ u d) i + fiveInactiveMoments s t d i = y i := by
    have he := congrFun (hu d hdM) i
    change (fiveWindowMatrix s t d *ᵥ u d) i = y i - fiveInactiveMoments s t d i at he
    linarith
  obtain ⟨a, c, hsched, hm⟩ :=
    five_clock_from_window_solution s t d hd hds hdst hd1 (u d) y hdu hsol
  refine ⟨c, a, hsched, ?_, ?_, ?_, ?_⟩
  · simpa [fiveRates, y] using hm 0
  · simpa [fiveRates, y] using hm 1
  · simpa [fiveRates, y] using hm 2
  · simpa [fiveRates, y] using hm 3

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_five_clock_moments_iff (A B C D : ℝ) :
    (∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      clockLaplace (piecewiseSize K c a) 1 = A ∧ clockLaplace (piecewiseSize K c a) 3 = B ∧
      clockLaplace (piecewiseSize K c a) 6 = C ∧ clockLaplace (piecewiseSize K c a) 10 = D) ↔
      0 < A ∧ fiveClockPrincipalInterior (B / A) (C / A) (D / A) := by
  constructor
  · rintro ⟨K, c, a, hs, hA, hB, hC, hD⟩
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
    simp only [one_mul] at hI
    have h := neutral_five_clock_principal_interior (isSizeFunction_piecewiseSize hs) hI
    dsimp only at h
    simpa only [hA, hB, hC, hD] using h
  · rintro ⟨hA, h⟩
    obtain ⟨c, a, hresult⟩ := exists_positive_seven_epochs_five_clock hA h
    exact ⟨6, c, a, hresult⟩

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_five_sfs_iff (p₁ p₂ p₃ p₄ : ℝ) :
    let A := (2 * p₁ + 3 * p₂ + 3 * p₃ + 2 * p₄) / 5
    let B := (2 * p₁ + p₂ - p₃ - 2 * p₄) / 5
    let C := (2 * p₁ - 2 * p₂ - 2 * p₃ + 2 * p₄) / 5
    let D := (2 * p₁ - 6 * p₂ + 6 * p₃ - 2 * p₄) / 5
    (∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      (∫ x, markedKingmanSfs 5 1 x ∂variableSizeMarkedLaw 5 (piecewiseSize K c a) 1) = p₁ ∧
      (∫ x, markedKingmanSfs 5 2 x ∂variableSizeMarkedLaw 5 (piecewiseSize K c a) 1) = p₂ ∧
      (∫ x, markedKingmanSfs 5 3 x ∂variableSizeMarkedLaw 5 (piecewiseSize K c a) 1) = p₃ ∧
      (∫ x, markedKingmanSfs 5 4 x ∂variableSizeMarkedLaw 5 (piecewiseSize K c a) 1) = p₄) ↔
      0 < A ∧ fiveClockPrincipalInterior (B / A) (C / A) (D / A) := by
  dsimp only
  constructor
  · rintro ⟨K, c, a, hs, h₁, h₂, h₃, h₄⟩
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
    simp only [one_mul] at hI
    have h := variableSizeMarkedLaw_five_clock_coordinates (isSizeFunction_piecewiseSize hs) hI 1
    dsimp only at h
    simp only [NNReal.coe_one, one_mul, h₁, h₂, h₃, h₄] at h
    exact (exists_positive_epochs_five_clock_moments_iff _ _ _ _).mp ⟨K, c, a, hs, h⟩
  · rintro ⟨hA, h⟩
    obtain ⟨c, a, hs, hA, hB, hC, hD⟩ := exists_positive_seven_epochs_five_clock hA h
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
    simp only [one_mul] at hI
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      variableSizeMarkedLaw_five_bin_formulas (isSizeFunction_piecewiseSize hs) hI 1
    simp only [NNReal.coe_one, one_mul, hA, hB, hC, hD] at h₁ h₂ h₃ h₄
    refine ⟨6, c, a, hs, ?_, ?_, ?_, ?_⟩ <;> first
      | rw [h₁]; ring
      | rw [h₂]; ring
      | rw [h₃]; ring
      | rw [h₄]; ring

end Rhone.Statistics.Identifiability
