/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.SfsSeparator
public import Rhone.Statistics.SfsNonIdentifiability
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Real.Sqrt

/-! # The attainable four-sample neutral epoch spectrum -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory
open scoped NNReal Topology

/-- Source: wakeley2009, sec. 3.2. -/
theorem variableSizeMarkedLaw_four_bin_formulas {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hi : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    let A := clockLaplace ν 1
    let B := clockLaplace ν 3
    let C := clockLaplace ν 6
    (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 ν θ) =
        (θ : ℝ) * (3 / 5 * A + B + 2 / 5 * C) ∧
    (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 ν θ) =
        (θ : ℝ) * (3 / 5 * A - 3 / 5 * C) ∧
    (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 ν θ) =
        (θ : ℝ) * (3 / 5 * A - B + 2 / 5 * C) := by
  have h₂ : Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  have h₃ : Icc (3 : ℕ) 4 = {3, 4} := by decide
  have h₄ : Icc (4 : ℕ) 4 = {4} := by decide
  dsimp
  constructor
  · rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hi (by decide) (by decide)]
    rw [h₂, sum_insert (by decide), sum_insert (by decide), sum_singleton, h₂, h₃, h₄]
    norm_num [sum_insert, subtendProb, Nat.choose, lineageCoeff, coalRate, Nat.factorial]
    ring
  constructor
  · rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hi (by decide) (by decide)]
    rw [h₂, sum_insert (by decide), sum_insert (by decide), sum_singleton, h₂, h₃, h₄]
    norm_num [sum_insert, subtendProb, Nat.choose, lineageCoeff, coalRate, Nat.factorial]
    ring
  · rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hi (by decide) (by decide)]
    rw [h₂, sum_insert (by decide), sum_insert (by decide), sum_singleton, h₂, h₃, h₄]
    norm_num [sum_insert, subtendProb, Nat.choose, lineageCoeff, coalRate, Nat.factorial]
    ring

private theorem positive_clock_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hn : ∀ t > 0, 0 ≤ f t) {u : ℝ} (hu : 0 < u)
    (hp : ∀ t ∈ Set.Ioo 0 u, 0 < f t) : 0 < ∫ t in Set.Ioi 0, f t := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hn t ht
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hf]
  have hs : Set.Ioo 0 u ⊆ Function.support f ∩ Set.Ioi 0 := fun t ht =>
    ⟨ne_of_gt (hp t ht), ht.1⟩
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hu

private theorem clockLaplace_strict_decrease {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hi : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {r s : ℝ} (hr : 1 ≤ r) (hrs : r < s) :
    clockLaplace ν s < clockLaplace ν r := by
  apply sub_pos.mp
  have hir := integrableOn_exp_neg_mul_cumIntensity hν hi hr
  have his := integrableOn_exp_neg_mul_cumIntensity hν hi (hr.trans hrs.le)
  rw [clockLaplace, clockLaplace, ← integral_sub hir his]
  have hp (t : ℝ) (ht : 0 < t) :
      0 < Real.exp (-(r * cumIntensity ν t)) - Real.exp (-(s * cumIntensity ν t)) := by
    apply sub_pos.mpr
    have h : 0 < cumIntensity ν t := by
      have := hν.strictMonoOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
      rwa [cumIntensity_zero] at this
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact positive_clock_integral (hir.sub his) (fun t ht => (hp t ht).le)
    zero_lt_one fun t ht => hp t ht.1

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_four_clock_strict_moments {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hi : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) :
    let A := clockLaplace ν 1
    let B := clockLaplace ν 3
    let C := clockLaplace ν 6
    0 < A ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ B = A * q ^ 2 ∧ A * q ^ 5 < C ∧ C < B := by
  let A := clockLaplace ν 1
  let B := clockLaplace ν 3
  let C := clockLaplace ν 6
  have hir := integrableOn_exp_neg_mul_cumIntensity hν hi (show (1 : ℝ) ≤ 1 by norm_num)
  have his := integrableOn_exp_neg_mul_cumIntensity hν hi (show (1 : ℝ) ≤ 3 by norm_num)
  have hit := integrableOn_exp_neg_mul_cumIntensity hν hi (show (1 : ℝ) ≤ 6 by norm_num)
  have hB : 0 < B := positive_clock_integral his (fun t _ => (Real.exp_pos _).le)
    zero_lt_one fun t _ => Real.exp_pos _
  have hBA : B < A := clockLaplace_strict_decrease hν hi (by norm_num) (by norm_num)
  have hCB : C < B := clockLaplace_strict_decrease hν hi (by norm_num) (by norm_num)
  have hA : 0 < A := hB.trans hBA
  let q := Real.sqrt (B / A)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos hB hA)
  have hq1 : q < 1 := by
    change Real.sqrt (B / A) < 1
    have h := Real.sqrt_lt_sqrt (show 0 ≤ B / A from (div_pos hB hA).le)
      ((div_lt_one hA).mpr hBA)
    simpa using h
  have hBq : B = A * q ^ 2 := by
    dsimp [q]
    rw [Real.sq_sqrt (div_pos hB hA).le]
    field_simp
  refine ⟨hA, q, hq0, hq1, hBq, ?_, hCB⟩
  let e (r t : ℝ) := Real.exp (-(r * cumIntensity ν t))
  let f (t : ℝ) := 2 * e 6 t - (5 * q ^ 3) * e 3 t + (3 * q ^ 5) * e 1 t
  have hfi : IntegrableOn f (Set.Ioi 0) :=
    ((hit.const_mul 2).sub (his.const_mul _)).add (hir.const_mul _)
  have hfactor (t : ℝ) : f t =
      let z := e 1 t
      z * (z - q) ^ 2 * (2 * z ^ 3 + 4 * q * z ^ 2 + 6 * q ^ 2 * z + 3 * q ^ 3) := by
    have hpow (n : ℕ) : e n t = e 1 t ^ n := by
      rw [← Real.exp_nat_mul]
      simp only [e, one_mul, mul_neg]
    unfold f
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hpow 6,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hpow 3]
    ring
  let u := cumIntensityInv ν (-Real.log q)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hu : 0 < u := (hν.lt_cumIntensityInv_iff le_rfl _).mpr (by
    rw [cumIntensity_zero]
    exact hlog)
  have hp : 0 < ∫ t in Set.Ioi 0, f t := by
    refine positive_clock_integral hfi ?_ hu ?_
    · intro t _
      rw [hfactor]
      have hz : 0 < e 1 t := Real.exp_pos _
      positivity
    · intro t ht
      have htu := (hν.lt_cumIntensityInv_iff ht.1.le (-Real.log q)).mp ht.2
      have hz : q < e 1 t := by
        rw [← Real.exp_log hq0, show e 1 t = Real.exp (-cumIntensity ν t) by simp [e]]
        exact Real.exp_lt_exp.mpr (by linarith)
      rw [hfactor]
      have hz0 : 0 < e 1 t := Real.exp_pos _
      have hsub : 0 < e 1 t - q := sub_pos.mpr hz
      positivity
  have hval : (∫ t in Set.Ioi 0, f t) = 2 * C - (5 * q ^ 3) * B + (3 * q ^ 5) * A := by
    let F₆ (t : ℝ) := 2 * e 6 t
    let F₃ (t : ℝ) := (5 * q ^ 3) * e 3 t
    let F₁ (t : ℝ) := (3 * q ^ 5) * e 1 t
    have hi₆ : IntegrableOn F₆ (Set.Ioi 0) := hit.const_mul 2
    have hi₃ : IntegrableOn F₃ (Set.Ioi 0) := his.const_mul _
    have hi₁ : IntegrableOn F₁ (Set.Ioi 0) := hir.const_mul _
    change (∫ t in Set.Ioi 0, (F₆ - F₃) t + F₁ t) = _
    rw [integral_add (hi₆.sub hi₃) hi₁]
    change (∫ t in Set.Ioi 0, F₆ t - F₃ t) + (∫ t in Set.Ioi 0, F₁ t) = _
    rw [integral_sub hi₆ hi₃]
    simp only [F₆, F₃, F₁, integral_const_mul]
    rfl
  rw [hval, hBq] at hp
  linarith

private def fourRate : Fin 3 → ℕ := ![1, 3, 6]

private noncomputable def windowMoment (u v : ℝ) : Fin 3 → ℝ :=
  ![1, (u ^ 2 + u * v + v ^ 2) / 3,
    (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5) / 6]

private theorem windowMoment_mul_width (u v : ℝ) (i : Fin 3) :
    windowMoment u v i * (u - v) = (u ^ fourRate i - v ^ fourRate i) / (fourRate i : ℝ) := by
  fin_cases i <;> norm_num [windowMoment, fourRate] <;> ring

private theorem continuous_windowMoment {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (i : Fin 3) : Continuous (fun d => windowMoment (u d) (v d) i) := by
  fin_cases i <;> norm_num [windowMoment] <;> fun_prop

private noncomputable def windowMatrix (q d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    ![windowMoment 1 (1 - d) i, windowMoment (q + d) (q - d) i, windowMoment d 0 i] j

private theorem continuous_windowMatrix (q : ℝ) : Continuous (windowMatrix q) := by
  apply continuous_matrix
  intro i j
  fin_cases j
  · exact continuous_windowMoment continuous_const (by fun_prop) i
  · exact continuous_windowMoment (by fun_prop) (by fun_prop) i
  · exact continuous_windowMoment continuous_id continuous_const i

private theorem windowMatrix_zero (q : ℝ) :
    windowMatrix q 0 = !![1, 1, 1; 1, q ^ 2, 0; 1, q ^ 5, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [windowMatrix, windowMoment, Matrix.of_apply] <;> ring

private noncomputable def inactiveMoments (q d : ℝ) (i : Fin 3) : ℝ :=
  d * ((1 - d - (q + d)) * windowMoment (1 - d) (q + d) i +
    (q - d - d) * windowMoment (q - d) d i)

private theorem continuous_inactiveMoments (q : ℝ) (i : Fin 3) :
    Continuous (fun d => inactiveMoments q d i) :=
  continuous_id.mul ((by fun_prop : Continuous fun d : ℝ => 1 - d - (q + d)).mul
    (continuous_windowMoment (by fun_prop) (by fun_prop) i) |>.add
    ((by fun_prop : Continuous fun d : ℝ => q - d - d).mul
      (continuous_windowMoment (by fun_prop) continuous_id i)))

private noncomputable def fiveEpochEndpoint (q d : ℝ) (e : ℕ) : ℝ :=
  ![1, 1 - d, q + d, q - d, d, 0] (⟨e % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)

private theorem four_clock_from_window_solution (q d : ℝ) (hd : 0 < d)
    (hdq : 2 * d < q) (hd1 : 2 * d < 1 - q)
    (w y : Fin 3 → ℝ) (hw : ∀ j, 0 < w j)
    (hsol : ∀ i, (windowMatrix q d *ᵥ w) i + inactiveMoments q d i = y i) :
    ∃ a c : ℕ → ℝ, IsEpochSchedule 4 c a ∧
      ∀ i : Fin 3, clockLaplace (piecewiseSize 4 c a) (fourRate i) = y i := by
  let z := fiveEpochEndpoint q d
  have hz01 : z 1 < z 0 := by norm_num [z, fiveEpochEndpoint]; linarith
  have hz12 : z 2 < z 1 := by norm_num [z, fiveEpochEndpoint]; linarith
  have hz23 : z 3 < z 2 := by norm_num [z, fiveEpochEndpoint]; linarith
  have hz34 : z 4 < z 3 := by norm_num [z, fiveEpochEndpoint]; linarith
  have hz : ∀ e < 4, z (e + 1) < z e := by
    intro e he
    interval_cases e <;> assumption
  have hzpos : ∀ e ≤ 4, 0 < z e := by
    intro e he
    interval_cases e <;> norm_num [z, fiveEpochEndpoint] <;> linarith
  let x (e : ℕ) := -Real.log (z e)
  have hx0 : x 0 = 0 := by norm_num [x, z, fiveEpochEndpoint]
  have hx (e : ℕ) (he : e < 4) : x e < x (e + 1) := by
    exact neg_lt_neg (Real.log_lt_log (hzpos (e + 1) (by omega)) (hz e he))
  let a (e : ℕ) : ℝ :=
    if e = 0 then w 0 / (z 0 - z 1) else if e = 2 then w 1 / (z 2 - z 3)
    else if e = 4 then w 2 / z 4 else d
  have ha (e : ℕ) (he : e ≤ 4) : 0 < a e := by
    interval_cases e
    · simpa [a] using div_pos (hw 0) (sub_pos.mpr hz01)
    · simpa [a] using hd
    · simpa [a] using div_pos (hw 1) (sub_pos.mpr hz23)
    · simpa [a] using hd
    · simpa [a] using div_pos (hw 2) (hzpos 4 le_rfl)
  let c := gridChangePoint x a
  have hs : IsEpochSchedule 4 c a := isEpochSchedule_gridChangePoint hx ha
  refine ⟨a, c, hs, fun i => ?_⟩
  have hr : (0 : ℝ) < fourRate i := by fin_cases i <;> norm_num [fourRate]
  rw [clockLaplace_piecewiseSize hs hr]
  have hepoch (e : ℕ) (he : e ≤ 4) :
      epochWeight 4 (epochIntensity c a) (fourRate i) e =
        z e ^ fourRate i - z (e + 1) ^ fourRate i := by
    rw [epochWeight_congr (fun j hj => epochIntensity_gridChangePoint hx0 ha hj) _ he]
    have hexp (j : ℕ) (hj : j ≤ 4) :
        Real.exp (-((fourRate i : ℝ) * x j)) = z j ^ fourRate i := by
      rw [← Real.exp_log (hzpos j hj), ← Real.exp_nat_mul]
      congr 1
      simp [x]
    unfold epochWeight
    split_ifs with h
    · rw [hexp e he, hexp (e + 1) (by omega)]
    · obtain rfl : e = 4 := by omega
      rw [hexp 4 le_rfl]
      have hz5 : z 5 = 0 := by norm_num [z, fiveEpochEndpoint]
      rw [hz5, zero_pow (by fin_cases i <;> decide), sub_zero]
  rw [mul_sum]
  have hpiece (e : ℕ) (he : e ∈ range (4 + 1)) :
      1 / (fourRate i : ℝ) * (a e * epochWeight 4 (epochIntensity c a) (fourRate i) e) =
        a e * (z e - z (e + 1)) * windowMoment (z e) (z (e + 1)) i := by
    rw [hepoch e (by have := mem_range.mp he; omega)]
    calc
      _ = a e * ((z e ^ fourRate i - z (e + 1) ^ fourRate i) / (fourRate i : ℝ)) := by ring
      _ = _ := by rw [← windowMoment_mul_width]; ring
  rw [sum_congr rfl hpiece]
  have hz5 : z 5 = 0 := by norm_num [z, fiveEpochEndpoint]
  have h0 : a 0 * (z 0 - z 1) = w 0 := by
    simp only [a, ite_eq_left rfl, div_mul_cancel₀ _ (sub_pos.mpr hz01).ne']
  have h2 : a 2 * (z 2 - z 3) = w 1 := by
    norm_num [a]
    exact div_mul_cancel₀ _ (sub_pos.mpr hz23).ne'
  have h4 : a 4 * (z 4 - z 5) = w 2 := by
    rw [hz5, sub_zero]
    norm_num [a]
    exact div_mul_cancel₀ _ (hzpos 4 le_rfl).ne'
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h0, h2, h4]
  rw [← hsol i]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, windowMatrix, Matrix.of_apply,
    inactiveMoments]
  norm_num [z, fiveEpochEndpoint, show a 1 = d by norm_num [a], show a 3 = d by norm_num [a]]
  ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_five_epoch_four_clock {A B C q : ℝ} (_hA : 0 < A) (hq0 : 0 < q)
    (hq1 : q < 1) (hBq : B = A * q ^ 2) (hCq : A * q ^ 5 < C) (hCB : C < B) :
    ∃ a c : ℕ → ℝ, IsEpochSchedule 4 c a ∧
      clockLaplace (piecewiseSize 4 c a) 1 = A ∧
      clockLaplace (piecewiseSize 4 c a) 3 = B ∧
      clockLaplace (piecewiseSize 4 c a) 6 = C := by
  let y : Fin 3 → ℝ := ![A, B, C]
  let target (d : ℝ) (i : Fin 3) := y i - inactiveMoments q d i
  let M := windowMatrix q
  have hM : Continuous M := continuous_windowMatrix q
  have htarget : Continuous target := continuous_pi fun i =>
    continuous_const.sub (continuous_inactiveMoments q i)
  have hunit (d : ℝ) (hd : (M d).det ≠ 0) : IsUnit (M d).det := isUnit_iff_ne_zero.mpr hd
  have hq5 : q ^ 5 < q ^ 2 := by
    have hq3 : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
    have := mul_lt_mul_of_pos_right hq3 (pow_pos hq0 2)
    nlinarith
  let v := (B - C) / (q ^ 2 - q ^ 5)
  have hv0 : 0 < v := div_pos (sub_pos.mpr hCB) (sub_pos.mpr hq5)
  have hvA : v < A := by
    apply (div_lt_iff₀ (sub_pos.mpr hq5)).mpr
    rw [hBq]
    linarith
  let w₀ : Fin 3 → ℝ := ![(A - v) * q ^ 2, v, (A - v) * (1 - q ^ 2)]
  have hw₀ (i : Fin 3) : 0 < w₀ i := by
    have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
    fin_cases i
    · exact mul_pos (sub_pos.mpr hvA) (pow_pos hq0 2)
    · exact hv0
    · exact mul_pos (sub_pos.mpr hvA) (sub_pos.mpr hq2)
  have hw₀sol : M 0 *ᵥ w₀ = target 0 := by
    ext i
    have hvq : v * (q ^ 2 - q ^ 5) = B - C :=
      div_mul_cancel₀ _ (sub_pos.mpr hq5).ne'
    change ((windowMatrix q 0) *ᵥ w₀) i = target 0 i
    rw [windowMatrix_zero]
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w₀, target,
      y, inactiveMoments] <;> nlinarith
  have hdet : (M 0).det ≠ 0 := by
    change (windowMatrix q 0).det ≠ 0
    rw [windowMatrix_zero, Matrix.det_fin_three]
    norm_num
    linarith
  let w (d : ℝ) := (M d).det⁻¹ • (M d).cramer (target d)
  have hw : ContinuousAt w 0 := (hM.matrix_det.continuousAt.inv₀ hdet).smul
    (hM.matrix_cramer htarget).continuousAt
  have hsol (d : ℝ) (hd : (M d).det ≠ 0) : M d *ᵥ w d = target d := by
    simp only [w, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  have hw0 : w 0 = w₀ := by
    have h := congrArg (fun b => (M 0)⁻¹ *ᵥ b) ((hsol 0 hdet).trans hw₀sol.symm)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit 0 hdet),
      Matrix.one_mulVec] using h
  have hevent : ∀ᶠ d in 𝓝 (0 : ℝ), (M d).det ≠ 0 ∧ ∀ j, 0 < w d j := by
    apply Filter.Eventually.and (hM.matrix_det.continuousAt.eventually_ne hdet)
    apply Filter.eventually_all.mpr
    intro j
    have hj := ((continuous_apply j).continuousAt.comp hw)
    apply (tendsto_order.mp hj).1 0
    rw [Function.comp_apply, hw0]
    exact hw₀ j
  have hbound : ∀ᶠ d in 𝓝 (0 : ℝ), 2 * d < q ∧ 2 * d < 1 - q := by
    have h : Continuous (fun d : ℝ => 2 * d) := by fun_prop
    exact ((tendsto_order.mp h.continuousAt).2 q (by simpa using hq0)).and
      ((tendsto_order.mp h.continuousAt).2 (1 - q) (by simpa using sub_pos.mpr hq1))
  have hright : ∃ d : ℝ, 0 < d ∧ ((M d).det ≠ 0 ∧ ∀ j, 0 < w d j) ∧
      2 * d < q ∧ 2 * d < 1 - q := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hevent.and hbound)
    refine ⟨r / 2, half_pos hr, hball (r / 2) ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith
  obtain ⟨d, hd, ⟨hD, hW⟩, hdq, hd1⟩ := hright
  have hdsol (i : Fin 3) : (M d *ᵥ w d) i + inactiveMoments q d i = y i := by
    rw [hsol d hD]
    exact sub_add_cancel _ _
  obtain ⟨a, c, hs, h⟩ := four_clock_from_window_solution q d hd hdq hd1 (w d) y hW hdsol
  refine ⟨a, c, hs, ?_, ?_, ?_⟩
  · simpa [fourRate, y] using h 0
  · simpa [fourRate, y] using h 1
  · simpa [fourRate, y] using h 2

/-- Source: wakeley2009, sec. 3.2. -/
theorem exists_positive_epoch_four_sfs_iff (p₁ p₂ p₃ : ℝ) :
    (∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = p₁ ∧
      (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = p₂ ∧
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) = p₃) ↔
    let A := (p₁ + p₃) / 2 + (2 / 3) * p₂
    let B := (p₁ - p₃) / 2
    let C := (p₁ + p₃) / 2 - p₂
    0 < A ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ B = A * q ^ 2 ∧ A * q ^ 5 < C ∧ C < B := by
  let A := (p₁ + p₃) / 2 + (2 / 3) * p₂
  let B := (p₁ - p₃) / 2
  let C := (p₁ + p₃) / 2 - p₂
  have hclock {K : ℕ} {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) :
      IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K c a) t)) (Set.Ioi 0) := by
    simpa only [one_mul] using (integral_exp_neg_cumIntensity_piecewiseSize h
      (show (0 : ℝ) < 1 by norm_num)).1
  change _ ↔ 0 < A ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ B = A * q ^ 2 ∧ A * q ^ 5 < C ∧ C < B
  constructor
  · rintro ⟨K, c, a, h, h₁, h₂, h₃⟩
    let ν := piecewiseSize K c a
    obtain ⟨H₁, H₂, H₃⟩ := variableSizeMarkedLaw_four_bin_formulas (isSizeFunction_piecewiseSize h)
      (hclock h) 1
    rw [h₁] at H₁
    rw [h₂] at H₂
    rw [h₃] at H₃
    simp only [NNReal.coe_one, one_mul] at H₁ H₂ H₃
    have hA : clockLaplace ν 1 = A := by dsimp [ν, A]; linarith
    have hB : clockLaplace ν 3 = B := by dsimp [ν, B]; linarith
    have hC : clockLaplace ν 6 = C := by dsimp [ν, C]; linarith
    have hc := neutral_four_clock_strict_moments (isSizeFunction_piecewiseSize h) (hclock h)
    change 0 < clockLaplace ν 1 ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      clockLaplace ν 3 = clockLaplace ν 1 * q ^ 2 ∧
      clockLaplace ν 1 * q ^ 5 < clockLaplace ν 6 ∧
      clockLaplace ν 6 < clockLaplace ν 3 at hc
    simpa only [hA, hB, hC] using hc
  · rintro ⟨hA, q, hq0, hq1, hBq, hCq, hCB⟩
    obtain ⟨a, c, h, h₁, h₂, h₃⟩ := exists_positive_five_epoch_four_clock hA hq0 hq1 hBq hCq hCB
    obtain ⟨H₁, H₂, H₃⟩ := variableSizeMarkedLaw_four_bin_formulas (isSizeFunction_piecewiseSize h)
      (hclock h) 1
    simp only [NNReal.coe_one, one_mul, h₁, h₂, h₃] at H₁ H₂ H₃
    exact ⟨4, c, a, h, H₁.trans (by dsimp [A, B, C]; ring),
      H₂.trans (by dsimp [A, C]; ring), H₃.trans (by dsimp [A, B, C]; ring)⟩

private theorem fourMoment_iff_polynomial (A B C : ℝ) :
    (0 < A ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ B = A * q ^ 2 ∧ A * q ^ 5 < C ∧ C < B) ↔
      0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2 := by
  have hform (q : ℝ) (hA : 0 < A) (hq0 : 0 < q) (hC : 0 < C) (hBq : B = A * q ^ 2) :
      A * q ^ 5 < C ↔ B ^ 5 < A ^ 3 * C ^ 2 := by
    rw [hBq, ← sq_lt_sq₀ (by positivity : 0 ≤ A * q ^ 5) hC.le]
    have h : (A * q ^ 2) ^ 5 = A ^ 3 * (A * q ^ 5) ^ 2 := by ring
    rw [h, mul_lt_mul_iff_of_pos_left (pow_pos hA 3)]
  constructor
  · rintro ⟨hA, q, hq0, hq1, hBq, hCq, hCB⟩
    have hC : 0 < C := (by positivity : 0 < A * q ^ 5).trans hCq
    have hB : B < A := by
      rw [hBq]
      have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
      simpa only [mul_one] using mul_lt_mul_of_pos_left hq2 hA
    exact ⟨hC, hCB, hB, (hform q hA hq0 hC hBq).mp hCq⟩
  · rintro ⟨hC, hCB, hBA, hpoly⟩
    have hB := hC.trans hCB
    have hA := hB.trans hBA
    let q := Real.sqrt (B / A)
    have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos hB hA)
    have hq1 : q < 1 := by
      simpa [q] using Real.sqrt_lt_sqrt (div_pos hB hA).le ((div_lt_one hA).mpr hBA)
    have hBq : B = A * q ^ 2 := by
      dsimp [q]
      rw [Real.sq_sqrt (div_pos hB hA).le]
      field_simp
    exact ⟨hA, q, hq0, hq1, hBq, (hform q hA hq0 hC hBq).mpr hpoly, hCB⟩

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_positive_epoch_overlap_iff (s : ℝ) :
    (∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      (∫ x, markedKingmanSfs 4 1 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) =
        genicPrfBin s 4 1 ∧
      (∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) =
        genicPrfBin s 4 2 ∧
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 (piecewiseSize K c a) 1) =
        genicPrfBin s 4 3) ↔
    let p₁ := genicPrfBin s 4 1
    let p₂ := genicPrfBin s 4 2
    let p₃ := genicPrfBin s 4 3
    let A := (p₁ + p₃) / 2 + (2 / 3) * p₂
    let B := (p₁ - p₃) / 2
    let C := (p₁ + p₃) / 2 - p₂
    0 < C ∧ C < B ∧ B < A ∧ B ^ 5 < A ^ 3 * C ^ 2 :=
  (exists_positive_epoch_four_sfs_iff (genicPrfBin s 4 1) (genicPrfBin s 4 2)
    (genicPrfBin s 4 3)).trans (fourMoment_iff_polynomial _ _ _)

open scoped Interval

private theorem genicFour_boundary_exact (a : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, (4 * x ^ 2 - 6 * x * (1 - x)) * Real.exp (-a * (1 - x))) =
      (4 * a ^ 2 - 14 * a + 20 - (6 * a + 20) * Real.exp (-a)) / a ^ 3 := by
  let P (x : ℝ) := 4 - 14 * x + 10 * x ^ 2
  let Q (x : ℝ) := -P x / a - (-14 + 20 * x) / a ^ 2 - 20 / a ^ 3
  let E (x : ℝ) := Real.exp (-a * x)
  have hs (x : ℝ) : (4 * x ^ 2 - 6 * x * (1 - x)) * Real.exp (-a * (1 - x)) =
      (fun u => P u * E u) (1 - x) := by
    dsimp [P, E]
    ring
  simp_rw [hs]
  rw [intervalIntegral.integral_comp_sub_left (f := fun u => P u * E u) (1 : ℝ)]
  norm_num only [sub_self, sub_zero]
  have hDeriv (x : ℝ) : HasDerivAt (fun u => Q u * E u) (P x * E x) x := by
    have hx : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have hP : HasDerivAt P (-14 + 20 * x) x := by
      convert ((hasDerivAt_const x (4 : ℝ)).sub (hx.const_mul 14)).add
        ((hx.pow 2).const_mul 10) using 1
      ring
    have hQ : HasDerivAt Q (-(-14 + 20 * x) / a - 20 / a ^ 2) x := by
      convert ((hP.neg.div_const a).sub
        (((hasDerivAt_const x (-14 : ℝ)).add (hx.const_mul 20)).div_const (a ^ 2))).sub
        (hasDerivAt_const x (20 / a ^ 3)) using 1
      ring
    have hE : HasDerivAt E (-a * E x) x := by
      convert (hx.const_mul (-a)).exp using 1
      dsimp [E]
      ring
    convert hQ.mul hE using 1
    dsimp [Q]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
    (by apply Continuous.intervalIntegrable; dsimp [P, E]; fun_prop)]
  dsimp [Q, P, E]
  norm_num only [mul_one, mul_zero, Real.exp_zero, one_pow, zero_pow, show (2 : ℕ) ≠ 0 by decide]
  field_simp
  ring

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_contrast_exact (a : ℝ) (ha : 0 < a) :
    (1 - Real.exp (-a)) * (genicPrfBin a 4 3 - genicPrfBin a 4 2) =
      (a ^ 3 - 12 * a ^ 2 + 42 * a - 60 + (18 * a + 60) * Real.exp (-a)) / (3 * a ^ 3) := by
  have hd : 1 - Real.exp (-a) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).ne'
  let E (x : ℝ) := Real.exp (-a * (1 - x))
  let P (x : ℝ) := 4 * x ^ 2 - 6 * x * (1 - x)
  have hbin3 : (1 - Real.exp (-a)) * genicPrfBin a 4 3 =
      ∫ x in (0 : ℝ)..1, (4 * x ^ 2) * (1 - E x) := by
    unfold genicPrfBin
    norm_num [ha.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [E]
    field_simp
  have hbin2 : (1 - Real.exp (-a)) * genicPrfBin a 4 2 =
      ∫ x in (0 : ℝ)..1, (6 * x * (1 - x)) * (1 - E x) := by
    unfold genicPrfBin
    norm_num [ha.ne', Nat.choose]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [E]
    field_simp
  have hP : (∫ x in (0 : ℝ)..1, P x) = 1 / 3 := by
    have h : P = fun x => 10 * x ^ 2 - 6 * x := by
      funext x
      dsimp [P]
      ring
    rw [h, intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
  rw [mul_sub, hbin3, hbin2, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; dsimp [E]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [E]; fun_prop)]
  have hdecomp (x : ℝ) :
      4 * x ^ 2 * (1 - E x) - 6 * x * (1 - x) * (1 - E x) = P x - P x * E x := by
    dsimp [P]
    ring
  simp_rw [hdecomp]
  rw [intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; dsimp [P]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [P, E]; fun_prop), hP]
  dsimp only [P, E]
  rw [genicFour_boundary_exact a ha]
  field_simp
  ring

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem genicPrf_four_bin_two_lt_three_of_186_div_25 {a : ℝ} (ha : 186 / 25 ≤ a) :
    genicPrfBin a 4 2 < genicPrfBin a 4 3 := by
  have ha0 : 0 < a := by linarith
  have hpoly : 0 < a ^ 3 - 12 * a ^ 2 + 42 * a - 60 := by
    rw [show a ^ 3 - 12 * a ^ 2 + 42 * a - 60 =
      (a - 186 / 25) ^ 3 + (258 / 25) * (a - 186 / 25) ^ 2 +
        (18438 / 625) * (a - 186 / 25) + 1056 / 15625 by ring]
    have hshift : 0 ≤ a - 186 / 25 := sub_nonneg.mpr ha
    positivity
  have hpos : 0 < (1 - Real.exp (-a)) * (genicPrfBin a 4 3 - genicPrfBin a 4 2) := by
    rw [genicPrf_four_contrast_exact a ha0]
    exact div_pos (add_pos hpoly (by positivity)) (by positivity)
  have hd := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha0))
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hpos)

/-- Source: sawyer_hartl1992, eq. (11); wakeley2009, sec. 3.2.
-/
theorem genicPrf_four_separates_of_186_div_25 {a : ℝ} (ha : 186 / 25 ≤ a)
    {θs : ℝ} (hθs : 0 < θs) {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (θ : ℝ≥0) :
    ¬ ((∫ x, markedKingmanSfs 4 2 x ∂variableSizeMarkedLaw 4 ν θ) =
        θs * genicPrfBin a 4 2 ∧
      (∫ x, markedKingmanSfs 4 3 x ∂variableSizeMarkedLaw 4 ν θ) =
        θs * genicPrfBin a 4 3) := by
  rintro ⟨h2, h3⟩
  have hneutral := variableSizeMarkedLaw_four_bin_three_le_two hν hint θ
  rw [h2, h3] at hneutral
  exact (not_lt_of_ge hneutral)
    (mul_lt_mul_of_pos_left (genicPrf_four_bin_two_lt_three_of_186_div_25 ha) hθs)

end Rhone.Statistics.Identifiability
