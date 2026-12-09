/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Birth-death-sampling phylodynamics, Louca-Pennell congruence, and neutral 1/f tumor VAF -/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Rhone.Statistics.Phylogenetics.Phylodynamics

section StadlerBirthDeathSampling

noncomputable def effRe (lam mu psi : ℝ) : ℝ :=
  lam / (mu + psi)

noncomputable def sampProp (mu psi : ℝ) : ℝ :=
  psi / (mu + psi)

noncomputable def bdsC1 (lam mu psi : ℝ) : ℝ :=
  Real.sqrt ((lam - mu - psi) ^ 2 + 4 * lam * psi)

noncomputable def bdsRootMinus (lam mu psi : ℝ) : ℝ :=
  ((lam + mu + psi) - bdsC1 lam mu psi) / (2 * lam)

noncomputable def bdsRootPlus (lam mu psi : ℝ) : ℝ :=
  ((lam + mu + psi) + bdsC1 lam mu psi) / (2 * lam)

def bdsRiccatiRHS (lam mu psi p : ℝ) : ℝ :=
  mu - (lam + mu + psi) * p + lam * p ^ 2

noncomputable def stadlerP0 (lam mu psi rho t : ℝ) : ℝ :=
  let rM := bdsRootMinus lam mu psi
  let rP := bdsRootPlus lam mu psi
  let c1 := bdsC1 lam mu psi
  let A := (1 - rho) - rM
  let B := rP - (1 - rho)
  (rM * B + rP * A * Real.exp (-c1 * t)) / (B + A * Real.exp (-c1 * t))

noncomputable def stadlerQ (lam mu psi rho t : ℝ) : ℝ :=
  let rM := bdsRootMinus lam mu psi
  let rP := bdsRootPlus lam mu psi
  let c1 := bdsC1 lam mu psi
  let A := (1 - rho) - rM
  let B := rP - (1 - rho)
  ((rP - rM) / (B + A * Real.exp (-c1 * t))) ^ 2 * Real.exp (-c1 * t)

theorem effRe_gt_one_iff {lam mu psi : ℝ} (hpos : 0 < mu + psi) :
    1 < effRe lam mu psi ↔ mu + psi < lam := by
  unfold effRe
  rw [one_lt_div hpos]

theorem sampProp_mem_Icc {mu psi : ℝ} (hmu : 0 ≤ mu) (hpsi : 0 ≤ psi)
    (hpos : 0 < mu + psi) :
    0 ≤ sampProp mu psi ∧ sampProp mu psi ≤ 1 := by
  unfold sampProp
  constructor
  · exact div_nonneg hpsi (le_of_lt hpos)
  · rw [div_le_one hpos]
    linarith

theorem bds_discriminant_eq (lam mu psi : ℝ) :
    (lam + mu + psi) ^ 2 - 4 * lam * mu = (lam - mu - psi) ^ 2 + 4 * lam * psi := by
  ring

theorem bdsC1_pos {lam mu psi : ℝ} (hlam : 0 < lam) (_hmu : 0 ≤ mu) (hpsi : 0 < psi) :
    0 < bdsC1 lam mu psi := by
  unfold bdsC1
  apply Real.sqrt_pos.mpr
  have h1 : 0 ≤ (lam - mu - psi) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * lam * psi := by positivity
  linarith

private lemma bdsC1_sq {lam mu psi : ℝ} (hΔ : 0 ≤ (lam - mu - psi) ^ 2 + 4 * lam * psi) :
    bdsC1 lam mu psi ^ 2 = (lam - mu - psi) ^ 2 + 4 * lam * psi := by
  unfold bdsC1
  exact Real.sq_sqrt hΔ

private lemma bdsRootPlus_sub_bdsRootMinus {lam mu psi : ℝ} (hlam : lam ≠ 0) :
    bdsRootPlus lam mu psi - bdsRootMinus lam mu psi = bdsC1 lam mu psi / lam := by
  unfold bdsRootPlus bdsRootMinus
  field_simp [hlam]
  ring

private lemma bdsRootPlus_add_bdsRootMinus {lam mu psi : ℝ} (hlam : lam ≠ 0) :
    bdsRootPlus lam mu psi + bdsRootMinus lam mu psi = (lam + mu + psi) / lam := by
  unfold bdsRootPlus bdsRootMinus
  field_simp [hlam]
  ring

theorem bdsRiccatiRHS_eq_mul_roots {lam mu psi : ℝ} (hlam : lam ≠ 0)
    (hΔ : 0 ≤ (lam - mu - psi) ^ 2 + 4 * lam * psi) (p : ℝ) :
    bdsRiccatiRHS lam mu psi p =
      lam * (p - bdsRootMinus lam mu psi) * (p - bdsRootPlus lam mu psi) := by
  have hc1sq : bdsC1 lam mu psi ^ 2 = (lam - mu - psi) ^ 2 + 4 * lam * psi := bdsC1_sq hΔ
  unfold bdsRiccatiRHS bdsRootMinus bdsRootPlus
  field_simp [hlam]
  nlinarith [hc1sq]

theorem bdsRootMinus_is_fixed_point {lam mu psi : ℝ} (hlam : lam ≠ 0)
    (hΔ : 0 ≤ (lam - mu - psi) ^ 2 + 4 * lam * psi) :
    bdsRiccatiRHS lam mu psi (bdsRootMinus lam mu psi) = 0 := by
  rw [bdsRiccatiRHS_eq_mul_roots hlam hΔ]
  ring

theorem bdsRootPlus_is_fixed_point {lam mu psi : ℝ} (hlam : lam ≠ 0)
    (hΔ : 0 ≤ (lam - mu - psi) ^ 2 + 4 * lam * psi) :
    bdsRiccatiRHS lam mu psi (bdsRootPlus lam mu psi) = 0 := by
  rw [bdsRiccatiRHS_eq_mul_roots hlam hΔ]
  ring

theorem bdsRoots_bounds {lam mu psi : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) :
    0 ≤ bdsRootMinus lam mu psi ∧
      bdsRootMinus lam mu psi < 1 ∧
      1 < bdsRootPlus lam mu psi := by
  have hc1_pos : 0 < bdsC1 lam mu psi := bdsC1_pos hlam hmu hpsi
  have hΔ : 0 ≤ (lam - mu - psi) ^ 2 + 4 * lam * psi := by
    have h1 : 0 ≤ (lam - mu - psi) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * lam * psi := by positivity
    linarith
  have hc1sq : bdsC1 lam mu psi ^ 2 = (lam - mu - psi) ^ 2 + 4 * lam * psi := bdsC1_sq hΔ
  have h2lam : 0 < 2 * lam := by linarith
  have habs : |lam - mu - psi| < bdsC1 lam mu psi := by
    have hsq : |lam - mu - psi| ^ 2 < bdsC1 lam mu psi ^ 2 := by
      rw [sq_abs, hc1sq]
      have h4 : 0 < 4 * lam * psi := by positivity
      linarith
    nlinarith [abs_nonneg (lam - mu - psi), hc1_pos]
  have hle_sum : bdsC1 lam mu psi ≤ lam + mu + psi := by
    have hsq : bdsC1 lam mu psi ^ 2 ≤ (lam + mu + psi) ^ 2 := by
      rw [hc1sq, ← bds_discriminant_eq]
      nlinarith
    nlinarith [hc1_pos]
  refine ⟨?_, ?_, ?_⟩
  · unfold bdsRootMinus
    exact div_nonneg (by linarith) (le_of_lt h2lam)
  · unfold bdsRootMinus
    rw [div_lt_one h2lam]
    have hneg : -(lam - mu - psi) < bdsC1 lam mu psi := lt_of_le_of_lt (neg_le_abs _) habs
    linarith
  · unfold bdsRootPlus
    rw [one_lt_div h2lam]
    have hpos_part : lam - mu - psi < bdsC1 lam mu psi := lt_of_le_of_lt (le_abs_self _) habs
    linarith

theorem bdsRootMinus_pure_bd {lam mu : ℝ} (hlam : 0 < lam) (_hmu : 0 ≤ mu) :
    bdsRootMinus lam mu 0 = min 1 (mu / lam) := by
  unfold bdsRootMinus bdsC1
  have hsq : Real.sqrt ((lam - mu - 0) ^ 2 + 4 * lam * 0) = |lam - mu| := by
    have harg : (lam - mu - 0) ^ 2 + 4 * lam * 0 = (lam - mu) ^ 2 := by ring
    rw [harg, Real.sqrt_sq_eq_abs]
  rw [hsq]
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  by_cases h : mu ≤ lam
  · rw [abs_of_nonneg (by linarith : 0 ≤ lam - mu)]
    have hle : mu / lam ≤ 1 := (div_le_one hlam).mpr h
    rw [min_eq_right hle]
    field_simp [hlam0]
    ring
  · have hlt : lam < mu := lt_of_not_ge h
    rw [abs_of_neg (by linarith : lam - mu < 0)]
    have hle : 1 ≤ mu / lam := (one_le_div hlam).mpr (le_of_lt hlt)
    rw [min_eq_left hle]
    field_simp [hlam0]
    ring

theorem stadlerP0_zero {lam mu psi rho : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) :
    stadlerP0 lam mu psi rho 0 = 1 - rho := by
  have hc1_pos : 0 < bdsC1 lam mu psi := bdsC1_pos hlam hmu hpsi
  have hdiff : bdsRootPlus lam mu psi - bdsRootMinus lam mu psi ≠ 0 := by
    rw [bdsRootPlus_sub_bdsRootMinus (ne_of_gt hlam)]
    exact div_ne_zero (ne_of_gt hc1_pos) (ne_of_gt hlam)
  unfold stadlerP0
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hden :
      (bdsRootPlus lam mu psi - (1 - rho)) + ((1 - rho) - bdsRootMinus lam mu psi) =
        bdsRootPlus lam mu psi - bdsRootMinus lam mu psi := by
    ring
  have hnum :
      bdsRootMinus lam mu psi * (bdsRootPlus lam mu psi - (1 - rho)) +
          bdsRootPlus lam mu psi * ((1 - rho) - bdsRootMinus lam mu psi) =
        (bdsRootPlus lam mu psi - bdsRootMinus lam mu psi) * (1 - rho) := by
    ring
  rw [hden, hnum, mul_div_cancel_left₀ _ hdiff]

theorem stadlerP0_denom_pos {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (_hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    0 < (bdsRootPlus lam mu psi - (1 - rho)) +
      ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) := by
  have hc1_pos : 0 < bdsC1 lam mu psi := bdsC1_pos hlam hmu hpsi
  obtain ⟨_, hrM_lt, hrP_gt⟩ := bdsRoots_bounds hlam hmu hpsi
  have hB : 0 < bdsRootPlus lam mu psi - (1 - rho) := by linarith
  have hdiff : 0 < bdsRootPlus lam mu psi - bdsRootMinus lam mu psi := by linarith
  have hexp_pos : 0 < Real.exp (-bdsC1 lam mu psi * t) := Real.exp_pos _
  have hexp_le : Real.exp (-bdsC1 lam mu psi * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hrewrite :
      (bdsRootPlus lam mu psi - (1 - rho)) +
          ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) =
        (bdsRootPlus lam mu psi - (1 - rho)) * (1 - Real.exp (-bdsC1 lam mu psi * t)) +
          (bdsRootPlus lam mu psi - bdsRootMinus lam mu psi) *
            Real.exp (-bdsC1 lam mu psi * t) := by
    ring
  rw [hrewrite]
  have h1 : 0 ≤ (bdsRootPlus lam mu psi - (1 - rho)) * (1 - Real.exp (-bdsC1 lam mu psi * t)) :=
    mul_nonneg (le_of_lt hB) (by linarith)
  have h2 :
      0 < (bdsRootPlus lam mu psi - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) :=
    mul_pos hdiff hexp_pos
  linarith

theorem stadlerP0_mem_Icc {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    0 ≤ stadlerP0 lam mu psi rho t ∧ stadlerP0 lam mu psi rho t ≤ 1 := by
  have hc1_pos : 0 < bdsC1 lam mu psi := bdsC1_pos hlam hmu hpsi
  obtain ⟨hrM_nonneg, hrM_lt, hrP_gt⟩ := bdsRoots_bounds hlam hmu hpsi
  have hden_pos :
      0 < (bdsRootPlus lam mu psi - (1 - rho)) +
        ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) :=
    stadlerP0_denom_pos hlam hmu hpsi hrho0 hrho1 ht
  set rM := bdsRootMinus lam mu psi
  set rP := bdsRootPlus lam mu psi
  set c1 := bdsC1 lam mu psi
  set e := Real.exp (-c1 * t)
  set A := (1 - rho) - rM
  set B := rP - (1 - rho)
  have hB : 0 < B := by dsimp [B]; linarith
  have hdiff : 0 < rP - rM := by linarith
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 := by
    dsimp [e]
    rw [Real.exp_le_one_iff]
    nlinarith
  have hnum_eq : rM * B + rP * A * e = rM * (B * (1 - e)) + (1 - rho) * ((rP - rM) * e) := by
    dsimp [A, B]
    ring
  have hden_eq : B + A * e = B * (1 - e) + (rP - rM) * e := by
    dsimp [A, B]
    ring
  have hT1 : 0 ≤ B * (1 - e) := mul_nonneg (le_of_lt hB) (by linarith)
  have hT2 : 0 ≤ (rP - rM) * e := mul_nonneg (le_of_lt hdiff) (le_of_lt he_pos)
  unfold stadlerP0
  change 0 ≤ (rM * B + rP * A * e) / (B + A * e) ∧ (rM * B + rP * A * e) / (B + A * e) ≤ 1
  constructor
  · apply div_nonneg _ (le_of_lt hden_pos)
    rw [hnum_eq]
    have h1 : 0 ≤ rM * (B * (1 - e)) := mul_nonneg hrM_nonneg hT1
    have h2 : 0 ≤ (1 - rho) * ((rP - rM) * e) := mul_nonneg (by linarith) hT2
    linarith
  · rw [div_le_one hden_pos, hnum_eq, hden_eq]
    have h1 : rM * (B * (1 - e)) ≤ 1 * (B * (1 - e)) :=
      mul_le_mul_of_nonneg_right (le_of_lt hrM_lt) hT1
    have h2 : (1 - rho) * ((rP - rM) * e) ≤ 1 * ((rP - rM) * e) :=
      mul_le_mul_of_nonneg_right (by linarith) hT2
    linarith

theorem hasDerivAt_stadlerP0 {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stadlerP0 lam mu psi rho)
      (bdsRiccatiRHS lam mu psi (stadlerP0 lam mu psi rho t)) t := by
  have hden_pos :
      0 < (bdsRootPlus lam mu psi - (1 - rho)) +
        ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) :=
    stadlerP0_denom_pos hlam hmu hpsi hrho0 hrho1 ht
  have hden_ne :
      (bdsRootPlus lam mu psi - (1 - rho)) +
        ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) ≠ 0 :=
    ne_of_gt hden_pos
  have hΔ : 0 ≤ (lam - mu - psi) ^ 2 + 4 * lam * psi := by
    have h1 : 0 ≤ (lam - mu - psi) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * lam * psi := by positivity
    linarith
  set rM := bdsRootMinus lam mu psi
  set rP := bdsRootPlus lam mu psi
  set c1 := bdsC1 lam mu psi
  set A := (1 - rho) - rM
  set B := rP - (1 - rho)
  have hexp :
      HasDerivAt (fun s => Real.exp (-c1 * s)) (Real.exp (-c1 * t) * (-c1)) t := by
    have hlin : HasDerivAt (fun s => -c1 * s) (-c1) t := by
      simpa using (hasDerivAt_id t).const_mul (-c1)
    exact hlin.exp
  have hnum :
      HasDerivAt (fun s => rM * B + rP * A * Real.exp (-c1 * s))
        (rP * A * (Real.exp (-c1 * t) * (-c1))) t := by
    simpa using (hexp.const_mul (rP * A)).const_add (rM * B)
  have hden :
      HasDerivAt (fun s => B + A * Real.exp (-c1 * s))
        (A * (Real.exp (-c1 * t) * (-c1))) t := by
    simpa using (hexp.const_mul A).const_add B
  have hquot :
      HasDerivAt (stadlerP0 lam mu psi rho)
        ((rP * A * (Real.exp (-c1 * t) * (-c1)) * (B + A * Real.exp (-c1 * t)) -
            (rM * B + rP * A * Real.exp (-c1 * t)) * (A * (Real.exp (-c1 * t) * (-c1)))) /
          (B + A * Real.exp (-c1 * t)) ^ 2) t :=
    hnum.div hden hden_ne
  refine hquot.congr_deriv ?_
  rw [bdsRiccatiRHS_eq_mul_roots (ne_of_gt hlam) hΔ]
  have hdiff : lam * (rP - rM) = c1 := by
    have h := bdsRootPlus_sub_bdsRootMinus (lam := lam) (mu := mu) (psi := psi) (ne_of_gt hlam)
    change rP - rM = c1 / lam at h
    rw [h]
    field_simp [ne_of_gt hlam]
  set e := Real.exp (-c1 * t)
  have hD_ne : B + A * e ≠ 0 := hden_ne
  change (rP * A * (e * (-c1)) * (B + A * e) -
      (rM * B + rP * A * e) * (A * (e * (-c1)))) / (B + A * e) ^ 2 =
      lam * ((rM * B + rP * A * e) / (B + A * e) - rM) *
        ((rM * B + rP * A * e) / (B + A * e) - rP)
  field_simp [hD_ne]
  rw [← hdiff]
  ring

theorem stadlerQ_zero {lam mu psi rho : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi) :
    stadlerQ lam mu psi rho 0 = 1 := by
  have hc1_pos : 0 < bdsC1 lam mu psi := bdsC1_pos hlam hmu hpsi
  have hdiff : bdsRootPlus lam mu psi - bdsRootMinus lam mu psi ≠ 0 := by
    rw [bdsRootPlus_sub_bdsRootMinus (ne_of_gt hlam)]
    exact div_ne_zero (ne_of_gt hc1_pos) (ne_of_gt hlam)
  unfold stadlerQ
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hden :
      (bdsRootPlus lam mu psi - (1 - rho)) + ((1 - rho) - bdsRootMinus lam mu psi) =
        bdsRootPlus lam mu psi - bdsRootMinus lam mu psi := by
    ring
  rw [hden, div_self hdiff, one_pow]

theorem hasDerivAt_stadlerQ {lam mu psi rho t : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (stadlerQ lam mu psi rho)
      (-(lam + mu + psi - 2 * lam * stadlerP0 lam mu psi rho t) *
        stadlerQ lam mu psi rho t) t := by
  have hden_pos :
      0 < (bdsRootPlus lam mu psi - (1 - rho)) +
        ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) :=
    stadlerP0_denom_pos hlam hmu hpsi hrho0 hrho1 ht
  have hden_ne :
      (bdsRootPlus lam mu psi - (1 - rho)) +
        ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) ≠ 0 :=
    ne_of_gt hden_pos
  set rM := bdsRootMinus lam mu psi
  set rP := bdsRootPlus lam mu psi
  set c1 := bdsC1 lam mu psi
  set A := (1 - rho) - rM
  set B := rP - (1 - rho)
  have hexp :
      HasDerivAt (fun s => Real.exp (-c1 * s)) (Real.exp (-c1 * t) * (-c1)) t := by
    have hlin : HasDerivAt (fun s => -c1 * s) (-c1) t := by
      simpa using (hasDerivAt_id t).const_mul (-c1)
    exact hlin.exp
  have hden :
      HasDerivAt (fun s => B + A * Real.exp (-c1 * s))
        (A * (Real.exp (-c1 * t) * (-c1))) t := by
    simpa using (hexp.const_mul A).const_add B
  have hinv :
      HasDerivAt (fun s => (rP - rM) / (B + A * Real.exp (-c1 * s)))
        ((0 * (B + A * Real.exp (-c1 * t)) -
            (rP - rM) * (A * (Real.exp (-c1 * t) * (-c1)))) /
          (B + A * Real.exp (-c1 * t)) ^ 2) t :=
    (hasDerivAt_const t (rP - rM)).div hden hden_ne
  have hsq :
      HasDerivAt (fun s => ((rP - rM) / (B + A * Real.exp (-c1 * s))) ^ 2)
        (2 * ((rP - rM) / (B + A * Real.exp (-c1 * t))) ^ (2 - 1) *
          ((0 * (B + A * Real.exp (-c1 * t)) -
              (rP - rM) * (A * (Real.exp (-c1 * t) * (-c1)))) /
            (B + A * Real.exp (-c1 * t)) ^ 2)) t :=
    hinv.pow 2
  have hprod :
      HasDerivAt (stadlerQ lam mu psi rho)
        (2 * ((rP - rM) / (B + A * Real.exp (-c1 * t))) ^ (2 - 1) *
            ((0 * (B + A * Real.exp (-c1 * t)) -
                (rP - rM) * (A * (Real.exp (-c1 * t) * (-c1)))) /
              (B + A * Real.exp (-c1 * t)) ^ 2) * Real.exp (-c1 * t) +
          ((rP - rM) / (B + A * Real.exp (-c1 * t))) ^ 2 *
            (Real.exp (-c1 * t) * (-c1))) t :=
    hsq.mul hexp
  refine hprod.congr_deriv ?_
  have hsum : lam * (rP + rM) = lam + mu + psi := by
    have h := bdsRootPlus_add_bdsRootMinus (lam := lam) (mu := mu) (psi := psi) (ne_of_gt hlam)
    change rP + rM = (lam + mu + psi) / lam at h
    rw [h]
    field_simp [ne_of_gt hlam]
  have hdiff : lam * (rP - rM) = c1 := by
    have h := bdsRootPlus_sub_bdsRootMinus (lam := lam) (mu := mu) (psi := psi) (ne_of_gt hlam)
    change rP - rM = c1 / lam at h
    rw [h]
    field_simp [ne_of_gt hlam]
  set e := Real.exp (-c1 * t)
  have hD_ne : B + A * e ≠ 0 := hden_ne
  change 2 * ((rP - rM) / (B + A * e)) ^ (2 - 1) *
      ((0 * (B + A * e) - (rP - rM) * (A * (e * (-c1)))) / (B + A * e) ^ 2) * e +
      ((rP - rM) / (B + A * e)) ^ 2 * (e * (-c1)) =
      -(lam + mu + psi - 2 * lam * ((rM * B + rP * A * e) / (B + A * e))) *
        (((rP - rM) / (B + A * e)) ^ 2 * e)
  norm_num
  field_simp [hD_ne]
  rw [← hsum, ← hdiff]
  ring

theorem stadlerP0_tendsto_rootMinus {lam mu psi rho : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hpsi : 0 < psi) (hrho0 : 0 ≤ rho) (_hrho1 : rho ≤ 1) :
    Tendsto (stadlerP0 lam mu psi rho) atTop (nhds (bdsRootMinus lam mu psi)) := by
  have hc1_pos : 0 < bdsC1 lam mu psi := bdsC1_pos hlam hmu hpsi
  obtain ⟨_, _, hrP_gt⟩ := bdsRoots_bounds hlam hmu hpsi
  set rM := bdsRootMinus lam mu psi
  set rP := bdsRootPlus lam mu psi
  set c1 := bdsC1 lam mu psi
  set A := (1 - rho) - rM
  set B := rP - (1 - rho)
  have hB : B ≠ 0 := ne_of_gt (by dsimp [B]; linarith)
  have hlin : Tendsto (fun t : ℝ => -c1 * t) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc1_pos))
  have hexp : Tendsto (fun t : ℝ => Real.exp (-c1 * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hnum :
      Tendsto (fun t : ℝ => rM * B + rP * A * Real.exp (-c1 * t)) atTop (nhds (rM * B)) := by
    simpa using (hexp.const_mul (rP * A)).const_add (rM * B)
  have hden : Tendsto (fun t : ℝ => B + A * Real.exp (-c1 * t)) atTop (nhds B) := by
    simpa using (hexp.const_mul A).const_add B
  have hdiv :
      Tendsto (stadlerP0 lam mu psi rho) atTop (nhds ((rM * B) / B)) :=
    hnum.div hden hB
  rwa [mul_div_cancel_right₀ _ hB] at hdiv

theorem stadler_constant_rate_identifiable_invariants {lam mu psi rho c : ℝ} (hc : 0 < c) :
    let lam' := c * lam
    let psi' := psi / c
    let rho' := rho / c
    let mu' := mu + (c - 1) * lam + (1 - 1 / c) * psi
    lam' - mu' - psi' = lam - mu - psi ∧
      lam' * psi' = lam * psi ∧
      lam' * rho' = lam * rho ∧
      bdsC1 lam' mu' psi' = bdsC1 lam mu psi := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  dsimp only
  have h1 : c * lam - (mu + (c - 1) * lam + (1 - 1 / c) * psi) - psi / c = lam - mu - psi := by
    field_simp [hc0]
    ring
  have h2 : c * lam * (psi / c) = lam * psi := by
    field_simp [hc0]
  have h3 : c * lam * (rho / c) = lam * rho := by
    field_simp [hc0]
  refine ⟨h1, h2, h3, ?_⟩
  unfold bdsC1
  rw [h1]
  have h4 : 4 * (c * lam) * (psi / c) = 4 * lam * psi := by
    field_simp [hc0]
  rw [h4]

theorem stadler_constant_rate_biological_congruence
    {lam mu psi rho c : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hpsi : 0 < psi)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hc : 1 ≤ c) :
    let lam' := c * lam
    let psi' := psi / c
    let rho' := rho / c
    let mu' := mu + (c - 1) * lam + (1 - 1 / c) * psi
    (0 < lam' ∧ 0 ≤ mu' ∧ 0 < psi' ∧ 0 ≤ rho' ∧ rho' ≤ 1) ∧
      (∀ t, stadlerQ lam' mu' psi' rho' t = stadlerQ lam mu psi rho t) ∧
      (∀ t, 0 ≤ t →
        lam' * (1 - stadlerP0 lam' mu' psi' rho' t) =
          lam * (1 - stadlerP0 lam mu psi rho t)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hc0 : c ≠ 0 := hc_pos.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  dsimp only
  set lam' := c * lam
  set psi' := psi / c
  set rho' := rho / c
  set mu' := mu + (c - 1) * lam + (1 - 1 / c) * psi
  have hinv := stadler_constant_rate_identifiable_invariants (lam := lam) (mu := mu)
    (psi := psi) (rho := rho) hc_pos
  dsimp only at hinv
  obtain ⟨hdiff, _, _, hc1⟩ := hinv
  have h1_div_c : 1 / c ≤ 1 := (div_le_one hc_pos).mpr hc
  have hbio : 0 < lam' ∧ 0 ≤ mu' ∧ 0 < psi' ∧ 0 ≤ rho' ∧ rho' ≤ 1 := by
    refine ⟨mul_pos hc_pos hlam, ?_, div_pos hpsi hc_pos, div_nonneg hrho0 hc_pos.le,
      (div_le_one hc_pos).mpr (le_trans hrho1 hc)⟩
    have hterm1 : 0 ≤ (c - 1) * lam := mul_nonneg (by linarith) hlam.le
    have hterm2 : 0 ≤ (1 - 1 / c) * psi := mul_nonneg (by linarith) hpsi.le
    linarith
  have h1m_rM : 1 - bdsRootMinus lam' mu' psi' = (1 - bdsRootMinus lam mu psi) / c := by
    unfold bdsRootMinus
    rw [hc1]
    have hnum : 2 * lam' - (lam' + mu' + psi' - bdsC1 lam mu psi) =
        (lam' - mu' - psi') + bdsC1 lam mu psi := by ring
    have hnum0 : 2 * lam - (lam + mu + psi - bdsC1 lam mu psi) =
        (lam - mu - psi) + bdsC1 lam mu psi := by ring
    have hlam'0 : lam' ≠ 0 := hbio.1.ne'
    have hlhs : 1 - ((lam' + mu' + psi') - bdsC1 lam mu psi) / (2 * lam') =
        ((lam' - mu' - psi') + bdsC1 lam mu psi) / (2 * lam') := by
      field_simp [hlam'0]
      linarith [hnum]
    have hrhs : 1 - ((lam + mu + psi) - bdsC1 lam mu psi) / (2 * lam) =
        ((lam - mu - psi) + bdsC1 lam mu psi) / (2 * lam) := by
      field_simp [hlam0]
      linarith [hnum0]
    rw [hlhs, hrhs, hdiff]
    dsimp [lam']
    field_simp [hlam0, hc0]
  have hrP_m1 : bdsRootPlus lam' mu' psi' - 1 = (bdsRootPlus lam mu psi - 1) / c := by
    unfold bdsRootPlus
    rw [hc1]
    have hlam'0 : lam' ≠ 0 := hbio.1.ne'
    have hlhs : ((lam' + mu' + psi') + bdsC1 lam mu psi) / (2 * lam') - 1 =
        (bdsC1 lam mu psi - (lam' - mu' - psi')) / (2 * lam') := by
      field_simp [hlam'0]
      ring
    have hrhs : ((lam + mu + psi) + bdsC1 lam mu psi) / (2 * lam) - 1 =
        (bdsC1 lam mu psi - (lam - mu - psi)) / (2 * lam) := by
      field_simp [hlam0]
      ring
    rw [hlhs, hrhs, hdiff]
    dsimp [lam']
    field_simp [hlam0, hc0]
  have hA : (1 - rho') - bdsRootMinus lam' mu' psi' =
      ((1 - rho) - bdsRootMinus lam mu psi) / c := by
    have h1 : (1 - rho') - bdsRootMinus lam' mu' psi' =
        (1 - bdsRootMinus lam' mu' psi') - rho' := by ring
    rw [h1, h1m_rM]
    dsimp [rho']
    ring
  have hB : bdsRootPlus lam' mu' psi' - (1 - rho') =
      (bdsRootPlus lam mu psi - (1 - rho)) / c := by
    have h1 : bdsRootPlus lam' mu' psi' - (1 - rho') =
        (bdsRootPlus lam' mu' psi' - 1) + rho' := by ring
    rw [h1, hrP_m1]
    dsimp [rho']
    ring
  have hrPmM : bdsRootPlus lam' mu' psi' - bdsRootMinus lam' mu' psi' =
      (bdsRootPlus lam mu psi - bdsRootMinus lam mu psi) / c := by
    have h1 : bdsRootPlus lam' mu' psi' - bdsRootMinus lam' mu' psi' =
        (bdsRootPlus lam' mu' psi' - 1) + (1 - bdsRootMinus lam' mu' psi') := by ring
    rw [h1, hrP_m1, h1m_rM]
    ring
  refine ⟨hbio, ?_, ?_⟩
  · intro t
    unfold stadlerQ
    dsimp only
    rw [hc1, hrPmM, hA, hB]
    have hden :
        (bdsRootPlus lam mu psi - (1 - rho)) / c +
            ((1 - rho) - bdsRootMinus lam mu psi) / c * Real.exp (-bdsC1 lam mu psi * t) =
          ((bdsRootPlus lam mu psi - (1 - rho)) +
            ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t)) / c := by
      ring
    rw [hden, div_div_div_cancel_right₀ hc0]
  · intro t ht
    have hden_pos := stadlerP0_denom_pos hlam hmu hpsi hrho0 hrho1 ht
    have hden_ne :
        (bdsRootPlus lam mu psi - (1 - rho)) +
          ((1 - rho) - bdsRootMinus lam mu psi) * Real.exp (-bdsC1 lam mu psi * t) ≠ 0 :=
      hden_pos.ne'
    have hden'_pos := stadlerP0_denom_pos hbio.1 hbio.2.1 hbio.2.2.1 hbio.2.2.2.1 hbio.2.2.2.2 ht
    have hden'_ne :
        (bdsRootPlus lam' mu' psi' - (1 - rho')) +
          ((1 - rho') - bdsRootMinus lam' mu' psi') * Real.exp (-bdsC1 lam' mu' psi' * t) ≠ 0 :=
      hden'_pos.ne'
    unfold stadlerP0
    dsimp only
    set e := Real.exp (-bdsC1 lam mu psi * t)
    set rM := bdsRootMinus lam mu psi
    set rP := bdsRootPlus lam mu psi
    set A := (1 - rho) - rM
    set B := rP - (1 - rho)
    set rM' := bdsRootMinus lam' mu' psi'
    set rP' := bdsRootPlus lam' mu' psi'
    set A' := (1 - rho') - rM'
    set B' := rP' - (1 - rho')
    have h1sub :
        1 - (rM * B + rP * A * e) / (B + A * e) =
          ((1 - rM) * B - (rP - 1) * A * e) / (B + A * e) := by
      field_simp [hden_ne]
      ring
    have h1sub' :
        1 - (rM' * B' + rP' * A' * Real.exp (-bdsC1 lam' mu' psi' * t)) /
            (B' + A' * Real.exp (-bdsC1 lam' mu' psi' * t)) =
          ((1 - rM') * B' - (rP' - 1) * A' * e) / (B' + A' * e) := by
      rw [hc1] at hden'_ne ⊢
      change B' + A' * e ≠ 0 at hden'_ne
      change 1 - (rM' * B' + rP' * A' * e) / (B' + A' * e) =
        ((1 - rM') * B' - (rP' - 1) * A' * e) / (B' + A' * e)
      field_simp [hden'_ne]
      ring
    rw [h1sub', h1sub]
    rw [h1m_rM, hrP_m1, hA, hB]
    dsimp [lam']
    field_simp [hc0, hden_ne]

end StadlerBirthDeathSampling

section LoucaPennellCongruence

def pulledSpeciation (lam E : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t * E t

noncomputable def pulledDiversification (lam lam' mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t - mu t + (1 / lam t) * lam' t

noncomputable def congruentMu (lam0 lam0' mu0 lam1 lam1' : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam1 t - pulledDiversification lam0 lam0' mu0 t + (1 / lam1 t) * lam1' t

noncomputable def congruentE (lam0 lam1 E0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (lam0 t / lam1 t) * E0 t

noncomputable def congruentQ (lam0 lam1 q0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (lam0 t / lam1 t) * q0 t

noncomputable def extantBranchFactor (rho : ℝ) (E q : ℝ → ℝ) (t : ℝ) : ℝ :=
  rho * q t / E t

noncomputable def extantCrownTimetreeLik {m : ℕ} (rho : ℝ) (lam E q : ℝ → ℝ)
    (tRoot : ℝ) (nodes : Fin m → ℝ) : ℝ :=
  (extantBranchFactor rho E q tRoot) ^ 2 *
    ∏ i : Fin m, pulledSpeciation lam E (nodes i) * extantBranchFactor rho E q (nodes i)

noncomputable def extantStemTimetreeLik {m : ℕ} (rho : ℝ) (lam E q : ℝ → ℝ)
    (tStem : ℝ) (nodes : Fin m → ℝ) : ℝ :=
  extantBranchFactor rho E q tStem *
    ∏ i : Fin m, pulledSpeciation lam E (nodes i) * extantBranchFactor rho E q (nodes i)

theorem hasDerivAt_pulledSpeciation {lam lam' mu E : ℝ → ℝ} {t : ℝ}
    (hlam_ne : lam t ≠ 0)
    (hlam_d : HasDerivAt lam (lam' t) t)
    (hE_d : HasDerivAt E ((lam t - mu t) * E t - lam t * (E t) ^ 2) t) :
    HasDerivAt (pulledSpeciation lam E)
      (pulledDiversification lam lam' mu t * pulledSpeciation lam E t -
        (pulledSpeciation lam E t) ^ 2) t := by
  have hprod :
      HasDerivAt (pulledSpeciation lam E)
        (lam' t * E t + lam t * ((lam t - mu t) * E t - lam t * (E t) ^ 2)) t :=
    hlam_d.mul hE_d
  refine hprod.congr_deriv ?_
  unfold pulledDiversification pulledSpeciation
  field_simp [hlam_ne]
  ring

theorem hasDerivAt_extantBranchFactor {rho : ℝ} {lam mu E q : ℝ → ℝ} {t : ℝ}
    (hE_ne : E t ≠ 0)
    (hE_d : HasDerivAt E ((lam t - mu t) * E t - lam t * (E t) ^ 2) t)
    (hq_d : HasDerivAt q ((lam t - mu t - 2 * lam t * E t) * q t) t) :
    HasDerivAt (extantBranchFactor rho E q)
      (-pulledSpeciation lam E t * extantBranchFactor rho E q t) t := by
  have hnum :
      HasDerivAt (fun s => rho * q s)
        (rho * ((lam t - mu t - 2 * lam t * E t) * q t)) t :=
    hq_d.const_mul rho
  have hquot :
      HasDerivAt (extantBranchFactor rho E q)
        ((rho * ((lam t - mu t - 2 * lam t * E t) * q t) * E t -
            rho * q t * ((lam t - mu t) * E t - lam t * (E t) ^ 2)) / (E t) ^ 2) t :=
    hnum.div hE_d hE_ne
  refine hquot.congr_deriv ?_
  unfold pulledSpeciation extantBranchFactor
  field_simp [hE_ne]
  ring

theorem extantCrownTimetreeLik_eq_raw {m : ℕ} (rho : ℝ) (lam E q : ℝ → ℝ)
    (tRoot : ℝ) (nodes : Fin m → ℝ) (hE : ∀ i, E (nodes i) ≠ 0) :
    extantCrownTimetreeLik rho lam E q tRoot nodes =
      (rho * q tRoot / E tRoot) ^ 2 * ∏ i : Fin m, rho * lam (nodes i) * q (nodes i) := by
  unfold extantCrownTimetreeLik extantBranchFactor pulledSpeciation
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hEi : E (nodes i) ≠ 0 := hE i
  field_simp [hEi]

private lemma congruentMu_pulledDiversification (lam0 lam0' mu0 lam1 lam1' : ℝ → ℝ) (t : ℝ) :
    pulledDiversification lam1 lam1' (congruentMu lam0 lam0' mu0 lam1 lam1') t =
      pulledDiversification lam0 lam0' mu0 t := by
  unfold congruentMu pulledDiversification
  ring

private lemma hasDerivAt_congruentE {lam0 lam0' mu0 E0 lam1 lam1' : ℝ → ℝ} {t : ℝ}
    (hlam0_ne : lam0 t ≠ 0) (hlam1_ne : lam1 t ≠ 0)
    (hlam0_d : HasDerivAt lam0 (lam0' t) t) (hlam1_d : HasDerivAt lam1 (lam1' t) t)
    (hE0_d : HasDerivAt E0 ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2) t) :
    HasDerivAt (congruentE lam0 lam1 E0)
      ((lam1 t - congruentMu lam0 lam0' mu0 lam1 lam1' t) * congruentE lam0 lam1 E0 t -
        lam1 t * (congruentE lam0 lam1 E0 t) ^ 2) t := by
  have hratio :
      HasDerivAt (fun s => lam0 s / lam1 s)
        ((lam0' t * lam1 t - lam0 t * lam1' t) / (lam1 t) ^ 2) t :=
    hlam0_d.div hlam1_d hlam1_ne
  have hprod :
      HasDerivAt (congruentE lam0 lam1 E0)
        (((lam0' t * lam1 t - lam0 t * lam1' t) / (lam1 t) ^ 2) * E0 t +
          (lam0 t / lam1 t) * ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2)) t :=
    hratio.mul hE0_d
  refine hprod.congr_deriv ?_
  unfold congruentE congruentMu pulledDiversification
  field_simp [hlam0_ne, hlam1_ne]
  ring

private lemma hasDerivAt_congruentQ {lam0 lam0' mu0 E0 q0 lam1 lam1' : ℝ → ℝ} {t : ℝ}
    (hlam0_ne : lam0 t ≠ 0) (hlam1_ne : lam1 t ≠ 0)
    (hlam0_d : HasDerivAt lam0 (lam0' t) t) (hlam1_d : HasDerivAt lam1 (lam1' t) t)
    (hq0_d : HasDerivAt q0 ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t) t) :
    HasDerivAt (congruentQ lam0 lam1 q0)
      ((lam1 t - congruentMu lam0 lam0' mu0 lam1 lam1' t -
          2 * lam1 t * congruentE lam0 lam1 E0 t) * congruentQ lam0 lam1 q0 t) t := by
  have hratio :
      HasDerivAt (fun s => lam0 s / lam1 s)
        ((lam0' t * lam1 t - lam0 t * lam1' t) / (lam1 t) ^ 2) t :=
    hlam0_d.div hlam1_d hlam1_ne
  have hprod :
      HasDerivAt (congruentQ lam0 lam1 q0)
        (((lam0' t * lam1 t - lam0 t * lam1' t) / (lam1 t) ^ 2) * q0 t +
          (lam0 t / lam1 t) * ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t)) t :=
    hratio.mul hq0_d
  refine hprod.congr_deriv ?_
  unfold congruentQ congruentE congruentMu pulledDiversification
  field_simp [hlam0_ne, hlam1_ne]
  ring

private lemma pulledSpeciation_congruentE {lam0 lam1 E0 : ℝ → ℝ} {t : ℝ}
    (hlam1_ne : lam1 t ≠ 0) :
    pulledSpeciation lam1 (congruentE lam0 lam1 E0) t = pulledSpeciation lam0 E0 t := by
  unfold pulledSpeciation congruentE
  field_simp [hlam1_ne]

private lemma extantBranchFactor_congruent {rho : ℝ} {lam0 lam1 E0 q0 : ℝ → ℝ} {t : ℝ}
    (hlam0_ne : lam0 t ≠ 0) (hlam1_ne : lam1 t ≠ 0) :
    extantBranchFactor rho (congruentE lam0 lam1 E0) (congruentQ lam0 lam1 q0) t =
      extantBranchFactor rho E0 q0 t := by
  unfold extantBranchFactor congruentE congruentQ
  have hr : lam0 t / lam1 t ≠ 0 := div_ne_zero hlam0_ne hlam1_ne
  calc
    rho * ((lam0 t / lam1 t) * q0 t) / ((lam0 t / lam1 t) * E0 t) =
        ((lam0 t / lam1 t) * (rho * q0 t)) / ((lam0 t / lam1 t) * E0 t) := by ring
    _ = (rho * q0 t) / E0 t := mul_div_mul_left _ _ hr

theorem louca_pennell_congruence_nonidentifiable
    {rho : ℝ} {lam0 lam0' mu0 E0 q0 lam1 lam1' : ℝ → ℝ}
    (hlam0_pos : ∀ t, 0 < lam0 t)
    (hlam0_d : ∀ t, HasDerivAt lam0 (lam0' t) t)
    (hE0_init : E0 0 = rho)
    (hq0_init : q0 0 = 1)
    (hE0_d : ∀ t, HasDerivAt E0 ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2) t)
    (hq0_d : ∀ t, HasDerivAt q0 ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t) t)
    (hlam1_pos : ∀ t, 0 < lam1 t)
    (hlam1_d : ∀ t, HasDerivAt lam1 (lam1' t) t)
    (hlam1_init : lam1 0 = lam0 0) :
    let mu1 := congruentMu lam0 lam0' mu0 lam1 lam1'
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    (∀ t, pulledDiversification lam1 lam1' mu1 t = pulledDiversification lam0 lam0' mu0 t) ∧
      (E1 0 = rho ∧ q1 0 = 1) ∧
      (∀ t, HasDerivAt E1 ((lam1 t - mu1 t) * E1 t - lam1 t * (E1 t) ^ 2) t) ∧
      (∀ t, HasDerivAt q1 ((lam1 t - mu1 t - 2 * lam1 t * E1 t) * q1 t) t) ∧
      (∀ t, pulledSpeciation lam1 E1 t = pulledSpeciation lam0 E0 t) ∧
      (∀ t, extantBranchFactor rho E1 q1 t = extantBranchFactor rho E0 q0 t) ∧
      (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ),
        extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
        extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) := by
  dsimp only
  have hps : ∀ t, pulledSpeciation lam1 (congruentE lam0 lam1 E0) t =
      pulledSpeciation lam0 E0 t := fun t =>
    pulledSpeciation_congruentE (ne_of_gt (hlam1_pos t))
  have hbf : ∀ t,
      extantBranchFactor rho (congruentE lam0 lam1 E0) (congruentQ lam0 lam1 q0) t =
        extantBranchFactor rho E0 q0 t := fun t =>
    extantBranchFactor_congruent (ne_of_gt (hlam0_pos t)) (ne_of_gt (hlam1_pos t))
  refine ⟨fun t => congruentMu_pulledDiversification lam0 lam0' mu0 lam1 lam1' t, ?_, ?_, ?_,
    hps, hbf, ?_⟩
  · constructor
    · unfold congruentE
      rw [hlam1_init, div_self (ne_of_gt (hlam0_pos 0)), one_mul, hE0_init]
    · unfold congruentQ
      rw [hlam1_init, div_self (ne_of_gt (hlam0_pos 0)), one_mul, hq0_init]
  · intro t
    exact hasDerivAt_congruentE (ne_of_gt (hlam0_pos t)) (ne_of_gt (hlam1_pos t))
      (hlam0_d t) (hlam1_d t) (hE0_d t)
  · intro t
    exact hasDerivAt_congruentQ (ne_of_gt (hlam0_pos t)) (ne_of_gt (hlam1_pos t))
      (hlam0_d t) (hlam1_d t) (hq0_d t)
  · intro m tRoot nodes
    constructor
    · unfold extantCrownTimetreeLik
      rw [hbf tRoot]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hps (nodes i), hbf (nodes i)]
    · unfold extantStemTimetreeLik
      rw [hbf tRoot]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hps (nodes i), hbf (nodes i)]

theorem pulledSpeciation_unique_of_eq_pulledDiversification
    {rp Rp lp0 lp1 : ℝ → ℝ}
    (hRp : ∀ t, HasDerivAt Rp (rp t) t)
    (hlp0_pos : ∀ t, 0 < lp0 t)
    (hlp1_pos : ∀ t, 0 < lp1 t)
    (hlp0_d : ∀ t, HasDerivAt lp0 (rp t * lp0 t - (lp0 t) ^ 2) t)
    (hlp1_d : ∀ t, HasDerivAt lp1 (rp t * lp1 t - (lp1 t) ^ 2) t)
    (hinit : lp0 0 = lp1 0) :
    ∀ t, lp1 t = lp0 t := by
  let g : ℝ → ℝ := fun t => (1 / lp1 t - 1 / lp0 t) * Real.exp (Rp t)
  have hg_deriv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h0ne : lp0 t ≠ 0 := ne_of_gt (hlp0_pos t)
    have h1ne : lp1 t ≠ 0 := ne_of_gt (hlp1_pos t)
    have hinv1 :
        HasDerivAt (fun s => 1 / lp1 s)
          ((0 * lp1 t - 1 * (rp t * lp1 t - (lp1 t) ^ 2)) / (lp1 t) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div (hlp1_d t) h1ne
    have hinv0 :
        HasDerivAt (fun s => 1 / lp0 s)
          ((0 * lp0 t - 1 * (rp t * lp0 t - (lp0 t) ^ 2)) / (lp0 t) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div (hlp0_d t) h0ne
    have hsub := hinv1.sub hinv0
    have hexp : HasDerivAt (fun s => Real.exp (Rp s)) (Real.exp (Rp t) * rp t) t :=
      (hRp t).exp
    have hmul := hsub.mul hexp
    refine hmul.congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp [h0ne, h1ne]
    ring
  have hconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  intro t
  have hgt : g t = 0 := by
    rw [hconst t]
    dsimp [g]
    rw [hinit]
    ring
  have hsub0 : 1 / lp1 t - 1 / lp0 t = 0 := by
    have hmul0 : (1 / lp1 t - 1 / lp0 t) * Real.exp (Rp t) = 0 := hgt
    exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt (Real.exp_pos (Rp t)))
  have hinv_eq : 1 / lp1 t = 1 / lp0 t := sub_eq_zero.mp hsub0
  have h0ne : lp0 t ≠ 0 := ne_of_gt (hlp0_pos t)
  have h1ne : lp1 t ≠ 0 := ne_of_gt (hlp1_pos t)
  have hcross : lp0 t = lp1 t := by
    field_simp [h0ne, h1ne] at hinv_eq
    linarith
  exact hcross.symm

theorem louca_pennell_yule_vs_accelerating_bd_witness {rho : ℝ}
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) :
    let lam0 : ℝ → ℝ := fun _ => 1
    let lam0' : ℝ → ℝ := fun _ => 0
    let mu0 : ℝ → ℝ := fun _ => 0
    let E0 : ℝ → ℝ := fun t => rho / (rho + (1 - rho) * Real.exp (-t))
    let q0 : ℝ → ℝ := fun t => Real.exp (-t) / (rho + (1 - rho) * Real.exp (-t)) ^ 2
    let lam1 : ℝ → ℝ := fun t => 1 + t
    let lam1' : ℝ → ℝ := fun _ => 1
    let mu1 : ℝ → ℝ := fun t => t + 1 / (1 + t)
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    (∀ t, 0 ≤ t → mu1 t = congruentMu lam0 lam0' mu0 lam1 lam1' t) ∧
      (∀ t, 0 ≤ t → 0 < lam1 t ∧ 1 ≤ mu1 t) ∧
      (E0 0 = rho ∧ q0 0 = 1 ∧ E1 0 = rho ∧ q1 0 = 1) ∧
      (∀ t, 0 ≤ t → HasDerivAt E0 ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt q0 ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt E1 ((lam1 t - mu1 t) * E1 t - lam1 t * (E1 t) ^ 2) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt q1 ((lam1 t - mu1 t - 2 * lam1 t * E1 t) * q1 t) t) ∧
      (∀ t, 0 ≤ t →
        pulledDiversification lam1 lam1' mu1 t = pulledDiversification lam0 lam0' mu0 t) ∧
      (∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam0 E0 t) ∧
      (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
        extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
        extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
          extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) := by
  intro lam0 lam0' mu0 E0 q0 lam1 lam1' mu1 E1 q1
  have hD_pos : ∀ t : ℝ, 0 < rho + (1 - rho) * Real.exp (-t) := fun t => by
    have h1 : 0 ≤ (1 - rho) * Real.exp (-t) :=
      mul_nonneg (by linarith) (le_of_lt (Real.exp_pos (-t)))
    linarith
  have hE0_d : ∀ t : ℝ, HasDerivAt E0 ((lam0 t - mu0 t) * E0 t - lam0 t * (E0 t) ^ 2) t := by
    intro t
    have hDne : rho + (1 - rho) * Real.exp (-t) ≠ 0 := ne_of_gt (hD_pos t)
    have hexp : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have hden :
        HasDerivAt (fun s => rho + (1 - rho) * Real.exp (-s))
          ((1 - rho) * (Real.exp (-t) * (-1))) t := by
      simpa using (hexp.const_mul (1 - rho)).const_add rho
    have hquot := (hasDerivAt_const t rho).div hden hDne
    refine hquot.congr_deriv ?_
    dsimp [lam0, mu0, E0]
    field_simp [hDne]
    ring
  have hq0_d : ∀ t : ℝ, HasDerivAt q0 ((lam0 t - mu0 t - 2 * lam0 t * E0 t) * q0 t) t := by
    intro t
    have hDne : rho + (1 - rho) * Real.exp (-t) ≠ 0 := ne_of_gt (hD_pos t)
    have hD2ne : (rho + (1 - rho) * Real.exp (-t)) ^ 2 ≠ 0 := pow_ne_zero 2 hDne
    have hexp : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have hden :
        HasDerivAt (fun s => rho + (1 - rho) * Real.exp (-s))
          ((1 - rho) * (Real.exp (-t) * (-1))) t := by
      simpa using (hexp.const_mul (1 - rho)).const_add rho
    have hden2 := hden.pow 2
    have hquot := hexp.div hden2 hD2ne
    refine hquot.congr_deriv ?_
    set D := rho + (1 - rho) * Real.exp (-t)
    have hD_ne : D ≠ 0 := hDne
    change (Real.exp (-t) * -1 * D ^ 2 -
        Real.exp (-t) * (↑2 * D ^ (2 - 1) * ((1 - rho) * (Real.exp (-t) * -1)))) /
        (D ^ 2) ^ 2 = (1 - 0 - 2 * 1 * (rho / D)) * (Real.exp (-t) / D ^ 2)
    norm_num
    field_simp [hD_ne]
    dsimp [D]
    ring
  have hmu1_eq : ∀ t : ℝ, 0 ≤ t → mu1 t = congruentMu lam0 lam0' mu0 lam1 lam1' t := by
    intro t _
    dsimp [mu1, congruentMu, pulledDiversification, lam0, lam0', mu0, lam1, lam1']
    ring
  have hlam0_d : ∀ t : ℝ, HasDerivAt lam0 (lam0' t) t := fun t => hasDerivAt_const t 1
  have hlam1_d : ∀ t : ℝ, HasDerivAt lam1 (lam1' t) t := fun t => by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hps : ∀ t : ℝ, 0 ≤ t →
      pulledSpeciation lam1 E1 t = pulledSpeciation lam0 E0 t := by
    intro t ht
    exact pulledSpeciation_congruentE (by dsimp [lam1]; linarith)
  have hbf : ∀ t : ℝ, 0 ≤ t →
      extantBranchFactor rho E1 q1 t = extantBranchFactor rho E0 q0 t := by
    intro t ht
    exact extantBranchFactor_congruent (by dsimp [lam0]; norm_num) (by dsimp [lam1]; linarith)
  refine ⟨hmu1_eq, ?_, ?_, fun t _ => hE0_d t, fun t _ => hq0_d t, ?_, ?_, ?_, hps, ?_⟩
  · intro t ht
    refine ⟨by dsimp [lam1]; linarith, ?_⟩
    dsimp [mu1]
    have h1t : 0 < 1 + t := by linarith
    have hdiff : t + 1 / (1 + t) - 1 = t ^ 2 / (1 + t) := by
      field_simp [ne_of_gt h1t]
      ring
    have hnonneg : 0 ≤ t ^ 2 / (1 + t) := div_nonneg (sq_nonneg t) (le_of_lt h1t)
    linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [E0]
      simp only [neg_zero, Real.exp_zero, mul_one]
      have h : rho + (1 - rho) = 1 := by ring
      rw [h, div_one]
    · dsimp [q0]
      simp only [neg_zero, Real.exp_zero, mul_one]
      have h : rho + (1 - rho) = 1 := by ring
      rw [h, one_pow, div_one]
    · dsimp [E1, congruentE, lam0, lam1, E0]
      simp only [add_zero, div_one, one_mul, neg_zero, Real.exp_zero, mul_one]
      have h : rho + (1 - rho) = 1 := by ring
      rw [h, div_one]
    · dsimp [q1, congruentQ, lam0, lam1, q0]
      simp only [add_zero, div_one, one_mul, neg_zero, Real.exp_zero, mul_one]
      have h : rho + (1 - rho) = 1 := by ring
      rw [h, one_pow, div_one]
  · intro t ht
    rw [hmu1_eq t ht]
    exact hasDerivAt_congruentE (by dsimp [lam0]; norm_num) (by dsimp [lam1]; linarith)
      (hlam0_d t) (hlam1_d t) (hE0_d t)
  · intro t ht
    rw [hmu1_eq t ht]
    exact hasDerivAt_congruentQ (by dsimp [lam0]; norm_num) (by dsimp [lam1]; linarith)
      (hlam0_d t) (hlam1_d t) (hq0_d t)
  · intro t ht
    have hpd :
        pulledDiversification lam1 lam1' mu1 t =
          pulledDiversification lam1 lam1' (congruentMu lam0 lam0' mu0 lam1 lam1') t := by
      unfold pulledDiversification
      rw [hmu1_eq t ht]
    rw [hpd]
    exact congruentMu_pulledDiversification lam0 lam0' mu0 lam1 lam1' t
  · intro m tRoot nodes htRoot hnodes
    constructor
    · unfold extantCrownTimetreeLik
      rw [hbf tRoot htRoot]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hps (nodes i) (hnodes i), hbf (nodes i) (hnodes i)]
    · unfold extantStemTimetreeLik
      rw [hbf tRoot htRoot]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hps (nodes i) (hnodes i), hbf (nodes i) (hnodes i)]

end LoucaPennellCongruence

section CancerNeutralVAF

noncomputable def neutralTumorPop (beta t : ℝ) : ℝ :=
  Real.exp (beta * t)

noncomputable def neutralTumorMutTime (beta f : ℝ) : ℝ :=
  -(Real.log f) / beta

noncomputable def neutralTumorCumVAF (mu beta f fMax : ℝ) : ℝ :=
  (mu / beta) * (1 / f - 1 / fMax)

noncomputable def subcloneCumVAF (mu beta fSub kSub f fMax : ℝ) : ℝ :=
  neutralTumorCumVAF mu beta f fMax + if f ≤ fSub then kSub else 0

def neutralVafSlopeRat (m1 m2 f1 f2 : ℚ) : ℚ :=
  (m1 - m2) / (1 / f1 - 1 / f2)

theorem neutral_tumor_vaf_from_growth_integral {mu beta f fMax : ℝ}
    (hbeta : 0 < beta) (hf : 0 < f) (hfMax : f ≤ fMax) :
    ∫ t in neutralTumorMutTime beta fMax..neutralTumorMutTime beta f,
        mu * neutralTumorPop beta t =
      neutralTumorCumVAF mu beta f fMax := by
  have hbeta0 : beta ≠ 0 := ne_of_gt hbeta
  have hfMax_pos : 0 < fMax := lt_of_lt_of_le hf hfMax
  let F : ℝ → ℝ := fun t => (mu / beta) * Real.exp (beta * t)
  have hderiv : ∀ t ∈ Set.uIcc (neutralTumorMutTime beta fMax) (neutralTumorMutTime beta f),
      HasDerivAt F (mu * neutralTumorPop beta t) t := by
    intro t _
    have hlin : HasDerivAt (fun s => beta * s) beta t := by
      simpa using (hasDerivAt_id t).const_mul beta
    have hexp : HasDerivAt (fun s => Real.exp (beta * s)) (Real.exp (beta * t) * beta) t :=
      hlin.exp
    have hF : HasDerivAt F ((mu / beta) * (Real.exp (beta * t) * beta)) t :=
      hexp.const_mul (mu / beta)
    refine hF.congr_deriv ?_
    unfold neutralTumorPop
    field_simp [hbeta0]
  have hint :
      IntervalIntegrable (fun t => mu * neutralTumorPop beta t) MeasureTheory.volume
        (neutralTumorMutTime beta fMax) (neutralTumorMutTime beta f) := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold neutralTumorPop
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  unfold neutralTumorMutTime neutralTumorCumVAF
  have hexp_f : Real.exp (beta * (-(Real.log f) / beta)) = 1 / f := by
    have harg : beta * (-(Real.log f) / beta) = -Real.log f := by
      field_simp [hbeta0]
    rw [harg, Real.exp_neg, Real.exp_log hf, one_div]
  have hexp_fMax : Real.exp (beta * (-(Real.log fMax) / beta)) = 1 / fMax := by
    have harg : beta * (-(Real.log fMax) / beta) = -Real.log fMax := by
      field_simp [hbeta0]
    rw [harg, Real.exp_neg, Real.exp_log hfMax_pos, one_div]
  rw [hexp_f, hexp_fMax]
  ring

theorem neutral_tumor_vaf_inverse_law (mu beta fMax : ℝ) {f1 f2 : ℝ}
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hne : f1 ≠ f2) :
    neutralTumorCumVAF mu beta f1 fMax =
        (mu / beta) * (1 / f1) - (mu / beta) * (1 / fMax) ∧
      (neutralTumorCumVAF mu beta f1 fMax - neutralTumorCumVAF mu beta f2 fMax) /
        (1 / f1 - 1 / f2) = mu / beta := by
  have hden : 1 / f1 - 1 / f2 ≠ 0 := by
    intro h0
    have heq : 1 / f1 = 1 / f2 := sub_eq_zero.mp h0
    have hf10 : f1 ≠ 0 := ne_of_gt hf1
    have hf20 : f2 ≠ 0 := ne_of_gt hf2
    field_simp [hf10, hf20] at heq
    exact hne heq.symm
  constructor
  · unfold neutralTumorCumVAF
    ring
  · unfold neutralTumorCumVAF
    have hnum :
        (mu / beta) * (1 / f1 - 1 / fMax) - (mu / beta) * (1 / f2 - 1 / fMax) =
          (mu / beta) * (1 / f1 - 1 / f2) := by
      ring
    rw [hnum, mul_div_cancel_right₀ _ hden]

theorem neutralTumorCumVAF_self (mu beta fMax : ℝ) :
    neutralTumorCumVAF mu beta fMax fMax = 0 := by
  unfold neutralTumorCumVAF
  ring

theorem neutralTumorCumVAF_strictAnti {mu beta f1 f2 fMax : ℝ}
    (hmu : 0 < mu) (hbeta : 0 < beta) (hf1 : 0 < f1) (h12 : f1 < f2) :
    neutralTumorCumVAF mu beta f2 fMax < neutralTumorCumVAF mu beta f1 fMax := by
  unfold neutralTumorCumVAF
  have hinv : 1 / f2 < 1 / f1 := one_div_lt_one_div_of_lt hf1 h12
  have hmb : 0 < mu / beta := div_pos hmu hbeta
  nlinarith

theorem selected_subclone_breaks_inverse_vaf {mu beta fSub kSub f1 f2 fMax : ℝ}
    (hk : 0 < kSub) (hf1 : 0 < f1) (h1Sub : f1 ≤ fSub) (hSub2 : fSub < f2)
    (_hf2Max : f2 ≤ fMax) :
    neutralTumorCumVAF mu beta f1 fMax < subcloneCumVAF mu beta fSub kSub f1 fMax ∧
      subcloneCumVAF mu beta fSub kSub f2 fMax = neutralTumorCumVAF mu beta f2 fMax ∧
      mu / beta <
        (subcloneCumVAF mu beta fSub kSub f1 fMax - subcloneCumVAF mu beta fSub kSub f2 fMax) /
          (1 / f1 - 1 / f2) := by
  have hnot2 : ¬ f2 ≤ fSub := not_le.mpr hSub2
  have h12 : f1 < f2 := lt_of_le_of_lt h1Sub hSub2
  have hden_pos : 0 < 1 / f1 - 1 / f2 := sub_pos.mpr (one_div_lt_one_div_of_lt hf1 h12)
  have hval1 : subcloneCumVAF mu beta fSub kSub f1 fMax =
      neutralTumorCumVAF mu beta f1 fMax + kSub := by
    unfold subcloneCumVAF
    simp [h1Sub]
  have hval2 : subcloneCumVAF mu beta fSub kSub f2 fMax =
      neutralTumorCumVAF mu beta f2 fMax := by
    unfold subcloneCumVAF
    simp [hnot2]
  refine ⟨?_, hval2, ?_⟩
  · rw [hval1]
    linarith
  · rw [hval1, hval2]
    have hnum :
        neutralTumorCumVAF mu beta f1 fMax + kSub - neutralTumorCumVAF mu beta f2 fMax =
          (mu / beta) * (1 / f1 - 1 / f2) + kSub := by
      unfold neutralTumorCumVAF
      ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ (ne_of_gt hden_pos)]
    have hpos : 0 < kSub / (1 / f1 - 1 / f2) := div_pos hk hden_pos
    linarith

theorem witness_cancer_vaf_neutral_vs_subclone :
    neutralVafSlopeRat 160 60 (1 / 10) (1 / 5) = 20 ∧
      neutralVafSlopeRat 60 40 (1 / 5) (1 / 4) = 20 ∧
      neutralVafSlopeRat 210 60 (1 / 10) (1 / 5) = 30 ∧
      neutralVafSlopeRat 60 40 (1 / 5) (1 / 4) <
        neutralVafSlopeRat 210 60 (1 / 10) (1 / 5) := by
  decide +kernel

end CancerNeutralVAF

end Rhone.Statistics.Phylogenetics.Phylodynamics
