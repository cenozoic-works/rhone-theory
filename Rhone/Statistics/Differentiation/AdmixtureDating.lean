/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.Differentiation.PattersonF

/-! # Codon evolution, ALDER admixture dating, aDNA biases, and Patterson PCA spike -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Rhone.Statistics.Differentiation.AdmixtureDating

open Rhone.Statistics.Differentiation.PattersonF
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget

section CodonAndMolecularEvolution

noncomputable def jc69Prob (t : ℝ) : ℝ :=
  (3 / 4) * (1 - Real.exp (-(4 / 3) * t))

noncomputable def jc69Dist (p : ℝ) : ℝ :=
  -(3 / 4) * Real.log (1 - (4 / 3) * p)

theorem jc69Prob_mem {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ jc69Prob t ∧ jc69Prob t < 3 / 4 := by
  unfold jc69Prob
  have hexp_le : Real.exp (-(4 / 3) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(4 / 3) * t) := Real.exp_pos _
  constructor <;> linarith

theorem jc69Dist_jc69Prob (t : ℝ) :
    jc69Dist (jc69Prob t) = t := by
  unfold jc69Dist jc69Prob
  have harg : 1 - (4 / 3) * ((3 / 4) * (1 - Real.exp (-(4 / 3) * t))) =
      Real.exp (-(4 / 3) * t) := by ring
  rw [harg, Real.log_exp]
  ring

theorem jc69Prob_jc69Dist {p : ℝ} (hp : p < 3 / 4) :
    jc69Prob (jc69Dist p) = p := by
  unfold jc69Prob jc69Dist
  have harg : -(4 / 3) * (-(3 / 4) * Real.log (1 - (4 / 3) * p)) =
      Real.log (1 - (4 / 3) * p) := by ring
  have hpos : 0 < 1 - (4 / 3) * p := by linarith
  rw [harg, Real.exp_log hpos]
  ring

theorem jc69Dist_ge_p {p : ℝ} (_hp0 : 0 ≤ p) (hp : p < 3 / 4) :
    p ≤ jc69Dist p := by
  unfold jc69Dist
  have hpos : 0 < 1 - (4 / 3) * p := by linarith
  have hlog : Real.log (1 - (4 / 3) * p) ≤ 1 - (4 / 3) * p - 1 :=
    Real.log_le_sub_one_of_pos hpos
  linarith

theorem jc69Dist_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 3 / 4) :
    0 ≤ jc69Dist p :=
  hp0.trans (jc69Dist_ge_p hp0 hp)

noncomputable def omegaRatio (dN dS : ℝ) : ℝ :=
  dN / dS

theorem omegaRatio_eq_one_iff {dN dS : ℝ} (hdS : 0 < dS) :
    omegaRatio dN dS = 1 ↔ dN = dS := by
  unfold omegaRatio
  exact div_eq_one_iff_eq hdS.ne'

theorem omegaRatio_lt_one_iff {dN dS : ℝ} (hdS : 0 < dS) :
    omegaRatio dN dS < 1 ↔ dN < dS := by
  unfold omegaRatio
  exact div_lt_one hdS

theorem omegaRatio_gt_one_iff {dN dS : ℝ} (hdS : 0 < dS) :
    1 < omegaRatio dN dS ↔ dS < dN := by
  unfold omegaRatio
  exact one_lt_div hdS

noncomputable def mkAlpha (Dn Ds Pn Ps : ℝ) : ℝ :=
  1 - (Ds * Pn) / (Dn * Ps)

noncomputable def dos (Dn Ds Pn Ps : ℝ) : ℝ :=
  Dn / (Dn + Ds) - Pn / (Pn + Ps)

theorem dos_mem_Icc {Dn Ds Pn Ps : ℝ}
    (hDn : 0 ≤ Dn) (hDs : 0 ≤ Ds) (hPn : 0 ≤ Pn) (hPs : 0 ≤ Ps)
    (hD : 0 < Dn + Ds) (hP : 0 < Pn + Ps) :
    -1 ≤ dos Dn Ds Pn Ps ∧ dos Dn Ds Pn Ps ≤ 1 := by
  unfold dos
  have h1 : 0 ≤ Dn / (Dn + Ds) := div_nonneg hDn hD.le
  have h2 : Dn / (Dn + Ds) ≤ 1 := (div_le_one hD).mpr (by linarith)
  have h3 : 0 ≤ Pn / (Pn + Ps) := div_nonneg hPn hP.le
  have h4 : Pn / (Pn + Ps) ≤ 1 := (div_le_one hP).mpr (by linarith)
  constructor <;> linarith

theorem dos_eq_div {Dn Ds Pn Ps : ℝ} (hD : Dn + Ds ≠ 0) (hP : Pn + Ps ≠ 0) :
    dos Dn Ds Pn Ps = (Dn * Ps - Ds * Pn) / ((Dn + Ds) * (Pn + Ps)) := by
  unfold dos
  field_simp [hD, hP]
  ring

theorem mkAlpha_eq_div {Dn Ds Pn Ps : ℝ} (hDn : Dn ≠ 0) (hPs : Ps ≠ 0) :
    mkAlpha Dn Ds Pn Ps = (Dn * Ps - Ds * Pn) / (Dn * Ps) := by
  unfold mkAlpha
  have hden : Dn * Ps ≠ 0 := mul_ne_zero hDn hPs
  field_simp [hden]

theorem dos_eq_zero_iff_mkAlpha_eq_zero {Dn Ds Pn Ps : ℝ}
    (hDn : 0 < Dn) (hDs : 0 < Ds) (hPn : 0 < Pn) (hPs : 0 < Ps) :
    dos Dn Ds Pn Ps = 0 ↔ mkAlpha Dn Ds Pn Ps = 0 := by
  have hD : 0 < Dn + Ds := by linarith
  have hP : 0 < Pn + Ps := by linarith
  have hDP : 0 < (Dn + Ds) * (Pn + Ps) := mul_pos hD hP
  have hDnPs : 0 < Dn * Ps := mul_pos hDn hPs
  rw [dos_eq_div hD.ne' hP.ne', mkAlpha_eq_div hDn.ne' hPs.ne',
    div_eq_zero_iff, div_eq_zero_iff]
  simp only [hDP.ne', hDnPs.ne', or_false]

theorem dos_pos_iff_mkAlpha_pos {Dn Ds Pn Ps : ℝ}
    (hDn : 0 < Dn) (hDs : 0 < Ds) (hPn : 0 < Pn) (hPs : 0 < Ps) :
    0 < dos Dn Ds Pn Ps ↔ 0 < mkAlpha Dn Ds Pn Ps := by
  have hD : 0 < Dn + Ds := by linarith
  have hP : 0 < Pn + Ps := by linarith
  have hDP : 0 < (Dn + Ds) * (Pn + Ps) := mul_pos hD hP
  have hDnPs : 0 < Dn * Ps := mul_pos hDn hPs
  rw [dos_eq_div hD.ne' hP.ne', mkAlpha_eq_div hDn.ne' hPs.ne',
    div_pos_iff_of_pos_right hDP, div_pos_iff_of_pos_right hDnPs]

theorem dos_neg_iff_mkAlpha_neg {Dn Ds Pn Ps : ℝ}
    (hDn : 0 < Dn) (hDs : 0 < Ds) (hPn : 0 < Pn) (hPs : 0 < Ps) :
    dos Dn Ds Pn Ps < 0 ↔ mkAlpha Dn Ds Pn Ps < 0 := by
  have hD : 0 < Dn + Ds := by linarith
  have hP : 0 < Pn + Ps := by linarith
  have hDP : 0 < (Dn + Ds) * (Pn + Ps) := mul_pos hD hP
  have hDnPs : 0 < Dn * Ps := mul_pos hDn hPs
  rw [dos_eq_div hD.ne' hP.ne', mkAlpha_eq_div hDn.ne' hPs.ne',
    div_neg_iff, div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact Or.inr ⟨h1, hDnPs⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact Or.inr ⟨h1, hDP⟩

end CodonAndMolecularEvolution

section AlderAdmixtureDating

noncomputable def alderCurve (α Δp₁ Δp₂ n d : ℝ) : ℝ :=
  α * (1 - α) * Δp₁ * Δp₂ * Real.exp (-n * d)

theorem alderCurve_pos {α Δp₁ Δp₂ n d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔ : 0 < Δp₁ * Δp₂) :
    0 < alderCurve α Δp₁ Δp₂ n d := by
  unfold alderCurve
  have hrew : α * (1 - α) * Δp₁ * Δp₂ * Real.exp (-n * d) =
      (α * (1 - α)) * (Δp₁ * Δp₂) * Real.exp (-n * d) := by ring
  rw [hrew]
  have h1 : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have h2 : 0 < Real.exp (-n * d) := Real.exp_pos _
  exact mul_pos (mul_pos h1 hΔ) h2

theorem alder_recovers_admixture_time {α Δp₁ Δp₂ n d₁ d₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔ₁ : Δp₁ ≠ 0) (hΔ₂ : Δp₂ ≠ 0) (hd : d₁ ≠ d₂) :
    -(Real.log (alderCurve α Δp₁ Δp₂ n d₂ / alderCurve α Δp₁ Δp₂ n d₁)) / (d₂ - d₁) = n := by
  unfold alderCurve
  have hA : α * (1 - α) * Δp₁ * Δp₂ ≠ 0 := by
    have h1 : 1 - α ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα0.ne' h1) hΔ₁) hΔ₂
  rw [mul_div_mul_left _ _ hA, ← Real.exp_sub, Real.log_exp]
  have hsub : d₂ - d₁ ≠ 0 := sub_ne_zero.mpr hd.symm
  field_simp [hsub]
  ring

theorem alderCurve_strictAnti_in_d {α Δp₁ Δp₂ n d₁ d₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔ : 0 < Δp₁ * Δp₂) (hn : 0 < n) (hd : d₁ < d₂) :
    alderCurve α Δp₁ Δp₂ n d₂ < alderCurve α Δp₁ Δp₂ n d₁ := by
  unfold alderCurve
  have hrew : ∀ d : ℝ, α * (1 - α) * Δp₁ * Δp₂ * Real.exp (-n * d) =
      (α * (1 - α) * (Δp₁ * Δp₂)) * Real.exp (-n * d) := fun d => by ring
  rw [hrew d₂, hrew d₁]
  have hA : 0 < α * (1 - α) * (Δp₁ * Δp₂) := mul_pos (mul_pos hα0 (by linarith)) hΔ
  have hexp : Real.exp (-n * d₂) < Real.exp (-n * d₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hA

end AlderAdmixtureDating

section AncientDNABiases

noncomputable def bernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool :=
  Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw p hp0 hp1

def pseudoFreq (b : Bool) : ℝ :=
  if b then 1 else 0

theorem rejection_bernoulliLaw_pseudoFreq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (bernoulliLaw p hp0 hp1) pseudoFreq = p := by
  unfold rejection bernoulliLaw Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw pseudoFreq
  simp

theorem rejection_bernoulliLaw_pseudoFreq_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (bernoulliLaw p hp0 hp1) (fun b => pseudoFreq b ^ 2) = p := by
  unfold rejection bernoulliLaw Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw pseudoFreq
  simp

theorem f2_pseudohaploid_bias {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    rejection (prodLaw (bernoulliLaw pA hpA0 hpA1) (bernoulliLaw pB hpB0 hpB1))
      (fun obs => (pseudoFreq obs.1 - pseudoFreq obs.2) ^ 2) =
    f2Pop pA pB + pA * (1 - pA) + pB * (1 - pB) := by
  unfold rejection prodLaw bernoulliLaw Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw pseudoFreq f2Pop
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

theorem f2_pseudohaploid_strictly_biased {pA pB : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hpoly : (0 < pA ∧ pA < 1) ∨ (0 < pB ∧ pB < 1)) :
    f2Pop pA pB <
      rejection (prodLaw (bernoulliLaw pA hpA0 hpA1) (bernoulliLaw pB hpB0 hpB1))
        (fun obs => (pseudoFreq obs.1 - pseudoFreq obs.2) ^ 2) := by
  rw [f2_pseudohaploid_bias hpA0 hpA1 hpB0 hpB1]
  have hA_nn : 0 ≤ pA * (1 - pA) := mul_nonneg hpA0 (by linarith)
  have hB_nn : 0 ≤ pB * (1 - pB) := mul_nonneg hpB0 (by linarith)
  rcases hpoly with ⟨hA0, hA1⟩ | ⟨hB0, hB1⟩
  · have hA_pos : 0 < pA * (1 - pA) := mul_pos hA0 (by linarith)
    linarith
  · have hB_pos : 0 < pB * (1 - pB) := mul_pos hB0 (by linarith)
    linarith

noncomputable def fourPseudoLaw {pA pB pC pD : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hpD0 : 0 ≤ pD) (hpD1 : pD ≤ 1) :
    Law (Bool × Bool × Bool × Bool) :=
  prodLaw (bernoulliLaw pA hpA0 hpA1)
    (prodLaw (bernoulliLaw pB hpB0 hpB1)
      (prodLaw (bernoulliLaw pC hpC0 hpC1) (bernoulliLaw pD hpD0 hpD1)))

theorem f4_invariant_under_pseudohaploid {pA pB pC pD : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hpC0 : 0 ≤ pC) (hpC1 : pC ≤ 1) (hpD0 : 0 ≤ pD) (hpD1 : pD ≤ 1) :
    rejection (fourPseudoLaw hpA0 hpA1 hpB0 hpB1 hpC0 hpC1 hpD0 hpD1)
      (fun obs => (pseudoFreq obs.1 - pseudoFreq obs.2.1) *
        (pseudoFreq obs.2.2.1 - pseudoFreq obs.2.2.2)) =
    f4Pop pA pB pC pD := by
  unfold rejection fourPseudoLaw prodLaw bernoulliLaw
    Rhone.Statistics.FourLineageCoalescentChains.bernoulliLaw pseudoFreq f4Pop
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

noncomputable def contamFreq (c pTrue pContam : ℝ) : ℝ :=
  (1 - c) * pTrue + c * pContam

theorem contamFreq_mem_unit {c pTrue pContam : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ pTrue) (hp1 : pTrue ≤ 1)
    (hq0 : 0 ≤ pContam) (hq1 : pContam ≤ 1) :
    0 ≤ contamFreq c pTrue pContam ∧ contamFreq c pTrue pContam ≤ 1 := by
  unfold contamFreq
  constructor <;> nlinarith

theorem f4_linear_in_contamination (c pA pContam pB pC pD : ℝ) :
    f4Pop (contamFreq c pA pContam) pB pC pD =
    (1 - c) * f4Pop pA pB pC pD + c * f4Pop pContam pB pC pD := by
  unfold f4Pop contamFreq
  ring

theorem f4_contam_null_spurious_signal {c pA pContam pB pC pD : ℝ}
    (hnull : f4Pop pA pB pC pD = 0) (hc : c ≠ 0)
    (hcontam : f4Pop pContam pB pC pD ≠ 0) :
    f4Pop (contamFreq c pA pContam) pB pC pD ≠ 0 := by
  rw [f4_linear_in_contamination, hnull, mul_zero, zero_add]
  exact mul_ne_zero hc hcontam

noncomputable def deamFreq (δ p : ℝ) : ℝ :=
  p + δ * (1 - p)

theorem deamFreq_zero (p : ℝ) :
    deamFreq 0 p = p := by
  unfold deamFreq
  ring

theorem deamFreq_mem_unit {δ p : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ deamFreq δ p ∧ deamFreq δ p ≤ 1 := by
  unfold deamFreq
  constructor <;> nlinarith

theorem f4_deamination_shift (δ pA pB pC pD : ℝ) :
    f4Pop (deamFreq δ pA) pB pC pD =
    f4Pop pA pB pC pD + δ * (1 - pA) * (pC - pD) := by
  unfold f4Pop deamFreq
  ring

theorem transversion_f4_unbiased_under_deamination (pA pB pC pD : ℝ) :
    deamFreq 0 pA = pA ∧
    f4Pop (deamFreq 0 pA) (deamFreq 0 pB) (deamFreq 0 pC) (deamFreq 0 pD) =
      f4Pop pA pB pC pD := by
  simp only [deamFreq_zero, and_self]

theorem transition_f4_deamination_spurious_signal {δ pA pB pC pD : ℝ}
    (hδ : 0 < δ) (hpA : pA < 1) (hCD : pC ≠ pD)
    (hnull : f4Pop pA pB pC pD = 0) :
    f4Pop (deamFreq δ pA) pB pC pD ≠ 0 := by
  rw [f4_deamination_shift, hnull, zero_add]
  have h1 : 1 - pA ≠ 0 := by linarith
  have h2 : pC - pD ≠ 0 := sub_ne_zero.mpr hCD
  exact mul_ne_zero (mul_ne_zero hδ.ne' h1) h2

end AncientDNABiases

section PattersonPCASpike

noncomputable def pcaThreshold (n M : ℕ) : ℝ :=
  1 / Real.sqrt ((n : ℝ) * (M : ℝ))

noncomputable def mpBulkEdge (γ : ℝ) : ℝ :=
  (1 + Real.sqrt γ) ^ 2

noncomputable def bbpTopEig (θ γ : ℝ) : ℝ :=
  (1 + θ) * (1 + γ / θ)

theorem mul_pcaThreshold_eq_sqrt_div {n M : ℕ} (hn : 0 < n) (hM : 0 < M) :
    (n : ℝ) * pcaThreshold n M = Real.sqrt ((n : ℝ) / (M : ℝ)) := by
  unfold pcaThreshold
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMR).ne'
  rw [Real.sqrt_mul hnR.le, Real.sqrt_div hnR.le]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  field_simp [hsn, hsM]
  nlinarith [hsq]

theorem fst_detectable_iff {n M : ℕ} {fst : ℝ}
    (hn : 0 < n) (hM : 0 < M) (hfst : 0 ≤ fst) :
    (pcaThreshold n M < fst ↔ Real.sqrt ((n : ℝ) / (M : ℝ)) < (n : ℝ) * fst) ∧
    (pcaThreshold n M < fst ↔ 1 < fst ^ 2 * (n : ℝ) * (M : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hprod : 0 < (n : ℝ) * (M : ℝ) := mul_pos hnR hMR
  have hsqrt : 0 < Real.sqrt ((n : ℝ) * (M : ℝ)) := Real.sqrt_pos.mpr hprod
  constructor
  · rw [← mul_pcaThreshold_eq_sqrt_div hn hM, mul_lt_mul_iff_right₀ hnR]
  · unfold pcaThreshold
    rw [div_lt_iff₀ hsqrt]
    have hnn : 0 ≤ fst * Real.sqrt ((n : ℝ) * (M : ℝ)) := mul_nonneg hfst hsqrt.le
    constructor
    · intro h
      have hsq : (1 : ℝ) ^ 2 < (fst * Real.sqrt ((n : ℝ) * (M : ℝ))) ^ 2 :=
        sq_lt_sq' (by linarith) h
      rw [one_pow, mul_pow, Real.sq_sqrt hprod.le] at hsq
      linarith
    · intro h
      by_contra hlt
      have hle : fst * Real.sqrt ((n : ℝ) * (M : ℝ)) ≤ 1 := not_lt.mp hlt
      have hsq : (fst * Real.sqrt ((n : ℝ) * (M : ℝ))) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) hle
      rw [one_pow, mul_pow, Real.sq_sqrt hprod.le] at hsq
      linarith

theorem bbp_spike_above_mp_edge {θ γ : ℝ} (hγ : 0 < γ) (hθ : Real.sqrt γ < θ) :
    bbpTopEig θ γ - mpBulkEdge γ = (θ - Real.sqrt γ) ^ 2 / θ ∧
    mpBulkEdge γ < bbpTopEig θ γ := by
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hθpos : 0 < θ := hspos.trans hθ
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hdiff : bbpTopEig θ γ - mpBulkEdge γ = (θ - Real.sqrt γ) ^ 2 / θ := by
    unfold bbpTopEig mpBulkEdge
    field_simp [hθpos.ne']
    nlinarith [hsq]
  refine ⟨hdiff, ?_⟩
  have hpos : 0 < (θ - Real.sqrt γ) ^ 2 / θ :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hθ)) hθpos
  linarith

theorem bbp_critical_threshold {γ : ℝ} (hγ : 0 < γ) :
    bbpTopEig (Real.sqrt γ) γ = mpBulkEdge γ := by
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  unfold bbpTopEig mpBulkEdge
  field_simp [hspos.ne']
  nlinarith [hsq]

def pcaDetectableRat (fst : ℚ) (n M : ℕ) : Bool :=
  decide (0 < fst ∧ 1 < fst * fst * (n : ℚ) * (M : ℚ))

theorem pcaDetectableRat_iff_real {fst : ℚ} {n M : ℕ} (hn : 0 < n) (hM : 0 < M) :
    pcaDetectableRat fst n M = true ↔
    0 < (fst : ℝ) ∧ pcaThreshold n M < (fst : ℝ) := by
  unfold pcaDetectableRat
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hfstQ, hcondQ⟩
    have hfstR : (0 : ℝ) < (fst : ℝ) := by exact_mod_cast hfstQ
    have hcondR : (1 : ℝ) < (fst : ℝ) ^ 2 * (n : ℝ) * (M : ℝ) := by
      have hcast : (1 : ℝ) < ((fst * fst * (n : ℚ) * (M : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hcondQ
      push_cast at hcast
      linarith [sq (fst : ℝ)]
    exact ⟨hfstR, (fst_detectable_iff hn hM hfstR.le).2.mpr hcondR⟩
  · rintro ⟨hfstR, hthr⟩
    have hfstQ : (0 : ℚ) < fst := by exact_mod_cast hfstR
    have hcondR : (1 : ℝ) < (fst : ℝ) ^ 2 * (n : ℝ) * (M : ℝ) :=
      (fst_detectable_iff hn hM hfstR.le).2.mp hthr
    have hcondQ : (1 : ℚ) < fst * fst * (n : ℚ) * (M : ℚ) := by
      have hcast : ((1 : ℚ) : ℝ) < ((fst * fst * (n : ℚ) * (M : ℚ) : ℚ) : ℝ) := by
        push_cast
        linarith [sq (fst : ℝ)]
      exact_mod_cast hcast
    exact ⟨hfstQ, hcondQ⟩

theorem witness_patterson_pca_spike :
    pcaDetectableRat (1 / 100) 200 100 = true ∧
    pcaDetectableRat (1 / 100) 200 50 = false := by
  decide +kernel

end PattersonPCASpike

end Rhone.Statistics.Differentiation.AdmixtureDating
