/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Rhone.Statistics.ARG.DemographicInversion
public import Rhone.Statistics.Phylogenetics.Phylodynamics

/-! # Identifiability breaking via serial sampling, ancient DNA, D-optimal design, and joint MLE -/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Rhone.Statistics.Identifiability.SamplingDesign

section FbdIdentifiabilityBreaking

open Rhone.Statistics.Phylogenetics.Phylodynamics

def fbdSurvivalRHS (lam mu psi e : ℝ) : ℝ :=
  psi * (1 - e) + (lam - mu) * e - lam * e ^ 2

def fbdSampledAncestorRate (psi E : ℝ → ℝ) (t : ℝ) : ℝ :=
  psi t * E t

def fbdSerialTipRate (psi E : ℝ → ℝ) (t : ℝ) : ℝ :=
  psi t * (1 - E t)

noncomputable def fbdRecoverE (psi rSA : ℝ → ℝ) (t : ℝ) : ℝ :=
  rSA t / psi t

noncomputable def fbdRecoverLambda (psi lp rSA : ℝ → ℝ) (t : ℝ) : ℝ :=
  psi t * lp t / rSA t

noncomputable def fbdRecoverMu (psi psi' lp rSA rSA' rTip : ℝ → ℝ) (t : ℝ) : ℝ :=
  (psi t + lp t) * (rTip t / rSA t) - rSA' t / rSA t + psi' t / psi t

theorem fbdSurvivalRHS_eq_neg_bdsRiccatiRHS (lam mu psi e : ℝ) :
    fbdSurvivalRHS lam mu psi e = -bdsRiccatiRHS lam mu psi (1 - e) := by
  unfold fbdSurvivalRHS bdsRiccatiRHS
  ring

theorem fbdSampledAncestorRate_add_serialTipRate (psi E : ℝ → ℝ) (t : ℝ) :
    fbdSampledAncestorRate psi E t + fbdSerialTipRate psi E t = psi t := by
  unfold fbdSampledAncestorRate fbdSerialTipRate
  ring

private lemma hasDerivAt_of_fbd_riccati {lam mu psi E : ℝ → ℝ} {t : ℝ}
    (hE_d : HasDerivAt (fun s => 1 - E s)
      (bdsRiccatiRHS (lam t) (mu t) (psi t) (1 - E t)) t) :
    HasDerivAt E (fbdSurvivalRHS (lam t) (mu t) (psi t) (E t)) t := by
  have hsub : HasDerivAt (fun s => 1 - (1 - E s))
      (0 - bdsRiccatiRHS (lam t) (mu t) (psi t) (1 - E t)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hE_d
  have heq : (fun s => 1 - (1 - E s)) = E := by
    funext s
    ring
  rw [heq] at hsub
  refine hsub.congr_deriv ?_
  rw [fbdSurvivalRHS_eq_neg_bdsRiccatiRHS]
  ring

theorem hasDerivAt_fbd_pulledSpeciation {lam lam' mu psi E : ℝ → ℝ} {t : ℝ}
    (hlam_ne : lam t ≠ 0)
    (hlam_d : HasDerivAt lam (lam' t) t)
    (hE_d : HasDerivAt (fun s => 1 - E s)
      (bdsRiccatiRHS (lam t) (mu t) (psi t) (1 - E t)) t) :
    HasDerivAt (pulledSpeciation lam E)
      ((pulledDiversification lam lam' mu t - psi t) * pulledSpeciation lam E t -
        (pulledSpeciation lam E t) ^ 2 + psi t * lam t) t := by
  have hE := hasDerivAt_of_fbd_riccati hE_d
  have hprod : HasDerivAt (pulledSpeciation lam E)
      (lam' t * E t + lam t * fbdSurvivalRHS (lam t) (mu t) (psi t) (E t)) t :=
    hlam_d.mul hE
  refine hprod.congr_deriv ?_
  unfold pulledDiversification pulledSpeciation fbdSurvivalRHS
  field_simp [hlam_ne]
  ring

private lemma deriv_eq_of_eq_on_Ici {f g : ℝ → ℝ} {df dg t : ℝ} (ht : 0 ≤ t)
    (heq : ∀ s, 0 ≤ s → f s = g s) (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    df = dg := by
  have hf' : HasDerivWithinAt f df (Set.Ici (0 : ℝ)) t := hf.hasDerivWithinAt
  have hg' : HasDerivWithinAt f dg (Set.Ici (0 : ℝ)) t :=
    hg.hasDerivWithinAt.congr (fun s hs => heq s hs) (heq t ht)
  have h1 := HasDerivWithinAt.derivWithin hf' (uniqueDiffOn_Ici (0 : ℝ) t ht)
  have h2 := HasDerivWithinAt.derivWithin hg' (uniqueDiffOn_Ici (0 : ℝ) t ht)
  exact h1.symm.trans h2

private lemma eventually_pos_right_of_hasDerivAt_zero {g : ℝ → ℝ} {d : ℝ}
    (hg0 : g 0 = 0) (hg : HasDerivAt g d 0) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → 0 < g t := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (g t - g 0)) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * (g t - g 0) :=
    hslope.eventually (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  rcases mem_nhds_iff_exists_Ioo_subset.mp hev with ⟨a, b, ⟨ha, hb⟩, hsub⟩
  refine ⟨b, hb, fun t ht0 htb => ?_⟩
  have hmem : t ∈ Set.Ioo a b := ⟨lt_trans ha ht0, htb⟩
  have hpos : 0 < t⁻¹ * (g t - g 0) := hsub hmem ht0.ne'
  rw [hg0, sub_zero] at hpos
  have hmul := mul_pos ht0 hpos
  rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul

private lemma eventually_ne_right_of_hasDerivAt_zero {g : ℝ → ℝ} {d : ℝ}
    (hg0 : g 0 = 0) (hg : HasDerivAt g d 0) (hd : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → g t ≠ 0 := by
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · have hneg0 : (-g) 0 = 0 := by simp [hg0]
    have hnegd : HasDerivAt (-g) (-d) 0 := hg.neg
    rcases eventually_pos_right_of_hasDerivAt_zero hneg0 hnegd (neg_pos.mpr hlt) with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
    have hpt : 0 < -g t := h t ht0 htδ
    linarith
  · rcases eventually_pos_right_of_hasDerivAt_zero hg0 hg hgt with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun t ht0 htδ => (h t ht0 htδ).ne'⟩

theorem fbd_pulledSpeciation_breaks_congruence
    {lam1 lam1' mu1 E1 lam2 lam2' mu2 E2 psi : ℝ → ℝ}
    (hlam1_pos : ∀ t, 0 ≤ t → 0 < lam1 t)
    (hlam2_pos : ∀ t, 0 ≤ t → 0 < lam2 t)
    (hpsi_pos : ∀ t, 0 ≤ t → 0 < psi t)
    (hlam1_d : ∀ t, 0 ≤ t → HasDerivAt lam1 (lam1' t) t)
    (hlam2_d : ∀ t, 0 ≤ t → HasDerivAt lam2 (lam2' t) t)
    (hE1_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E1 s)
      (bdsRiccatiRHS (lam1 t) (mu1 t) (psi t) (1 - E1 t)) t)
    (hE2_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E2 s)
      (bdsRiccatiRHS (lam2 t) (mu2 t) (psi t) (1 - E2 t)) t)
    (hrp_eq : ∀ t, 0 ≤ t → pulledDiversification lam1 lam1' mu1 t =
      pulledDiversification lam2 lam2' mu2 t)
    (hlp_eq : ∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam2 E2 t) :
    ∀ t, 0 ≤ t → lam1 t = lam2 t ∧ mu1 t = mu2 t := by
  have hlam_eq : ∀ t, 0 ≤ t → lam1 t = lam2 t := by
    intro t ht
    have hd1 := hasDerivAt_fbd_pulledSpeciation (hlam1_pos t ht).ne' (hlam1_d t ht) (hE1_d t ht)
    have hd2 := hasDerivAt_fbd_pulledSpeciation (hlam2_pos t ht).ne' (hlam2_d t ht) (hE2_d t ht)
    have hdu := deriv_eq_of_eq_on_Ici ht hlp_eq hd1 hd2
    rw [hrp_eq t ht, hlp_eq t ht] at hdu
    have hmul : psi t * lam1 t = psi t * lam2 t := by linarith
    exact mul_left_cancel₀ (hpsi_pos t ht).ne' hmul
  intro t ht
  refine ⟨hlam_eq t ht, ?_⟩
  have hlam'_eq : lam1' t = lam2' t :=
    deriv_eq_of_eq_on_Ici ht hlam_eq (hlam1_d t ht) (hlam2_d t ht)
  have hrp := hrp_eq t ht
  unfold pulledDiversification at hrp
  rw [hlam_eq t ht, hlam'_eq] at hrp
  linarith

theorem fbd_serial_sampling_recovers_rates
    {lam mu psi psi' E rSA' : ℝ → ℝ} {t : ℝ}
    (hpsi_ne : psi t ≠ 0)
    (hE_ne : E t ≠ 0)
    (hpsi_d : HasDerivAt psi (psi' t) t)
    (hE_d : HasDerivAt (fun s => 1 - E s)
      (bdsRiccatiRHS (lam t) (mu t) (psi t) (1 - E t)) t)
    (hrSA_d : HasDerivAt (fbdSampledAncestorRate psi E) (rSA' t) t) :
    let lp := pulledSpeciation lam E
    let rSA := fbdSampledAncestorRate psi E
    let rTip := fbdSerialTipRate psi E
    fbdRecoverE psi rSA t = E t ∧
      fbdRecoverLambda psi lp rSA t = lam t ∧
      fbdRecoverMu psi psi' lp rSA rSA' rTip t = mu t := by
  dsimp only
  have hE := hasDerivAt_of_fbd_riccati hE_d
  have hprod : HasDerivAt (fbdSampledAncestorRate psi E)
      (psi' t * E t + psi t * fbdSurvivalRHS (lam t) (mu t) (psi t) (E t)) t :=
    hpsi_d.mul hE
  have hrSA'_eq : rSA' t =
      psi' t * E t + psi t * fbdSurvivalRHS (lam t) (mu t) (psi t) (E t) :=
    hrSA_d.unique hprod
  refine ⟨?_, ?_, ?_⟩
  · unfold fbdRecoverE fbdSampledAncestorRate
    field_simp [hpsi_ne]
  · unfold fbdRecoverLambda pulledSpeciation fbdSampledAncestorRate
    field_simp [hpsi_ne, hE_ne]
  · unfold fbdRecoverMu pulledSpeciation fbdSampledAncestorRate fbdSerialTipRate
    rw [hrSA'_eq]
    unfold fbdSurvivalRHS
    field_simp [hpsi_ne, hE_ne]
    ring

theorem fbd_serial_sampling_breaks_louca_pennell
    {lam1 mu1 E1 lam2 mu2 E2 psi psi' : ℝ → ℝ}
    (hpsi_pos : ∀ t, 0 ≤ t → 0 < psi t)
    (hpsi_d : ∀ t, 0 ≤ t → HasDerivAt psi (psi' t) t)
    (hE1_pos : ∀ t, 0 ≤ t → 0 < E1 t)
    (hE2_pos : ∀ t, 0 ≤ t → 0 < E2 t)
    (hE1_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E1 s)
      (bdsRiccatiRHS (lam1 t) (mu1 t) (psi t) (1 - E1 t)) t)
    (hE2_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E2 s)
      (bdsRiccatiRHS (lam2 t) (mu2 t) (psi t) (1 - E2 t)) t)
    (hlp_eq : ∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam2 E2 t)
    (hser : (∀ t, 0 ≤ t → fbdSampledAncestorRate psi E1 t = fbdSampledAncestorRate psi E2 t) ∨
      (∀ t, 0 ≤ t → fbdSerialTipRate psi E1 t = fbdSerialTipRate psi E2 t)) :
    ∀ t, 0 ≤ t → E1 t = E2 t ∧ lam1 t = lam2 t ∧ mu1 t = mu2 t := by
  have hrSA_eq : ∀ t, 0 ≤ t →
      fbdSampledAncestorRate psi E1 t = fbdSampledAncestorRate psi E2 t := by
    rcases hser with h | h
    · exact h
    · intro t ht
      have h1 := fbdSampledAncestorRate_add_serialTipRate psi E1 t
      have h2 := fbdSampledAncestorRate_add_serialTipRate psi E2 t
      linarith [h t ht]
  have hrTip_eq : ∀ t, 0 ≤ t → fbdSerialTipRate psi E1 t = fbdSerialTipRate psi E2 t := by
    intro t ht
    have h1 := fbdSampledAncestorRate_add_serialTipRate psi E1 t
    have h2 := fbdSampledAncestorRate_add_serialTipRate psi E2 t
    linarith [hrSA_eq t ht]
  let rSA1' : ℝ → ℝ := fun t =>
    psi' t * E1 t + psi t * fbdSurvivalRHS (lam1 t) (mu1 t) (psi t) (E1 t)
  let rSA2' : ℝ → ℝ := fun t =>
    psi' t * E2 t + psi t * fbdSurvivalRHS (lam2 t) (mu2 t) (psi t) (E2 t)
  intro t ht
  have hd1 : HasDerivAt (fbdSampledAncestorRate psi E1) (rSA1' t) t :=
    (hpsi_d t ht).mul (hasDerivAt_of_fbd_riccati (hE1_d t ht))
  have hd2 : HasDerivAt (fbdSampledAncestorRate psi E2) (rSA2' t) t :=
    (hpsi_d t ht).mul (hasDerivAt_of_fbd_riccati (hE2_d t ht))
  have hrSA'_eq : rSA1' t = rSA2' t := deriv_eq_of_eq_on_Ici ht hrSA_eq hd1 hd2
  have hrec1 := fbd_serial_sampling_recovers_rates (hpsi_pos t ht).ne' (hE1_pos t ht).ne'
    (hpsi_d t ht) (hE1_d t ht) hd1
  have hrec2 := fbd_serial_sampling_recovers_rates (hpsi_pos t ht).ne' (hE2_pos t ht).ne'
    (hpsi_d t ht) (hE2_d t ht) hd2
  dsimp only at hrec1 hrec2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrec1.1, ← hrec2.1]
    unfold fbdRecoverE
    rw [hrSA_eq t ht]
  · rw [← hrec1.2.1, ← hrec2.2.1]
    unfold fbdRecoverLambda
    rw [hlp_eq t ht, hrSA_eq t ht]
  · rw [← hrec1.2.2, ← hrec2.2.2]
    unfold fbdRecoverMu
    rw [hlp_eq t ht, hrSA_eq t ht, hrTip_eq t ht, hrSA'_eq]

theorem fbd_riccati_deriv_separates_at_zero
    {lam0 lam0' mu0 p0_0 lam1 lam1' mu1 p0_1 psi : ℝ → ℝ}
    (hlam0_ne : lam0 0 ≠ 0) (hlam1_ne : lam1 0 ≠ 0) (hpsi0 : 0 < psi 0)
    (hlam0_d : HasDerivAt lam0 (lam0' 0) 0) (hlam1_d : HasDerivAt lam1 (lam1' 0) 0)
    (hp0_0_d : HasDerivAt p0_0 (bdsRiccatiRHS (lam0 0) (mu0 0) (psi 0) (p0_0 0)) 0)
    (hp0_1_d : HasDerivAt p0_1 (bdsRiccatiRHS (lam1 0) (mu1 0) (psi 0) (p0_1 0)) 0)
    (hrp0 : pulledDiversification lam0 lam0' mu0 0 = pulledDiversification lam1 lam1' mu1 0)
    (hlp0 : pulledSpeciation lam0 (fun s => 1 - p0_0 s) 0 =
      pulledSpeciation lam1 (fun s => 1 - p0_1 s) 0)
    (hlam_ne : lam1 0 ≠ lam0 0) :
    let E0_fbd := fun s => 1 - p0_0 s
    let E1_fbd := fun s => 1 - p0_1 s
    HasDerivAt (fun s => pulledSpeciation lam1 E1_fbd s - pulledSpeciation lam0 E0_fbd s)
      (psi 0 * (lam1 0 - lam0 0)) 0 ∧
    psi 0 * (lam1 0 - lam0 0) ≠ 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t := by
  intro E0_fbd E1_fbd
  have hE0_d : HasDerivAt (fun s => 1 - E0_fbd s)
      (bdsRiccatiRHS (lam0 0) (mu0 0) (psi 0) (1 - E0_fbd 0)) 0 := by
    have heq : (fun s => 1 - E0_fbd s) = p0_0 := by
      funext s
      dsimp [E0_fbd]
      ring
    rw [heq, congrFun heq 0]
    exact hp0_0_d
  have hE1_d : HasDerivAt (fun s => 1 - E1_fbd s)
      (bdsRiccatiRHS (lam1 0) (mu1 0) (psi 0) (1 - E1_fbd 0)) 0 := by
    have heq : (fun s => 1 - E1_fbd s) = p0_1 := by
      funext s
      dsimp [E1_fbd]
      ring
    rw [heq, congrFun heq 0]
    exact hp0_1_d
  have hd0 := hasDerivAt_fbd_pulledSpeciation hlam0_ne hlam0_d hE0_d
  have hd1 := hasDerivAt_fbd_pulledSpeciation hlam1_ne hlam1_d hE1_d
  have hsub : HasDerivAt
      (fun s => pulledSpeciation lam1 E1_fbd s - pulledSpeciation lam0 E0_fbd s)
      (psi 0 * (lam1 0 - lam0 0)) 0 := by
    refine (hd1.sub hd0).congr_deriv ?_
    rw [← hrp0, ← hlp0]
    ring
  have hne : psi 0 * (lam1 0 - lam0 0) ≠ 0 :=
    mul_ne_zero hpsi0.ne' (sub_ne_zero.mpr hlam_ne)
  have hg0 : pulledSpeciation lam1 E1_fbd 0 - pulledSpeciation lam0 E0_fbd 0 = 0 := by
    rw [hlp0, sub_self]
  rcases eventually_ne_right_of_hasDerivAt_zero hg0 hsub hne with ⟨δ, hδ, hsep⟩
  refine ⟨hsub, hne, δ, hδ, fun t ht0 htδ => ?_⟩
  exact sub_ne_zero.mp (hsep t ht0 htδ)

theorem louca_pennell_congruent_separated_by_serial_sampling
    {rho : ℝ} {lam0 lam0' mu0 E0 q0 lam1 lam1' psi p0_0 p0_1 : ℝ → ℝ}
    (hrho_pos : 0 < rho)
    (hlam0_pos : ∀ t, 0 ≤ t → 0 < lam0 t)
    (hlam0_d : ∀ t, 0 ≤ t → HasDerivAt lam0 (lam0' t) t)
    (hlam1_pos : ∀ t, 0 ≤ t → 0 < lam1 t)
    (hlam1_d : ∀ t, 0 ≤ t → HasDerivAt lam1 (lam1' t) t)
    (hlam1_init : lam1 0 = lam0 0)
    (hlam_diff : ∃ t₀, 0 ≤ t₀ ∧ lam1 t₀ ≠ lam0 t₀)
    (hpsi_pos : ∀ t, 0 ≤ t → 0 < psi t)
    (hp0_0_init : p0_0 0 = 1 - rho)
    (hp0_1_init : p0_1 0 = 1 - rho)
    (hp0_0_d : ∀ t, 0 ≤ t →
      HasDerivAt p0_0 (bdsRiccatiRHS (lam0 t) (mu0 t) (psi t) (p0_0 t)) t)
    (hp0_1_d : ∀ t, 0 ≤ t →
      HasDerivAt p0_1
        (bdsRiccatiRHS (lam1 t) (congruentMu lam0 lam0' mu0 lam1 lam1' t) (psi t) (p0_1 t)) t) :
    let mu1 := congruentMu lam0 lam0' mu0 lam1 lam1'
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    let E0_fbd := fun t => 1 - p0_0 t
    let E1_fbd := fun t => 1 - p0_1 t
    (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
      extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
      extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) ∧
    (∃ t, 0 ≤ t ∧ pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t) ∧
    (mu1 0 ≠ mu0 0 →
      bdsRiccatiRHS (lam1 0) (mu1 0) (psi 0) (p0_1 0) -
          bdsRiccatiRHS (lam0 0) (mu0 0) (psi 0) (p0_0 0) = (mu1 0 - mu0 0) * rho ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
        p0_1 t ≠ p0_0 t ∧
        fbdSampledAncestorRate psi E1_fbd t ≠ fbdSampledAncestorRate psi E0_fbd t ∧
        fbdSerialTipRate psi E1_fbd t ≠ fbdSerialTipRate psi E0_fbd t) := by
  intro mu1 E1 q1 E0_fbd E1_fbd
  have hps_ext : ∀ t, 0 ≤ t → pulledSpeciation lam1 E1 t = pulledSpeciation lam0 E0 t := by
    intro t ht
    unfold pulledSpeciation E1 congruentE
    field_simp [(hlam1_pos t ht).ne']
  have hbf_ext : ∀ t, 0 ≤ t → extantBranchFactor rho E1 q1 t = extantBranchFactor rho E0 q0 t := by
    intro t ht
    unfold extantBranchFactor E1 q1 congruentE congruentQ
    have hr : lam0 t / lam1 t ≠ 0 := div_ne_zero (hlam0_pos t ht).ne' (hlam1_pos t ht).ne'
    calc
      rho * ((lam0 t / lam1 t) * q0 t) / ((lam0 t / lam1 t) * E0 t) =
          ((lam0 t / lam1 t) * (rho * q0 t)) / ((lam0 t / lam1 t) * E0 t) := by ring
      _ = (rho * q0 t) / E0 t := mul_div_mul_left _ _ hr
  have hext : ∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
      extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
      extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes := by
    intro m tRoot nodes htRoot hnodes
    constructor
    · unfold extantCrownTimetreeLik
      rw [hbf_ext tRoot htRoot]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hps_ext (nodes i) (hnodes i), hbf_ext (nodes i) (hnodes i)]
    · unfold extantStemTimetreeLik
      rw [hbf_ext tRoot htRoot]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hps_ext (nodes i) (hnodes i), hbf_ext (nodes i) (hnodes i)]
  have hE0_fbd_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E0_fbd s)
      (bdsRiccatiRHS (lam0 t) (mu0 t) (psi t) (1 - E0_fbd t)) t := by
    intro t ht
    have heq : (fun s => 1 - E0_fbd s) = p0_0 := by
      funext s
      dsimp [E0_fbd]
      ring
    rw [heq, congrFun heq t]
    exact hp0_0_d t ht
  have hE1_fbd_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E1_fbd s)
      (bdsRiccatiRHS (lam1 t) (mu1 t) (psi t) (1 - E1_fbd t)) t := by
    intro t ht
    have heq : (fun s => 1 - E1_fbd s) = p0_1 := by
      funext s
      dsimp [E1_fbd]
      ring
    rw [heq, congrFun heq t]
    exact hp0_1_d t ht
  have hrp_eq : ∀ t, 0 ≤ t →
      pulledDiversification lam1 lam1' mu1 t = pulledDiversification lam0 lam0' mu0 t := by
    intro t _
    dsimp [mu1, congruentMu, pulledDiversification]
    ring
  have hlp_sep : ∃ t, 0 ≤ t ∧ pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t := by
    by_contra hall
    push Not at hall
    have heq := fbd_pulledSpeciation_breaks_congruence hlam1_pos hlam0_pos hpsi_pos
      hlam1_d hlam0_d hE1_fbd_d hE0_fbd_d hrp_eq hall
    rcases hlam_diff with ⟨t₀, ht₀, hne⟩
    exact hne (heq t₀ ht₀).1
  refine ⟨hext, hlp_sep, ?_⟩
  intro hmu_ne
  have hgap : bdsRiccatiRHS (lam1 0) (mu1 0) (psi 0) (p0_1 0) -
      bdsRiccatiRHS (lam0 0) (mu0 0) (psi 0) (p0_0 0) = (mu1 0 - mu0 0) * rho := by
    unfold bdsRiccatiRHS
    rw [hlam1_init, hp0_0_init, hp0_1_init]
    ring
  refine ⟨hgap, ?_⟩
  have hsub_d : HasDerivAt (fun s => p0_1 s - p0_0 s) ((mu1 0 - mu0 0) * rho) 0 := by
    have hd := (hp0_1_d 0 le_rfl).sub (hp0_0_d 0 le_rfl)
    refine hd.congr_deriv ?_
    exact hgap
  have hg0 : p0_1 0 - p0_0 0 = 0 := by rw [hp0_0_init, hp0_1_init, sub_self]
  have hd_ne : (mu1 0 - mu0 0) * rho ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hmu_ne) hrho_pos.ne'
  rcases eventually_ne_right_of_hasDerivAt_zero hg0 hsub_d hd_ne with ⟨δ, hδ, hsep⟩
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  have hp_ne : p0_1 t ≠ p0_0 t := sub_ne_zero.mp (hsep t ht0 htδ)
  have hE_ne : E1_fbd t ≠ E0_fbd t := by
    intro hE
    apply hp_ne
    dsimp [E0_fbd, E1_fbd] at hE
    linarith
  have hSA_ne : fbdSampledAncestorRate psi E1_fbd t ≠ fbdSampledAncestorRate psi E0_fbd t := by
    intro hSA
    unfold fbdSampledAncestorRate at hSA
    exact hE_ne (mul_left_cancel₀ (hpsi_pos t ht0.le).ne' hSA)
  have hTip_ne : fbdSerialTipRate psi E1_fbd t ≠ fbdSerialTipRate psi E0_fbd t := by
    intro hTip
    apply hSA_ne
    have h1 := fbdSampledAncestorRate_add_serialTipRate psi E1_fbd t
    have h2 := fbdSampledAncestorRate_add_serialTipRate psi E0_fbd t
    linarith
  exact ⟨hp_ne, hSA_ne, hTip_ne⟩

theorem louca_pennell_yule_vs_accelerating_bd_separated_by_fbd {rho psi : ℝ}
    {p0_0 p0_1 : ℝ → ℝ}
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hpsi : 0 < psi)
    (hp0_0_init : p0_0 0 = 1 - rho) (hp0_1_init : p0_1 0 = 1 - rho)
    (hp0_0_d : ∀ t, 0 ≤ t → HasDerivAt p0_0 (bdsRiccatiRHS 1 0 psi (p0_0 t)) t)
    (hp0_1_d : ∀ t, 0 ≤ t →
      HasDerivAt p0_1 (bdsRiccatiRHS (1 + t) (t + 1 / (1 + t)) psi (p0_1 t)) t) :
    let lam0 : ℝ → ℝ := fun _ => 1
    let E0 : ℝ → ℝ := fun t => rho / (rho + (1 - rho) * Real.exp (-t))
    let q0 : ℝ → ℝ := fun t => Real.exp (-t) / (rho + (1 - rho) * Real.exp (-t)) ^ 2
    let lam1 : ℝ → ℝ := fun t => 1 + t
    let E1 := congruentE lam0 lam1 E0
    let q1 := congruentQ lam0 lam1 q0
    let E0_fbd := fun t => 1 - p0_0 t
    let E1_fbd := fun t => 1 - p0_1 t
    (∀ {m : ℕ} (tRoot : ℝ) (nodes : Fin m → ℝ), 0 ≤ tRoot → (∀ i, 0 ≤ nodes i) →
      extantCrownTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantCrownTimetreeLik rho lam0 E0 q0 tRoot nodes ∧
      extantStemTimetreeLik rho lam1 E1 q1 tRoot nodes =
        extantStemTimetreeLik rho lam0 E0 q0 tRoot nodes) ∧
    bdsRiccatiRHS 1 0 psi (p0_0 0) + rho =
      bdsRiccatiRHS (1 + 0) (0 + 1 / (1 + 0)) psi (p0_1 0) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      p0_0 t < p0_1 t ∧
      fbdSampledAncestorRate (fun _ => psi) E1_fbd t <
        fbdSampledAncestorRate (fun _ => psi) E0_fbd t ∧
      fbdSerialTipRate (fun _ => psi) E0_fbd t <
        fbdSerialTipRate (fun _ => psi) E1_fbd t) ∧
    (∃ t, 0 ≤ t ∧ pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t) := by
  intro lam0 E0 q0 lam1 E1 q1 E0_fbd E1_fbd
  have hw := louca_pennell_yule_vs_accelerating_bd_witness hrho0 hrho1
  have hgap : bdsRiccatiRHS 1 0 psi (p0_0 0) + rho =
      bdsRiccatiRHS (1 + 0) (0 + 1 / (1 + 0)) psi (p0_1 0) := by
    unfold bdsRiccatiRHS
    rw [hp0_0_init, hp0_1_init]
    ring
  have hsub_d : HasDerivAt (fun s => p0_1 s - p0_0 s) rho 0 := by
    refine ((hp0_1_d 0 le_rfl).sub (hp0_0_d 0 le_rfl)).congr_deriv ?_
    linarith
  have hg0 : p0_1 0 - p0_0 0 = 0 := by rw [hp0_0_init, hp0_1_init, sub_self]
  rcases eventually_pos_right_of_hasDerivAt_zero hg0 hsub_d hrho0 with ⟨δ, hδ, hpos⟩
  have hlocal : ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      p0_0 t < p0_1 t ∧
      fbdSampledAncestorRate (fun _ => psi) E1_fbd t <
        fbdSampledAncestorRate (fun _ => psi) E0_fbd t ∧
      fbdSerialTipRate (fun _ => psi) E0_fbd t <
        fbdSerialTipRate (fun _ => psi) E1_fbd t := by
    refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
    have hp_lt : p0_0 t < p0_1 t := sub_pos.mp (hpos t ht0 htδ)
    have hE_lt : E1_fbd t < E0_fbd t := by
      dsimp [E0_fbd, E1_fbd]
      linarith
    have hSA_lt :
        fbdSampledAncestorRate (fun _ => psi) E1_fbd t <
          fbdSampledAncestorRate (fun _ => psi) E0_fbd t := by
      unfold fbdSampledAncestorRate
      exact mul_lt_mul_of_pos_left hE_lt hpsi
    have hTip_lt :
        fbdSerialTipRate (fun _ => psi) E0_fbd t <
          fbdSerialTipRate (fun _ => psi) E1_fbd t := by
      have h1 := fbdSampledAncestorRate_add_serialTipRate (fun _ => psi) E1_fbd t
      have h2 := fbdSampledAncestorRate_add_serialTipRate (fun _ => psi) E0_fbd t
      linarith
    exact ⟨hp_lt, hSA_lt, hTip_lt⟩
  have hlp_sep : ∃ t, 0 ≤ t ∧ pulledSpeciation lam1 E1_fbd t ≠ pulledSpeciation lam0 E0_fbd t := by
    by_contra hall
    push Not at hall
    have hE0_fbd_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E0_fbd s)
        (bdsRiccatiRHS (lam0 t) ((fun _ : ℝ => (0 : ℝ)) t) ((fun _ : ℝ => psi) t)
          (1 - E0_fbd t)) t := by
      intro t ht
      have heq : (fun s => 1 - E0_fbd s) = p0_0 := by
        funext s
        dsimp [E0_fbd]
        ring
      rw [heq, congrFun heq t]
      exact hp0_0_d t ht
    have hE1_fbd_d : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 - E1_fbd s)
        (bdsRiccatiRHS (lam1 t) ((fun s : ℝ => s + 1 / (1 + s)) t) ((fun _ : ℝ => psi) t)
          (1 - E1_fbd t)) t := by
      intro t ht
      have heq : (fun s => 1 - E1_fbd s) = p0_1 := by
        funext s
        dsimp [E1_fbd]
        ring
      rw [heq, congrFun heq t]
      exact hp0_1_d t ht
    have hlam0_d : ∀ t, 0 ≤ t → HasDerivAt lam0 ((fun _ : ℝ => (0 : ℝ)) t) t := fun t _ =>
      hasDerivAt_const t 1
    have hlam1_d : ∀ t, 0 ≤ t → HasDerivAt lam1 ((fun _ : ℝ => (1 : ℝ)) t) t := fun t _ => by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hrp_eq : ∀ t, 0 ≤ t →
        pulledDiversification lam1 (fun _ => 1) (fun s => s + 1 / (1 + s)) t =
          pulledDiversification lam0 (fun _ => 0) (fun _ => 0) t := by
      intro t _
      dsimp [pulledDiversification, lam0, lam1]
      ring
    have heq := fbd_pulledSpeciation_breaks_congruence
      (fun t ht => by dsimp [lam1]; linarith)
      (fun _ _ => by dsimp [lam0]; norm_num)
      (fun _ _ => hpsi) hlam1_d hlam0_d hE1_fbd_d hE0_fbd_d hrp_eq hall
    have h1 := (heq 1 (by norm_num)).1
    dsimp [lam0, lam1] at h1
    linarith
  exact ⟨hw.2.2.2.2.2.2.2.2.2, hgap, hlocal, hlp_sep⟩

end FbdIdentifiabilityBreaking

section AdnaHorizonBreaking

open Rhone.Statistics.ARG.DemographicInversion
open Rhone.Statistics.InformationLimits Rhone.Statistics.DependenceBudget

noncomputable def presentDayEpochInfo (n : ℕ) (M_eff tA : ℝ) : ℝ :=
  M_eff * kingmanDoublingCoal n tA

noncomputable def adnaSingleTreeCoalProb (nA : ℕ) (Δ : ℝ) : ℝ :=
  1 - Real.exp (-(pairRate nA * Δ))

noncomputable def adnaEpochFisherInfo (nA : ℕ) (M_eff Δ : ℝ) : ℝ :=
  M_eff * adnaSingleTreeCoalProb nA Δ

noncomputable def combinedEpochFisherInfo (n nA : ℕ) (M_eff tA Δ : ℝ) : ℝ :=
  presentDayEpochInfo n M_eff tA + adnaEpochFisherInfo nA M_eff Δ

noncomputable def cramerRaoBound (I : ℝ) : ℝ :=
  1 / I

theorem adnaSingleTreeCoalProb_mem_Ioo {nA : ℕ} (hnA : 2 ≤ nA) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < adnaSingleTreeCoalProb nA Δ ∧ adnaSingleTreeCoalProb nA Δ < 1 := by
  unfold adnaSingleTreeCoalProb
  have hpr : 0 < pairRate nA := pairRate_pos hnA
  have hneg : -(pairRate nA * Δ) < 0 := neg_lt_zero.mpr (mul_pos hpr hΔ)
  have hexp_lt : Real.exp (-(pairRate nA * Δ)) < 1 := by
    simpa using Real.exp_lt_exp.mpr hneg
  have hexp_pos : 0 < Real.exp (-(pairRate nA * Δ)) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

theorem adnaSingleTreeCoalProb_ge_pair {nA : ℕ} (hnA : 2 ≤ nA) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    1 - Real.exp (-Δ) ≤ adnaSingleTreeCoalProb nA Δ := by
  unfold adnaSingleTreeCoalProb
  have hpr1 : (1 : ℝ) ≤ pairRate nA := by
    unfold pairRate
    have hnA' : (2 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hnA
    nlinarith
  have hmul : Δ ≤ pairRate nA * Δ := by nlinarith
  have hexp : Real.exp (-(pairRate nA * Δ)) ≤ Real.exp (-Δ) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

theorem adnaSingleTreeCoalProb_strictMono {n1 n2 : ℕ} (hn1 : 2 ≤ n1) (h12 : n1 < n2)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    adnaSingleTreeCoalProb n1 Δ < adnaSingleTreeCoalProb n2 Δ := by
  unfold adnaSingleTreeCoalProb
  have hpr_lt : pairRate n1 < pairRate n2 := by
    unfold pairRate
    have h1 : (2 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1
    have hlt : (n1 : ℝ) < (n2 : ℝ) := by exact_mod_cast h12
    nlinarith
  have hmul : pairRate n1 * Δ < pairRate n2 * Δ := mul_lt_mul_of_pos_right hpr_lt hΔ
  have hexp : Real.exp (-(pairRate n2 * Δ)) < Real.exp (-(pairRate n1 * Δ)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem presentDayEpochInfo_le_exp_decay {n : ℕ} (hn : 2 ≤ n) {M_eff tA : ℝ}
    (hM : 0 ≤ M_eff) (ht : 1 ≤ tA) :
    presentDayEpochInfo n M_eff tA ≤ 3 * M_eff * Real.exp (-tA + 55 / 100) := by
  unfold presentDayEpochInfo
  have henv := (kingmanDoublingCoal_envelope_055 hn ht).2
  have hc3 := kingmanHorizonConst_lt_three n
  have hexp_pos : 0 < Real.exp (-tA + 55 / 100) := Real.exp_pos _
  have hkd : kingmanDoublingCoal n tA ≤ 3 * Real.exp (-tA + 55 / 100) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hkd hM
  linarith

theorem adna_breaks_present_day_arg_horizon {n nA : ℕ} (hn : 2 ≤ n) (hnA : 2 ≤ nA)
    {M_eff tA Δ R : ℝ} (hM : 0 < M_eff) (ht : 1 ≤ tA) (hΔ : 0 < Δ) (hR : 0 < R) :
    M_eff * (1 - Real.exp (-Δ)) ≤ adnaEpochFisherInfo nA M_eff Δ ∧
    0 < adnaEpochFisherInfo nA M_eff Δ ∧
    cramerRaoBound (combinedEpochFisherInfo n nA M_eff tA Δ) <
      cramerRaoBound (presentDayEpochInfo n M_eff tA) ∧
    (Real.log (3 * R / (1 - Real.exp (-Δ))) + 55 / 100 < tA →
      R * presentDayEpochInfo n M_eff tA < adnaEpochFisherInfo nA M_eff Δ) := by
  have hlb : M_eff * (1 - Real.exp (-Δ)) ≤ adnaEpochFisherInfo nA M_eff Δ := by
    unfold adnaEpochFisherInfo
    exact mul_le_mul_of_nonneg_left (adnaSingleTreeCoalProb_ge_pair hnA hΔ.le) hM.le
  have hadna_pos : 0 < adnaEpochFisherInfo nA M_eff Δ := by
    unfold adnaEpochFisherInfo
    exact mul_pos hM (adnaSingleTreeCoalProb_mem_Ioo hnA hΔ).1
  have hpres_pos : 0 < presentDayEpochInfo n M_eff tA := by
    unfold presentDayEpochInfo
    have hlo := (kingmanDoublingCoal_envelope_055 hn ht).1
    have han_pos : 0 < kingmanHorizonConst n := by
      unfold kingmanHorizonConst
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos (by linarith) (by linarith)
    have hkd_pos : 0 < kingmanDoublingCoal n tA :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) han_pos) hlo
    exact mul_pos hM hkd_pos
  refine ⟨hlb, hadna_pos, ?_, ?_⟩
  · unfold cramerRaoBound combinedEpochFisherInfo
    exact one_div_lt_one_div_of_lt hpres_pos (by linarith)
  · intro htA
    have hp_pos : 0 < 1 - Real.exp (-Δ) := by
      have hexp : Real.exp (-Δ) < 1 := by
        simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hΔ)
      linarith
    set A : ℝ := 3 * R / (1 - Real.exp (-Δ))
    have hA_pos : 0 < A := div_pos (by linarith) hp_pos
    have hexp_lt : Real.exp (-tA + 55 / 100) < A⁻¹ := by
      have hlt : -tA + 55 / 100 < -Real.log A := by linarith
      have h := Real.exp_lt_exp.mpr hlt
      rwa [Real.exp_neg, Real.exp_log hA_pos] at h
    have hdec := presentDayEpochInfo_le_exp_decay hn hM.le ht
    have hstep1 : R * presentDayEpochInfo n M_eff tA ≤
        R * (3 * M_eff * Real.exp (-tA + 55 / 100)) :=
      mul_le_mul_of_nonneg_left hdec hR.le
    have hstep2 : R * (3 * M_eff * Real.exp (-tA + 55 / 100)) <
        R * (3 * M_eff * A⁻¹) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hexp_lt (by positivity)) hR
    have heq : R * (3 * M_eff * A⁻¹) = M_eff * (1 - Real.exp (-Δ)) := by
      dsimp only [A]
      field_simp [hR.ne', hp_pos.ne']
    linarith

theorem adna_overcomes_le_cam_arg_horizon {M n nA L_adna : ℕ}
    (hn : 2 ≤ n) (hnA : 2 ≤ nA) (hLadna : 0 < L_adna)
    (π : Law (Fin (M + 1)))
    {c0 ρ L_gen tA N₀ ε Δ δ : ℝ}
    (hc0 : 0 ≤ c0) (hρ : 0 ≤ ρ) (hLgen : 0 ≤ L_gen) (htA : 1 ≤ tA)
    (hN₀ : 0 < N₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hΔ : 0 < Δ) (_hδ : 0 < δ)
    (hmean : ∑ c : Fin (M + 1), π.mass c * (c.val : ℝ) ≤
      (1 + c0 * (ρ * L_gen)) * kingmanDoublingCoal n tA)
    (ht_deep : Real.log (3 * (1 + c0 * (ρ * L_gen)) * ε ^ 2 /
      ((1 - ε) * Real.log (9 / 8))) + 55 / 100 < tA)
    (hLadna_suff : 8 / (ε ^ 2 * ((L_adna : ℝ) * adnaSingleTreeCoalProb nA Δ)) ≤ δ) :
    (∀ (N_hat : Fin (M + 1) → ℝ → ℝ), (∀ c, Measurable (N_hat c)) →
      (1 / 3 : ℝ) <
        max (epochFailureProb π N₀ ε N_hat)
          (epochFailureProb π (N₀ / (1 - ε) ^ 2) ε N_hat)) ∧
    epochFailureProb
      (epochBinomialLaw L_adna (adnaSingleTreeCoalProb nA Δ)
        (adnaSingleTreeCoalProb_mem_Ioo hnA hΔ).1.le
        (adnaSingleTreeCoalProb_mem_Ioo hnA hΔ).2.le)
      N₀ ε epochMLE ≤ δ := by
  constructor
  · intro N_hat hmeas
    exact arg_beyond_uniform_horizon_impossibility hn π hc0 hρ hLgen htA hN₀ hε
      hmean ht_deep N_hat hmeas
  · have hκ := adnaSingleTreeCoalProb_mem_Ioo hnA hΔ
    exact (unconditional_binomial_epoch_mle_upper L_adna hLadna hN₀ hκ.1 hκ.2.le
      hε.1 hε.2.le).trans hLadna_suff

end AdnaHorizonBreaking

section DOptimalAdnaDesign

noncomputable def dOptLogDet {K : ℕ} (I0 w n : Fin K → ℝ) : ℝ :=
  ∑ e : Fin K, Real.log (I0 e + w e * n e)

noncomputable def waterFillingAlloc {K : ℕ} (I0 w : Fin K → ℝ) (u : ℝ) (e : Fin K) : ℝ :=
  max 0 (u - I0 e / w e)

noncomputable def waterFillingBudget {K : ℕ} (I0 w : Fin K → ℝ) (u : ℝ) : ℝ :=
  ∑ e : Fin K, waterFillingAlloc I0 w u e

theorem waterFillingAlloc_nonneg {K : ℕ} (I0 w : Fin K → ℝ) (u : ℝ) (e : Fin K) :
    0 ≤ waterFillingAlloc I0 w u e :=
  le_max_left 0 (u - I0 e / w e)

theorem waterFillingBudget_continuous {K : ℕ} (I0 w : Fin K → ℝ) :
    Continuous (waterFillingBudget I0 w) := by
  unfold waterFillingBudget waterFillingAlloc
  refine continuous_finsetSum Finset.univ fun e _ => ?_
  exact continuous_const.max (continuous_id.sub continuous_const)

theorem waterFillingBudget_mono {K : ℕ} (I0 w : Fin K → ℝ) :
    Monotone (waterFillingBudget I0 w) := by
  intro u1 u2 hu
  unfold waterFillingBudget waterFillingAlloc
  refine Finset.sum_le_sum fun e _ => ?_
  exact max_le_max_left 0 (sub_le_sub_right hu _)

private lemma waterFillingBudget_strict_of_pos {K : ℕ} (I0 w : Fin K → ℝ) {u1 u2 : ℝ}
    (h12 : u1 < u2) (hpos : 0 < waterFillingBudget I0 w u1) :
    waterFillingBudget I0 w u1 < waterFillingBudget I0 w u2 := by
  have hex : ∃ e : Fin K, 0 < waterFillingAlloc I0 w u1 e := by
    by_contra hall
    push Not at hall
    have hle : waterFillingBudget I0 w u1 ≤ 0 :=
      Finset.sum_nonpos fun e _ => hall e
    linarith
  rcases hex with ⟨e0, he0⟩
  unfold waterFillingBudget
  refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e0, Finset.mem_univ e0, ?_⟩
  · exact max_le_max_left 0 (sub_le_sub_right h12.le _)
  · unfold waterFillingAlloc at he0 ⊢
    have hsub : 0 < u1 - I0 e0 / w e0 := by
      rcases lt_max_iff.mp he0 with h0 | h1
      · exact absurd h0 (lt_irrefl 0)
      · exact h1
    rw [max_eq_right hsub.le]
    exact lt_of_lt_of_le (sub_lt_sub_right h12 _) (le_max_right 0 _)

theorem exists_waterFillingLevel {K : ℕ} (hK : 0 < K) (I0 w : Fin K → ℝ)
    (hI0 : ∀ e, 0 < I0 e) (hw : ∀ e, 0 < w e) {B : ℝ} (hB : 0 < B) :
    ∃! u : ℝ, 0 < u ∧ waterFillingBudget I0 w u = B := by
  have hzero : waterFillingBudget I0 w 0 = 0 := by
    unfold waterFillingBudget waterFillingAlloc
    refine Finset.sum_eq_zero fun e _ => ?_
    have hq : 0 < I0 e / w e := div_pos (hI0 e) (hw e)
    exact max_eq_left (by linarith)
  let e0 : Fin K := ⟨0, hK⟩
  let M : ℝ := I0 e0 / w e0 + B
  have hM_nonneg : 0 ≤ M := by
    have hq : 0 < I0 e0 / w e0 := div_pos (hI0 e0) (hw e0)
    linarith
  have hBM : B ≤ waterFillingBudget I0 w M := by
    have hterm : waterFillingAlloc I0 w M e0 = B := by
      unfold waterFillingAlloc
      have : M - I0 e0 / w e0 = B := by ring
      rw [this, max_eq_right hB.le]
    calc B = waterFillingAlloc I0 w M e0 := hterm.symm
      _ ≤ waterFillingBudget I0 w M :=
        Finset.single_le_sum (fun e _ => waterFillingAlloc_nonneg I0 w M e) (Finset.mem_univ e0)
  have hmem : B ∈ Set.Icc (waterFillingBudget I0 w 0) (waterFillingBudget I0 w M) := by
    rw [hzero]
    exact ⟨hB.le, hBM⟩
  rcases intermediate_value_Icc hM_nonneg (waterFillingBudget_continuous I0 w).continuousOn hmem
    with ⟨u, huIcc, huB⟩
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with h0 | hpos
    · exfalso
      rw [← h0, hzero] at huB
      linarith
    · exact hpos
  refine ⟨u, ⟨hu_pos, huB⟩, ?_⟩
  rintro u' ⟨_, hu'B⟩
  rcases lt_trichotomy u' u with hlt | heq | hgt
  · have hltB := waterFillingBudget_strict_of_pos I0 w hlt (by linarith)
    linarith
  · exact heq
  · have hltB := waterFillingBudget_strict_of_pos I0 w hgt (by linarith)
    linarith

private lemma waterFilling_term_le {K : ℕ} (I0 w : Fin K → ℝ)
    (hI0 : ∀ e, 0 < I0 e) (hw : ∀ e, 0 < w e) {u : ℝ} (hu : 0 < u)
    (n : Fin K → ℝ) (hn : ∀ e, 0 ≤ n e) (e : Fin K) :
    Real.log (I0 e + w e * n e) - Real.log (I0 e + w e * waterFillingAlloc I0 w u e) ≤
      (n e - waterFillingAlloc I0 w u e) / u := by
  set nS := waterFillingAlloc I0 w u e
  set x := I0 e + w e * n e
  set xS := I0 e + w e * nS
  have hnS : 0 ≤ nS := waterFillingAlloc_nonneg I0 w u e
  have hx : 0 < x := by
    have : 0 ≤ w e * n e := mul_nonneg (hw e).le (hn e)
    linarith [hI0 e]
  have hxS : 0 < xS := by
    have : 0 ≤ w e * nS := mul_nonneg (hw e).le hnS
    linarith [hI0 e]
  have hlog : Real.log x - Real.log xS ≤ x / xS - 1 := by
    rw [← Real.log_div hx.ne' hxS.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hxS)
  have hdiff : x / xS - 1 = w e * (n e - nS) / xS := by
    have : x - xS = w e * (n e - nS) := by ring
    rw [div_sub_one hxS.ne', this]
  have hlin : w e * (n e - nS) / xS ≤ (n e - nS) / u := by
    by_cases hle : u ≤ I0 e / w e
    · have hnS0 : nS = 0 := max_eq_left (sub_nonpos.mpr hle)
      have hxS_eq : xS = I0 e := by simp [xS, hnS0]
      have hwu_le : w e * u ≤ xS := by
        rw [hxS_eq]
        exact (le_div_iff₀ (hw e)).mp hle |> fun h => by linarith
      have hinv : w e / xS ≤ 1 / u := by
        rw [div_le_div_iff₀ hxS hu]
        linarith
      have h1 : w e * (n e - nS) / xS = (w e / xS) * (n e - nS) := by ring
      have h2 : (n e - nS) / u = (1 / u) * (n e - nS) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right hinv ?_
      rw [hnS0, sub_zero]
      exact hn e
    · have hlt : I0 e / w e < u := not_le.mp hle
      have hnS_eq : nS = u - I0 e / w e := max_eq_right (sub_nonneg.mpr hlt.le)
      have hxS_eq : xS = w e * u := by
        simp only [xS, hnS_eq]
        field_simp [(hw e).ne']
        ring
      rw [hxS_eq]
      have : w e * (n e - nS) / (w e * u) = (n e - nS) / u := by
        field_simp [(hw e).ne', hu.ne']
      rw [this]
  linarith

private lemma waterFilling_term_lt {K : ℕ} (I0 w : Fin K → ℝ)
    (hI0 : ∀ e, 0 < I0 e) (hw : ∀ e, 0 < w e) {u : ℝ} (hu : 0 < u)
    (n : Fin K → ℝ) (hn : ∀ e, 0 ≤ n e) (e : Fin K)
    (hne : n e ≠ waterFillingAlloc I0 w u e) :
    Real.log (I0 e + w e * n e) - Real.log (I0 e + w e * waterFillingAlloc I0 w u e) <
      (n e - waterFillingAlloc I0 w u e) / u := by
  set nS := waterFillingAlloc I0 w u e
  set x := I0 e + w e * n e
  set xS := I0 e + w e * nS
  have hnS : 0 ≤ nS := waterFillingAlloc_nonneg I0 w u e
  have hx : 0 < x := by
    have : 0 ≤ w e * n e := mul_nonneg (hw e).le (hn e)
    linarith [hI0 e]
  have hxS : 0 < xS := by
    have : 0 ≤ w e * nS := mul_nonneg (hw e).le hnS
    linarith [hI0 e]
  have hxne : x ≠ xS := by
    intro h
    apply hne
    have hmul : w e * n e = w e * nS := by linarith
    exact mul_left_cancel₀ (hw e).ne' hmul
  have hr_pos : 0 < x / xS := div_pos hx hxS
  have hr_ne : x / xS ≠ 1 := by
    intro h1
    exact hxne ((div_eq_one_iff_eq hxS.ne').mp h1)
  have hlog_ne : Real.log (x / xS) ≠ 0 := by
    intro h0
    apply hr_ne
    have := congrArg Real.exp h0
    rwa [Real.exp_log hr_pos, Real.exp_zero] at this
  have hlog_lt : Real.log x - Real.log xS < x / xS - 1 := by
    rw [← Real.log_div hx.ne' hxS.ne']
    have h := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hr_pos] at h
    linarith
  have hdiff : x / xS - 1 = w e * (n e - nS) / xS := by
    have : x - xS = w e * (n e - nS) := by ring
    rw [div_sub_one hxS.ne', this]
  have hlin : w e * (n e - nS) / xS ≤ (n e - nS) / u := by
    by_cases hle : u ≤ I0 e / w e
    · have hnS0 : nS = 0 := max_eq_left (sub_nonpos.mpr hle)
      have hxS_eq : xS = I0 e := by simp [xS, hnS0]
      have hwu_le : w e * u ≤ xS := by
        rw [hxS_eq]
        exact (le_div_iff₀ (hw e)).mp hle |> fun h => by linarith
      have hinv : w e / xS ≤ 1 / u := by
        rw [div_le_div_iff₀ hxS hu]
        linarith
      have h1 : w e * (n e - nS) / xS = (w e / xS) * (n e - nS) := by ring
      have h2 : (n e - nS) / u = (1 / u) * (n e - nS) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right hinv ?_
      rw [hnS0, sub_zero]
      exact hn e
    · have hlt : I0 e / w e < u := not_le.mp hle
      have hnS_eq : nS = u - I0 e / w e := max_eq_right (sub_nonneg.mpr hlt.le)
      have hxS_eq : xS = w e * u := by
        simp only [xS, hnS_eq]
        field_simp [(hw e).ne']
        ring
      rw [hxS_eq]
      have : w e * (n e - nS) / (w e * u) = (n e - nS) / u := by
        field_simp [(hw e).ne', hu.ne']
      rw [this]
  linarith

theorem dOptimal_adna_allocation_maximizes_logdet {K : ℕ} (I0 w : Fin K → ℝ)
    (hI0 : ∀ e, 0 < I0 e) (hw : ∀ e, 0 < w e) {B u : ℝ} (hu : 0 < u)
    (hbudget : waterFillingBudget I0 w u = B) (n : Fin K → ℝ) (hn : ∀ e, 0 ≤ n e)
    (hnB : ∑ e : Fin K, n e ≤ B) :
    dOptLogDet I0 w n ≤ dOptLogDet I0 w (waterFillingAlloc I0 w u) ∧
    (dOptLogDet I0 w n = dOptLogDet I0 w (waterFillingAlloc I0 w u) ↔
      n = waterFillingAlloc I0 w u) := by
  have hsum_nonpos : ∑ e : Fin K, (n e - waterFillingAlloc I0 w u e) / u ≤ 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    change ((∑ e : Fin K, n e) - waterFillingBudget I0 w u) / u ≤ 0
    rw [hbudget]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnB) hu.le
  have hdiff_eq :
      dOptLogDet I0 w n - dOptLogDet I0 w (waterFillingAlloc I0 w u) =
        ∑ e : Fin K, (Real.log (I0 e + w e * n e) -
          Real.log (I0 e + w e * waterFillingAlloc I0 w u e)) := by
    unfold dOptLogDet
    rw [Finset.sum_sub_distrib]
  have hle : dOptLogDet I0 w n ≤ dOptLogDet I0 w (waterFillingAlloc I0 w u) := by
    have h1 : dOptLogDet I0 w n - dOptLogDet I0 w (waterFillingAlloc I0 w u) ≤
        ∑ e : Fin K, (n e - waterFillingAlloc I0 w u e) / u := by
      rw [hdiff_eq]
      exact Finset.sum_le_sum fun e _ => waterFilling_term_le I0 w hI0 hw hu n hn e
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hex : ∃ e : Fin K, n e ≠ waterFillingAlloc I0 w u e := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨e0, he0⟩
    have hlt : dOptLogDet I0 w n - dOptLogDet I0 w (waterFillingAlloc I0 w u) <
        ∑ e : Fin K, (n e - waterFillingAlloc I0 w u e) / u := by
      rw [hdiff_eq]
      exact Finset.sum_lt_sum
        (fun e _ => waterFilling_term_le I0 w hI0 hw hu n hn e)
        ⟨e0, Finset.mem_univ e0, waterFilling_term_lt I0 w hI0 hw hu n hn e0 he0⟩
    linarith
  · intro h
    rw [h]

theorem dOptimal_strictly_dominates_present_day_only {K : ℕ} (I0 w : Fin K → ℝ)
    (hI0 : ∀ e, 0 < I0 e) (hw : ∀ e, 0 < w e) {B u : ℝ} (hu : 0 < u)
    (hbudget : waterFillingBudget I0 w u = B) (nPres : Fin K → ℝ)
    (hn : ∀ e, 0 ≤ nPres e) (hnB : ∑ e : Fin K, nPres e ≤ B) (eDeep : Fin K)
    (hdeep_zero : nPres eDeep = 0) (hdeep_below : I0 eDeep / w eDeep < u) :
    dOptLogDet I0 w nPres < dOptLogDet I0 w (waterFillingAlloc I0 w u) := by
  have hopt := dOptimal_adna_allocation_maximizes_logdet I0 w hI0 hw hu hbudget nPres hn hnB
  refine lt_of_le_of_ne hopt.1 ?_
  intro heq
  have hfun := hopt.2.mp heq
  have hval : nPres eDeep = waterFillingAlloc I0 w u eDeep := congrFun hfun eDeep
  unfold waterFillingAlloc at hval
  have hpos : 0 < u - I0 eDeep / w eDeep := sub_pos.mpr hdeep_below
  rw [hdeep_zero, max_eq_right hpos.le] at hval
  linarith

theorem dOptimal_interior_closed_form {K : ℕ} (hK : 0 < K) (I0 w : Fin K → ℝ)
    (hw : ∀ e, 0 < w e) {B : ℝ}
    (h_int : ∀ e, I0 e / w e ≤ (B + ∑ e' : Fin K, I0 e' / w e') / (K : ℝ)) :
    let u := (B + ∑ e' : Fin K, I0 e' / w e') / (K : ℝ)
    waterFillingBudget I0 w u = B ∧
    ∀ e, (I0 e + w e * waterFillingAlloc I0 w u e) / w e = u := by
  intro u
  have halloc : ∀ e : Fin K, waterFillingAlloc I0 w u e = u - I0 e / w e := fun e =>
    max_eq_right (sub_nonneg.mpr (h_int e))
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  constructor
  · unfold waterFillingBudget
    simp_rw [halloc]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (K : ℝ) * u = B + ∑ e' : Fin K, I0 e' / w e' := by
      dsimp only [u]
      field_simp [hKpos.ne']
    linarith
  · intro e
    rw [halloc e]
    field_simp [(hw e).ne']
    ring

end DOptimalAdnaDesign

section JointDemogSelectionIdentifiability

def jointMeanMap (E0 a b : ℝ) (η s : ℝ) : ℝ × ℝ :=
  (E0 * η, a * η + b * s)

noncomputable def jointMleInvert (E0 a b : ℝ) (c dx : ℝ) : ℝ × ℝ :=
  (c / E0, (dx - a * (c / E0)) / b)

noncomputable def jointLogLik (E0 a b σsq c dx η s : ℝ) : ℝ :=
  (c * Real.log η - η * E0) - (dx - (a * η + b * s)) ^ 2 / (2 * σsq)

noncomputable def jointFisher11 (E0 a σsq η : ℝ) : ℝ :=
  E0 / η + a ^ 2 / σsq

noncomputable def jointFisher12 (a b σsq : ℝ) : ℝ :=
  a * b / σsq

noncomputable def jointFisher22 (b σsq : ℝ) : ℝ :=
  b ^ 2 / σsq

noncomputable def jointFisherDet (E0 a b σsq η : ℝ) : ℝ :=
  jointFisher11 E0 a σsq η * jointFisher22 b σsq - (jointFisher12 a b σsq) ^ 2

noncomputable def jointCrVarEta (E0 a b σsq η : ℝ) : ℝ :=
  jointFisher22 b σsq / jointFisherDet E0 a b σsq η

noncomputable def jointCrVarS (E0 a b σsq η : ℝ) : ℝ :=
  jointFisher11 E0 a σsq η / jointFisherDet E0 a b σsq η

theorem selected_channel_alone_nonidentifiable {a b η1 η2 s1 : ℝ}
    (hb : b ≠ 0) (hne : η1 ≠ η2) :
    ∃ s2 : ℝ, (η1, s1) ≠ (η2, s2) ∧ a * η1 + b * s1 = a * η2 + b * s2 := by
  refine ⟨s1 + a * (η1 - η2) / b, ?_, ?_⟩
  · intro h
    exact hne (congrArg Prod.fst h)
  · field_simp [hb]
    ring

theorem twostep_demography_misspecification_bias {a b ηTrue ηHat sTrue sHat : ℝ}
    (hb : b ≠ 0) (hmatch : a * ηHat + b * sHat = a * ηTrue + b * sTrue) :
    sHat - sTrue = -(a / b) * (ηHat - ηTrue) := by
  apply mul_left_cancel₀ hb
  have h1 : b * (sHat - sTrue) = -a * (ηHat - ηTrue) := by linarith
  have h2 : b * (-(a / b) * (ηHat - ηTrue)) = -a * (ηHat - ηTrue) := by
    field_simp [hb]
  linarith

theorem joint_demography_selection_identifiable {E0 a b : ℝ} (hE0 : 0 < E0) (hb : 0 < b) :
    (∀ η s, jointMleInvert E0 a b (jointMeanMap E0 a b η s).1
      (jointMeanMap E0 a b η s).2 = (η, s)) ∧
    (∀ c dx, jointMeanMap E0 a b (jointMleInvert E0 a b c dx).1
      (jointMleInvert E0 a b c dx).2 = (c, dx)) ∧
    (∀ η1 s1 η2 s2, 0 < η1 → 0 < η2 →
      jointMeanMap E0 a b η1 s1 = jointMeanMap E0 a b η2 s2 → η1 = η2 ∧ s1 = s2) := by
  have hleft : ∀ η s, jointMleInvert E0 a b (jointMeanMap E0 a b η s).1
      (jointMeanMap E0 a b η s).2 = (η, s) := by
    intro η s
    unfold jointMleInvert jointMeanMap
    ext <;> dsimp only
    · field_simp [hE0.ne']
    · field_simp [hE0.ne', hb.ne']
      ring
  refine ⟨hleft, ?_, ?_⟩
  · intro c dx
    unfold jointMleInvert jointMeanMap
    ext <;> dsimp only
    · field_simp [hE0.ne']
    · field_simp [hE0.ne', hb.ne']
      ring
  · intro η1 s1 η2 s2 _ _ h
    have hinv := congrArg (fun p : ℝ × ℝ => jointMleInvert E0 a b p.1 p.2) h
    rw [hleft η1 s1, hleft η2 s2] at hinv
    exact Prod.mk.inj hinv

theorem hasDerivAt_jointLogLik_eta {E0 a b σsq c dx η s : ℝ} (hη : 0 < η) (hσ : 0 < σsq) :
    HasDerivAt (fun u => jointLogLik E0 a b σsq c dx u s)
      (c / η - E0 + a * (dx - (a * η + b * s)) / σsq) η := by
  have h1 : HasDerivAt (fun u => c * Real.log u - u * E0) (c / η - E0) η :=
    Rhone.Statistics.ARG.DemographicInversion.hasDerivAt_treeEpochLogLik c E0 hη
  have hg : HasDerivAt (fun u => dx - (a * u + b * s)) (0 - (a * 1 + 0)) η :=
    (hasDerivAt_const η dx).sub (((hasDerivAt_id η).const_mul a).add (hasDerivAt_const η (b * s)))
  have hsq : HasDerivAt (fun u => (dx - (a * u + b * s)) ^ 2)
      ((2 : ℕ) * (dx - (a * η + b * s)) ^ (2 - 1) * (0 - (a * 1 + 0))) η :=
    hg.pow 2
  have h2 : HasDerivAt (fun u => (dx - (a * u + b * s)) ^ 2 / (2 * σsq))
      ((2 : ℕ) * (dx - (a * η + b * s)) ^ (2 - 1) * (0 - (a * 1 + 0)) / (2 * σsq)) η :=
    hsq.div_const (2 * σsq)
  have h := h1.sub h2
  unfold jointLogLik
  convert h using 1
  field_simp [hσ.ne']
  ring

theorem hasDerivAt_jointLogLik_s {E0 a b σsq c dx η s : ℝ} (hσ : 0 < σsq) :
    HasDerivAt (fun u => jointLogLik E0 a b σsq c dx η u)
      (b * (dx - (a * η + b * s)) / σsq) s := by
  have h1 : HasDerivAt (fun _ : ℝ => c * Real.log η - η * E0) 0 s :=
    hasDerivAt_const s _
  have hg : HasDerivAt (fun u => dx - (a * η + b * u)) (0 - (0 + b * 1)) s :=
    (hasDerivAt_const s dx).sub ((hasDerivAt_const s (a * η)).add ((hasDerivAt_id s).const_mul b))
  have hsq : HasDerivAt (fun u => (dx - (a * η + b * u)) ^ 2)
      ((2 : ℕ) * (dx - (a * η + b * s)) ^ (2 - 1) * (0 - (0 + b * 1))) s :=
    hg.pow 2
  have h2 : HasDerivAt (fun u => (dx - (a * η + b * u)) ^ 2 / (2 * σsq))
      ((2 : ℕ) * (dx - (a * η + b * s)) ^ (2 - 1) * (0 - (0 + b * 1)) / (2 * σsq)) s :=
    hsq.div_const (2 * σsq)
  have h := h1.sub h2
  unfold jointLogLik
  convert h using 1
  field_simp [hσ.ne']
  ring

theorem jointLogLik_le_at_mle {E0 a b σsq c dx η s : ℝ} (hE0 : 0 < E0) (hb : 0 < b)
    (hσ : 0 < σsq) (hc : 0 < c) (hη : 0 < η) :
    let mle := jointMleInvert E0 a b c dx
    0 < mle.1 ∧
    jointLogLik E0 a b σsq c dx η s ≤ jointLogLik E0 a b σsq c dx mle.1 mle.2 ∧
    (jointLogLik E0 a b σsq c dx η s = jointLogLik E0 a b σsq c dx mle.1 mle.2 ↔
      η = mle.1 ∧ s = mle.2) := by
  intro mle
  have hmle1 : mle.1 = c / E0 := rfl
  have hmle2 : mle.2 = (dx - a * (c / E0)) / b := rfl
  have hmle1_pos : 0 < mle.1 := div_pos hc hE0
  have hmatch_mle : dx - (a * mle.1 + b * mle.2) = 0 := by
    rw [hmle1, hmle2]
    field_simp [hE0.ne', hb.ne']
    ring
  have hpois_diff :
      (c * Real.log η - η * E0) - (c * Real.log mle.1 - mle.1 * E0) =
        c * (Real.log (η / mle.1) - (η / mle.1 - 1)) := by
    rw [Real.log_div hη.ne' hmle1_pos.ne']
    have h1 : E0 * mle.1 = c := by
      rw [hmle1]
      field_simp [hE0.ne']
    have h2 : c / mle.1 = E0 := by
      rw [hmle1]
      field_simp [hc.ne', hE0.ne']
    have h3 : c * (η / mle.1 - 1) = η * E0 - mle.1 * E0 := by
      calc c * (η / mle.1 - 1) = η * (c / mle.1) - c := by ring
        _ = η * E0 - mle.1 * E0 := by rw [h2, ← h1]; ring
    linarith
  have hratio_pos : 0 < η / mle.1 := div_pos hη hmle1_pos
  have hpois_nonpos : (c * Real.log η - η * E0) - (c * Real.log mle.1 - mle.1 * E0) ≤ 0 := by
    rw [hpois_diff]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hratio_pos))
  have hquad_nonneg : 0 ≤ (dx - (a * η + b * s)) ^ 2 / (2 * σsq) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have htot :
      jointLogLik E0 a b σsq c dx η s - jointLogLik E0 a b σsq c dx mle.1 mle.2 =
        ((c * Real.log η - η * E0) - (c * Real.log mle.1 - mle.1 * E0)) -
          (dx - (a * η + b * s)) ^ 2 / (2 * σsq) := by
    unfold jointLogLik
    rw [hmatch_mle]
    ring
  refine ⟨hmle1_pos, by linarith, ?_⟩
  constructor
  · intro heq
    have hpois_zero : (c * Real.log η - η * E0) - (c * Real.log mle.1 - mle.1 * E0) = 0 := by
      linarith
    have hquad_zero : (dx - (a * η + b * s)) ^ 2 / (2 * σsq) = 0 := by
      linarith
    have hη_eq : η = mle.1 := by
      by_contra hne
      have hr_ne : η / mle.1 ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hmle1_pos.ne').mp h1)
      have hlog_ne : Real.log (η / mle.1) ≠ 0 := by
        intro h0
        apply hr_ne
        have := congrArg Real.exp h0
        rwa [Real.exp_log hratio_pos, Real.exp_zero] at this
      have hlt : Real.log (η / mle.1) + 1 < η / mle.1 := by
        have h := Real.add_one_lt_exp hlog_ne
        rwa [Real.exp_log hratio_pos] at h
      have hneg : c * (Real.log (η / mle.1) - (η / mle.1 - 1)) < 0 :=
        mul_neg_of_pos_of_neg hc (by linarith)
      linarith
    have hs_eq : s = mle.2 := by
      have h2σ : (2 * σsq) ≠ 0 := by linarith
      have hsq0 : (dx - (a * η + b * s)) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hquad_zero).resolve_right h2σ
      have hres0 : dx - (a * η + b * s) = 0 := sq_eq_zero_iff.mp hsq0
      rw [hη_eq, hmle1] at hres0
      rw [hmle2, eq_div_iff hb.ne']
      linarith
    exact ⟨hη_eq, hs_eq⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem joint_fisher_det_eq {E0 a b σsq η : ℝ} (hσ : σsq ≠ 0) (hη : η ≠ 0) :
    jointFisherDet E0 a b σsq η = E0 * b ^ 2 / (η * σsq) := by
  unfold jointFisherDet jointFisher11 jointFisher12 jointFisher22
  field_simp [hσ, hη]
  ring

theorem joint_fisher_det_pos {E0 a b σsq η : ℝ} (hE0 : 0 < E0) (hb : b ≠ 0)
    (hσ : 0 < σsq) (hη : 0 < η) :
    0 < jointFisherDet E0 a b σsq η := by
  rw [joint_fisher_det_eq hσ.ne' hη.ne']
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  positivity

theorem joint_fisher_pos_def {E0 a b σsq η u v : ℝ} (hE0 : 0 < E0) (hb : b ≠ 0)
    (hσ : 0 < σsq) (hη : 0 < η) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < u ^ 2 * jointFisher11 E0 a σsq η + 2 * u * v * jointFisher12 a b σsq +
      v ^ 2 * jointFisher22 b σsq := by
  have hform :
      u ^ 2 * jointFisher11 E0 a σsq η + 2 * u * v * jointFisher12 a b σsq +
        v ^ 2 * jointFisher22 b σsq =
      u ^ 2 * (E0 / η) + (a * u + b * v) ^ 2 / σsq := by
    unfold jointFisher11 jointFisher12 jointFisher22
    field_simp [hσ.ne', hη.ne']
    ring
  rw [hform]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
    have hbv : b * v ≠ 0 := mul_ne_zero hb hv
    have hpos : 0 < (a * u + b * v) ^ 2 / σsq := by
      rw [hu, mul_zero, zero_add]
      exact div_pos (sq_pos_of_ne_zero hbv) hσ
    have h0 : 0 ≤ u ^ 2 * (E0 / η) := mul_nonneg (sq_nonneg u) (div_pos hE0 hη).le
    linarith
  · have hpos : 0 < u ^ 2 * (E0 / η) := mul_pos (sq_pos_of_ne_zero hu) (div_pos hE0 hη)
    have h0 : 0 ≤ (a * u + b * v) ^ 2 / σsq := div_nonneg (sq_nonneg _) hσ.le
    linarith

theorem joint_cramer_rao_variance_decomposition {E0 a b σsq η : ℝ} (hE0 : 0 < E0)
    (hb : b ≠ 0) (hσ : 0 < σsq) (hη : 0 < η) :
    jointCrVarEta E0 a b σsq η = η / E0 ∧
    jointCrVarS E0 a b σsq η = σsq / b ^ 2 + (a ^ 2 / b ^ 2) * (η / E0) := by
  unfold jointCrVarEta jointCrVarS
  rw [joint_fisher_det_eq hσ.ne' hη.ne']
  unfold jointFisher11 jointFisher22
  constructor
  · field_simp [hE0.ne', hb, hσ.ne', hη.ne']
  · field_simp [hE0.ne', hb, hσ.ne', hη.ne']

theorem witness_identifiability_breaking_rat :
    (((1 : ℚ) * (2 / 3) = 2 * (1 / 3)) ∧
      ((1 / 2 : ℚ) * (1 / 3) < (1 / 2) * (2 / 3)) ∧
      ((1 / 2 : ℚ) * (2 / 3) / ((1 / 2) * (2 / 3)) = 1) ∧
      ((1 / 2 : ℚ) * (2 / 3) / ((1 / 2) * (1 / 3)) = 2)) ∧
    ((1 : ℚ) / ((1 / 100) + (1 / 2)) = 100 / 51 ∧
      (100 / 51 : ℚ) < 1 / (1 / 100)) ∧
    ((4 + 1 : ℚ) * (1 + 4) = 25 ∧
      (4 + 5 : ℚ) * (1 + 0) = 9 ∧
      (9 : ℚ) < 25) ∧
    ((5 : ℚ) / 10 = 1 / 2 ∧
      (4 - 2 * (5 / 10)) / 3 = 1 ∧
      (10 * (3 : ℚ) ^ 2 / ((1 / 2) * (1 / 2)) = 360) ∧
      (1 / 2 : ℚ) / 3 ^ 2 + (2 ^ 2 / 3 ^ 2) * ((1 / 2) / 10) = 7 / 90 ∧
      (1 / 18 : ℚ) < 7 / 90) := by
  decide +kernel

end JointDemogSelectionIdentifiability

end Rhone.Statistics.Identifiability.SamplingDesign
