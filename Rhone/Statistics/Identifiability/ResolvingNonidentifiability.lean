/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Rhone.Coalescent.IslandPairTimes

/-! # Breaking the five breakable non-identifiability walls in population genetics -/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Rhone.Statistics.Identifiability.Resolution

section Wall1_IICR_SpatialBreaking

noncomputable def islandWithinMean (c : ℝ) : ℝ :=
  Rhone.Coalescent.IslandPair.sameTime 2 c

noncomputable def islandBetweenMean (m c : ℝ) : ℝ :=
  Rhone.Coalescent.IslandPair.differentTime 2 m c

noncomputable def islandSpatialChannel (m c : ℝ) : ℝ × ℝ :=
  (islandWithinMean c, islandBetweenMean m c)

def panmicticSpatialChannel (ne : ℝ) : ℝ × ℝ :=
  (ne, ne)

noncomputable def islandFst (m c : ℝ) : ℝ :=
  (islandBetweenMean m c - islandWithinMean c) / islandBetweenMean m c

noncomputable def recoverMigrationRate (tW tB : ℝ) : ℝ :=
  1 / (2 * (tB - tW))

noncomputable def twoExpSurvival (w r₁ r₂ t : ℝ) : ℝ :=
  w * Real.exp (-r₁ * t) + (1 - w) * Real.exp (-r₂ * t)

noncomputable def twoExpDensity (w r₁ r₂ t : ℝ) : ℝ :=
  w * r₁ * Real.exp (-r₁ * t) + (1 - w) * r₂ * Real.exp (-r₂ * t)

noncomputable def iicrHazard (w r₁ r₂ t : ℝ) : ℝ :=
  twoExpDensity w r₁ r₂ t / twoExpSurvival w r₁ r₂ t

noncomputable def iicrCurve (w r₁ r₂ t : ℝ) : ℝ :=
  twoExpSurvival w r₁ r₂ t / twoExpDensity w r₁ r₂ t

noncomputable def panmicticCumHazard (w r₁ r₂ t : ℝ) : ℝ :=
  -Real.log (twoExpSurvival w r₁ r₂ t)

noncomputable def panmicticSurvivalFromIICR (w r₁ r₂ t : ℝ) : ℝ :=
  Real.exp (-panmicticCumHazard w r₁ r₂ t)

theorem twoExpSurvival_pos {w r₁ r₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (t : ℝ) :
    0 < twoExpSurvival w r₁ r₂ t := by
  unfold twoExpSurvival
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  positivity

theorem twoExpDensity_pos {w r₁ r₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (h1 : 0 < r₁) (h2 : 0 < r₂) (t : ℝ) :
    0 < twoExpDensity w r₁ r₂ t := by
  unfold twoExpDensity
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  positivity

theorem hasDerivAt_twoExpSurvival (w r₁ r₂ t : ℝ) :
    HasDerivAt (twoExpSurvival w r₁ r₂) (-twoExpDensity w r₁ r₂ t) t := by
  have hlin1 : HasDerivAt (fun x : ℝ => -r₁ * x) (-r₁) t := by
    simpa using (hasDerivAt_id t).const_mul (-r₁)
  have hlin2 : HasDerivAt (fun x : ℝ => -r₂ * x) (-r₂) t := by
    simpa using (hasDerivAt_id t).const_mul (-r₂)
  have h1 : HasDerivAt (fun x : ℝ => w * Real.exp (-r₁ * x))
      (w * (Real.exp (-r₁ * t) * (-r₁))) t :=
    hlin1.exp.const_mul w
  have h2 : HasDerivAt (fun x : ℝ => (1 - w) * Real.exp (-r₂ * x))
      ((1 - w) * (Real.exp (-r₂ * t) * (-r₂))) t :=
    hlin2.exp.const_mul (1 - w)
  convert h1.add h2 using 1
  · ext x
    rfl
  · unfold twoExpDensity
    ring

theorem hasDerivAt_panmicticCumHazard {w r₁ r₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (t : ℝ) :
    HasDerivAt (panmicticCumHazard w r₁ r₂) (iicrHazard w r₁ r₂ t) t := by
  have hS := hasDerivAt_twoExpSurvival w r₁ r₂ t
  have hne : twoExpSurvival w r₁ r₂ t ≠ 0 := ne_of_gt (twoExpSurvival_pos hw0 hw1 t)
  have hlog := hS.log hne
  convert hlog.neg using 1
  · ext x
    rfl
  · unfold iicrHazard
    ring

theorem iicr_nonconstant_of_distinct_rates {w r₁ r₂ t : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h1 : 0 < r₁) (h12 : r₁ < r₂) (ht : 0 < t) :
    iicrCurve w r₁ r₂ 0 < iicrCurve w r₁ r₂ t := by
  have h2 : 0 < r₂ := lt_trans h1 h12
  have hf0 : 0 < twoExpDensity w r₁ r₂ 0 := twoExpDensity_pos hw0 hw1 h1 h2 0
  have hft : 0 < twoExpDensity w r₁ r₂ t := twoExpDensity_pos hw0 hw1 h1 h2 t
  have hS0 : twoExpSurvival w r₁ r₂ 0 = 1 := by
    simp [twoExpSurvival]
  unfold iicrCurve
  rw [hS0, div_lt_div_iff₀ hf0 hft, one_mul]
  have hdiff :
      twoExpSurvival w r₁ r₂ t * twoExpDensity w r₁ r₂ 0 - twoExpDensity w r₁ r₂ t =
      w * (1 - w) * (r₂ - r₁) * (Real.exp (-r₁ * t) - Real.exp (-r₂ * t)) := by
    simp [twoExpSurvival, twoExpDensity]
    ring
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hlam : 0 < r₂ - r₁ := sub_pos.mpr h12
  have hexp : Real.exp (-r₂ * t) < Real.exp (-r₁ * t) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hpos : 0 < twoExpSurvival w r₁ r₂ t * twoExpDensity w r₁ r₂ 0 - twoExpDensity w r₁ r₂ t := by
    rw [hdiff]
    have hed : 0 < Real.exp (-r₁ * t) - Real.exp (-r₂ * t) := sub_pos.mpr hexp
    positivity
  linarith

noncomputable def islandDisc (m c : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + 16 * m ^ 2)

noncomputable def islandRate1 (m c : ℝ) : ℝ :=
  ((c + 4 * m) - islandDisc m c) / 2

noncomputable def islandRate2 (m c : ℝ) : ℝ :=
  ((c + 4 * m) + islandDisc m c) / 2

noncomputable def islandWeight (m c : ℝ) : ℝ :=
  (islandRate2 m c - c) / (islandRate2 m c - islandRate1 m c)

noncomputable def islandWithinSurvival (m c t : ℝ) : ℝ :=
  twoExpSurvival (islandWeight m c) (islandRate1 m c) (islandRate2 m c) t

noncomputable def islandSameProb (m c t : ℝ) : ℝ :=
  twoExpDensity (islandWeight m c) (islandRate1 m c) (islandRate2 m c) t / c

noncomputable def islandDiffProb (m c t : ℝ) : ℝ :=
  islandWithinSurvival m c t - islandSameProb m c t

theorem island_two_deme_spectral_properties {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    islandRate1 m c + islandRate2 m c = c + 4 * m ∧
    islandRate1 m c * islandRate2 m c = 2 * m * c ∧
    (0 < islandRate1 m c ∧ islandRate1 m c < c ∧ c < islandRate2 m c) ∧
    (0 < islandWeight m c ∧ islandWeight m c < 1) ∧
    islandWeight m c / islandRate1 m c + (1 - islandWeight m c) / islandRate2 m c =
      islandWithinMean c := by
  have hdisc_pos : 0 < islandDisc m c := by
    unfold islandDisc
    exact Real.sqrt_pos.mpr (by positivity)
  have hdisc_sq : islandDisc m c ^ 2 = c ^ 2 + 16 * m ^ 2 := by
    unfold islandDisc
    exact Real.sq_sqrt (by positivity)
  have hsum : islandRate1 m c + islandRate2 m c = c + 4 * m := by
    unfold islandRate1 islandRate2
    ring
  have hprod : islandRate1 m c * islandRate2 m c = 2 * m * c := by
    unfold islandRate1 islandRate2
    nlinarith [hdisc_sq]
  have hdiff : islandRate2 m c - islandRate1 m c = islandDisc m c := by
    unfold islandRate1 islandRate2
    ring
  have hlt12 : islandRate1 m c < islandRate2 m c := by linarith
  have hdisc_lt_sum : islandDisc m c < c + 4 * m := by
    have hsq : islandDisc m c ^ 2 < (c + 4 * m) ^ 2 := by nlinarith [hdisc_sq]
    nlinarith
  have hr1_pos : 0 < islandRate1 m c := by
    unfold islandRate1
    linarith
  have hprod_c : (islandRate2 m c - c) * (c - islandRate1 m c) = 2 * m * c := by
    nlinarith [hsum, hprod]
  have hr1_lt_c : islandRate1 m c < c := by
    by_contra h
    push Not at h
    have h2 : c < islandRate2 m c := by linarith
    nlinarith
  have hc_lt_r2 : c < islandRate2 m c := by
    have h1 : 0 < c - islandRate1 m c := sub_pos.mpr hr1_lt_c
    nlinarith
  have hw0 : 0 < islandWeight m c := by
    unfold islandWeight
    exact div_pos (sub_pos.mpr hc_lt_r2) (sub_pos.mpr hlt12)
  have hw1 : islandWeight m c < 1 := by
    unfold islandWeight
    rw [div_lt_one (sub_pos.mpr hlt12)]
    linarith
  have hmean :
      islandWeight m c / islandRate1 m c + (1 - islandWeight m c) / islandRate2 m c =
        islandWithinMean c := by
    have hr1_ne : islandRate1 m c ≠ 0 := hr1_pos.ne'
    have hr2_ne : islandRate2 m c ≠ 0 := (lt_trans hr1_pos hlt12).ne'
    have hdiff_ne : islandRate2 m c - islandRate1 m c ≠ 0 := (sub_pos.mpr hlt12).ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hnum :
        islandWeight m c * islandRate1 m c + (1 - islandWeight m c) * islandRate2 m c = c := by
      unfold islandWeight
      field_simp [hdiff_ne]
      ring
    unfold islandWithinMean Rhone.Coalescent.IslandPair.sameTime
    norm_num
    field_simp [hr1_ne, hr2_ne, hc_ne]
    nlinarith [hsum, hprod, hnum]
  exact ⟨hsum, hprod, ⟨hr1_pos, hr1_lt_c, hc_lt_r2⟩, ⟨hw0, hw1⟩, hmean⟩

theorem island_two_deme_kolmogorov_forward {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (t : ℝ) :
    (islandSameProb m c 0 = 1 ∧ islandDiffProb m c 0 = 0) ∧
    HasDerivAt (islandSameProb m c)
      (-(c + 2 * m) * islandSameProb m c t + 2 * m * islandDiffProb m c t) t ∧
    HasDerivAt (islandDiffProb m c)
      (2 * m * islandSameProb m c t - 2 * m * islandDiffProb m c t) t := by
  obtain ⟨hsum, hprod, ⟨hr1_pos, hr1_lt_c, hc_lt_r2⟩, _, _⟩ :=
    island_two_deme_spectral_properties hm hc
  set w := islandWeight m c
  set r₁ := islandRate1 m c
  set r₂ := islandRate2 m c
  have hdiff_ne : r₂ - r₁ ≠ 0 := (sub_pos.mpr (lt_trans hr1_lt_c hc_lt_r2)).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hchar1 : r₁ ^ 2 = (c + 4 * m) * r₁ - 2 * m * c := by nlinarith [hsum, hprod]
  have hchar2 : r₂ ^ 2 = (c + 4 * m) * r₂ - 2 * m * c := by nlinarith [hsum, hprod]
  have hinit_dens : w * r₁ + (1 - w) * r₂ = c := by
    have hdiff_ne' : islandRate2 m c - islandRate1 m c ≠ 0 := hdiff_ne
    dsimp only [w, r₁, r₂]
    unfold islandWeight
    field_simp [hdiff_ne']
    ring
  have hp1_0 : islandSameProb m c 0 = 1 := by
    unfold islandSameProb twoExpDensity
    simp only [mul_zero, Real.exp_zero, mul_one]
    change (w * r₁ + (1 - w) * r₂) / c = 1
    rw [hinit_dens, div_self hc_ne]
  have hp2_0 : islandDiffProb m c 0 = 0 := by
    unfold islandDiffProb islandWithinSurvival twoExpSurvival
    rw [hp1_0]
    simp
  have hd_dens : HasDerivAt (twoExpDensity w r₁ r₂)
      (-(w * r₁ ^ 2 * Real.exp (-r₁ * t) + (1 - w) * r₂ ^ 2 * Real.exp (-r₂ * t))) t := by
    have hlin1 : HasDerivAt (fun x : ℝ => -r₁ * x) (-r₁) t := by
      simpa using (hasDerivAt_id t).const_mul (-r₁)
    have hlin2 : HasDerivAt (fun x : ℝ => -r₂ * x) (-r₂) t := by
      simpa using (hasDerivAt_id t).const_mul (-r₂)
    have h1 := hlin1.exp.const_mul (w * r₁)
    have h2 := hlin2.exp.const_mul ((1 - w) * r₂)
    convert h1.add h2 using 1
    · ext x
      rfl
    · ring
  have hd_p1 : HasDerivAt (islandSameProb m c)
      (-(c + 2 * m) * islandSameProb m c t + 2 * m * islandDiffProb m c t) t := by
    have hdiv : HasDerivAt (islandSameProb m c)
        (-(w * r₁ ^ 2 * Real.exp (-r₁ * t) + (1 - w) * r₂ ^ 2 * Real.exp (-r₂ * t)) / c) t :=
      hd_dens.div_const c
    refine hdiv.congr_deriv ?_
    unfold islandDiffProb islandWithinSurvival islandSameProb twoExpSurvival twoExpDensity
    change -(w * r₁ ^ 2 * Real.exp (-r₁ * t) + (1 - w) * r₂ ^ 2 * Real.exp (-r₂ * t)) / c =
      -(c + 2 * m) * ((w * r₁ * Real.exp (-r₁ * t) + (1 - w) * r₂ * Real.exp (-r₂ * t)) / c) +
        2 * m * ((w * Real.exp (-r₁ * t) + (1 - w) * Real.exp (-r₂ * t)) -
          (w * r₁ * Real.exp (-r₁ * t) + (1 - w) * r₂ * Real.exp (-r₂ * t)) / c)
    field_simp [hc_ne]
    rw [hchar1, hchar2]
    ring
  have hd_S : HasDerivAt (islandWithinSurvival m c) (-twoExpDensity w r₁ r₂ t) t :=
    hasDerivAt_twoExpSurvival w r₁ r₂ t
  have hd_p2 : HasDerivAt (islandDiffProb m c)
      (2 * m * islandSameProb m c t - 2 * m * islandDiffProb m c t) t := by
    have hsub := hd_S.sub hd_p1
    refine hsub.congr_deriv ?_
    unfold islandDiffProb islandSameProb
    field_simp [hc_ne]
    ring
  exact ⟨⟨hp1_0, hp2_0⟩, hd_p1, hd_p2⟩

theorem iicr_panmictic_vs_island_collision
    {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    let w := islandWeight m c
    let r₁ := islandRate1 m c
    let r₂ := islandRate2 m c
    ((0 < w ∧ w < 1) ∧ (0 < r₁ ∧ r₁ < r₂) ∧
      w / r₁ + (1 - w) / r₂ = islandWithinMean c) ∧
    (∀ t : ℝ, panmicticSurvivalFromIICR w r₁ r₂ t = islandWithinSurvival m c t) ∧
    (∀ t : ℝ, iicrHazard w r₁ r₂ t = 1 / iicrCurve w r₁ r₂ t) ∧
    (iicrCurve w r₁ r₂ 0 = 1 / c ∧ ∀ t : ℝ, 0 < t → iicrCurve w r₁ r₂ 0 < iicrCurve w r₁ r₂ t) := by
  intro w r₁ r₂
  obtain ⟨_, _, ⟨hr1_pos, hr1_lt_c, hc_lt_r2⟩, ⟨hw0, hw1⟩, hmean⟩ :=
    island_two_deme_spectral_properties hm hc
  have h12 : r₁ < r₂ := lt_trans hr1_lt_c hc_lt_r2
  have hr2_pos : 0 < r₂ := lt_trans hr1_pos h12
  have hinit_dens : twoExpDensity w r₁ r₂ 0 = c := by
    have hp1 := (island_two_deme_kolmogorov_forward hm hc 0).1.1
    unfold islandSameProb at hp1
    exact (div_eq_one_iff_eq hc.ne').mp hp1
  have hiicr0 : iicrCurve w r₁ r₂ 0 = 1 / c := by
    unfold iicrCurve
    have hS0 : twoExpSurvival w r₁ r₂ 0 = 1 := by simp [twoExpSurvival]
    rw [hS0, hinit_dens]
  refine ⟨⟨⟨hw0, hw1⟩, ⟨hr1_pos, h12⟩, hmean⟩, ?_, ?_, ⟨hiicr0, ?_⟩⟩
  · intro t
    unfold panmicticSurvivalFromIICR panmicticCumHazard islandWithinSurvival
    rw [neg_neg, Real.exp_log (twoExpSurvival_pos hw0 hw1 t)]
  · intro t
    have hS : twoExpSurvival w r₁ r₂ t ≠ 0 := ne_of_gt (twoExpSurvival_pos hw0 hw1 t)
    have hf : twoExpDensity w r₁ r₂ t ≠ 0 := ne_of_gt (twoExpDensity_pos hw0 hw1 hr1_pos hr2_pos t)
    unfold iicrHazard iicrCurve
    field_simp [hS, hf]
  · intro t ht
    exact iicr_nonconstant_of_distinct_rates hw0 hw1 hr1_pos h12 ht

theorem spatial_pair_channel_breaks_iicr_nonidentifiability
    {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    (islandBetweenMean m c = islandWithinMean c + 1 / (2 * m) ∧
      islandWithinMean c < islandBetweenMean m c) ∧
    (∀ ne : ℝ, islandSpatialChannel m c ≠ panmicticSpatialChannel ne) ∧
    recoverMigrationRate (islandWithinMean c) (islandBetweenMean m c) = m ∧
    (islandFst m c = 1 / (1 + 2 * m * islandWithinMean c) ∧
      0 < islandFst m c ∧ islandFst m c < 1) := by
  have hW_pos : 0 < islandWithinMean c := by
    unfold islandWithinMean Rhone.Coalescent.IslandPair.sameTime
    norm_num
    positivity
  have hB_eq : islandBetweenMean m c = islandWithinMean c + 1 / (2 * m) := by
    unfold islandBetweenMean islandWithinMean Rhone.Coalescent.IslandPair.differentTime
    norm_num
  have hWB : islandWithinMean c < islandBetweenMean m c := by
    rw [hB_eq]
    have hinv : 0 < 1 / (2 * m) := by positivity
    linarith
  have hFst_eq : islandFst m c = 1 / (1 + 2 * m * islandWithinMean c) := by
    unfold islandFst
    rw [hB_eq]
    have hden1 : 2 * m ≠ 0 := by positivity
    have hden2 : 1 + 2 * m * islandWithinMean c ≠ 0 := by positivity
    have hden3 : islandWithinMean c + 1 / (2 * m) ≠ 0 := by positivity
    field_simp [hden1, hden2, hden3]
    ring
  refine ⟨⟨hB_eq, hWB⟩, ?_, ?_, ⟨hFst_eq, ?_, ?_⟩⟩
  · intro ne hEq
    unfold islandSpatialChannel panmicticSpatialChannel at hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    linarith
  · unfold recoverMigrationRate
    rw [hB_eq]
    have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [hm0]
    ring
  · rw [hFst_eq]
    positivity
  · rw [hFst_eq, div_lt_one (by positivity)]
    have hprod : 0 < 2 * m * islandWithinMean c := by positivity
    linarith

theorem islandSpatialChannel_injective
    {m₁ m₂ c₁ c₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hEq : islandSpatialChannel m₁ c₁ = islandSpatialChannel m₂ c₂) :
    m₁ = m₂ ∧ c₁ = c₂ := by
  unfold islandSpatialChannel at hEq
  rcases Prod.mk.inj hEq with ⟨hW, hB⟩
  have hrec1 := (spatial_pair_channel_breaks_iicr_nonidentifiability hm₁ hc₁).2.2.1
  have hrec2 := (spatial_pair_channel_breaks_iicr_nonidentifiability hm₂ hc₂).2.2.1
  have hm_eq : m₁ = m₂ := by
    rw [← hrec1, hW, hB, hrec2]
  have hc_eq : c₁ = c₂ := by
    unfold islandWithinMean Rhone.Coalescent.IslandPair.sameTime at hW
    norm_num at hW
    have hc10 : c₁ ≠ 0 := ne_of_gt hc₁
    have hc20 : c₂ ≠ 0 := ne_of_gt hc₂
    field_simp [hc10, hc20] at hW
    linarith
  exact ⟨hm_eq, hc_eq⟩

theorem generalDeme_spatial_breaks_panmixia
    (d : ℕ) (hd : 2 ≤ d) {m c : ℝ} (hm : 0 < m) (_hc : 0 < c) :
    Rhone.Coalescent.IslandPair.sameTime d c <
        Rhone.Coalescent.IslandPair.differentTime d m c ∧
    ((d - 1 : ℕ) : ℝ) /
        (2 * (Rhone.Coalescent.IslandPair.differentTime d m c -
          Rhone.Coalescent.IslandPair.sameTime d c)) = m := by
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 1 by omega)
  have hdiff : Rhone.Coalescent.IslandPair.differentTime d m c -
      Rhone.Coalescent.IslandPair.sameTime d c = ((d - 1 : ℕ) : ℝ) / (2 * m) := by
    unfold Rhone.Coalescent.IslandPair.differentTime
    ring
  refine ⟨?_, ?_⟩
  · unfold Rhone.Coalescent.IslandPair.differentTime
    have hterm : 0 < ((d - 1 : ℕ) : ℝ) / (2 * m) := by positivity
    linarith
  · rw [hdiff]
    have hd10 : ((d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd1
    have hm0 : m ≠ 0 := ne_of_gt hm
    field_simp [hd10, hm0]

end Wall1_IICR_SpatialBreaking

section Wall7_BGS_Sweep_Demog

noncomputable def bgsFactor (u r : ℝ) : ℝ :=
  Real.exp (-u / r)

noncomputable def windowDiversity (θ₀ b u r p_hh : ℝ) : ℝ :=
  θ₀ * b * bgsFactor u r * (1 - p_hh)

def sweepH12 (h₀ p_hh : ℝ) : ℝ :=
  h₀ + (1 - h₀) * p_hh ^ 2

noncomputable def genomicThreeChannel (θ₀ h₀ rLow rHigh b u p_hh : ℝ) : ℝ × ℝ × ℝ :=
  (windowDiversity θ₀ b u rLow p_hh, windowDiversity θ₀ b u rHigh p_hh, sweepH12 h₀ p_hh)

noncomputable def recoverSweepPhh (h₀ h12 : ℝ) : ℝ :=
  Real.sqrt ((h12 - h₀) / (1 - h₀))

noncomputable def recoverBgsU (rLow rHigh πLow πHigh : ℝ) : ℝ :=
  Real.log (πHigh / πLow) / (1 / rLow - 1 / rHigh)

noncomputable def recoverBottleneckB (θ₀ h₀ rLow rHigh πLow πHigh h12 : ℝ) : ℝ :=
  πHigh /
    (θ₀ * bgsFactor (recoverBgsU rLow rHigh πLow πHigh) rHigh * (1 - recoverSweepPhh h₀ h12))

theorem bgsFactor_pos (u r : ℝ) : 0 < bgsFactor u r :=
  Real.exp_pos (-u / r)

theorem bgsFactor_zero (r : ℝ) : bgsFactor 0 r = 1 := by
  simp [bgsFactor]

theorem bgsFactor_lt_one {u r : ℝ} (hu : 0 < u) (hr : 0 < r) : bgsFactor u r < 1 := by
  unfold bgsFactor
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) hr

theorem bgsFactor_strictMono_r {u rLow rHigh : ℝ}
    (hu : 0 < u) (hrL : 0 < rLow) (hrLH : rLow < rHigh) :
    bgsFactor u rLow < bgsFactor u rHigh := by
  unfold bgsFactor
  apply Real.exp_lt_exp.mpr
  have hrH : 0 < rHigh := lt_trans hrL hrLH
  have hinv : 1 / rHigh < 1 / rLow := one_div_lt_one_div_of_lt hrL hrLH
  have hmul : u * (1 / rHigh) < u * (1 / rLow) := mul_lt_mul_of_pos_left hinv hu
  have hdiv : u / rHigh < u / rLow := by simpa [div_eq_mul_inv] using hmul
  have hneg : -(u / rLow) < -(u / rHigh) := neg_lt_neg hdiv
  simpa [neg_div] using hneg

theorem diversity_threeway_collision {θ₀ r πStar : ℝ}
    (hθ : 0 < θ₀) (hr : 0 < r) (hπ0 : 0 < πStar) (hπθ : πStar < θ₀) :
    ∃ b u p_hh : ℝ,
      (0 < b ∧ b < 1) ∧ 0 < u ∧ (0 < p_hh ∧ p_hh < 1) ∧
      windowDiversity θ₀ b 0 r 0 = πStar ∧
      windowDiversity θ₀ 1 u r 0 = πStar ∧
      windowDiversity θ₀ 1 0 r p_hh = πStar := by
  refine ⟨πStar / θ₀, r * Real.log (θ₀ / πStar), 1 - πStar / θ₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨div_pos hπ0 hθ, (div_lt_one hθ).mpr hπθ⟩
  · have hgt : 1 < θ₀ / πStar := (one_lt_div hπ0).mpr hπθ
    exact mul_pos hr (Real.log_pos hgt)
  · have hlt : πStar / θ₀ < 1 := (div_lt_one hθ).mpr hπθ
    have hgt0 : 0 < πStar / θ₀ := div_pos hπ0 hθ
    exact ⟨by linarith, by linarith⟩
  · unfold windowDiversity
    rw [bgsFactor_zero]
    field_simp [ne_of_gt hθ]
    ring
  · unfold windowDiversity bgsFactor
    have hr0 : r ≠ 0 := ne_of_gt hr
    have harg : -(r * Real.log (θ₀ / πStar)) / r = Real.log (πStar / θ₀) := by
      rw [show -(r * Real.log (θ₀ / πStar)) / r = -Real.log (θ₀ / πStar) by
        field_simp [hr0]]
      rw [← Real.log_inv, inv_div]
    rw [harg, Real.exp_log (div_pos hπ0 hθ)]
    field_simp [ne_of_gt hθ]
    ring
  · unfold windowDiversity
    rw [bgsFactor_zero]
    field_simp [ne_of_gt hθ]
    ring

theorem recomb_haplotype_channel_breaks_bgs_sweep_demog
    {θ₀ h₀ rLow rHigh : ℝ}
    (hθ : 0 < θ₀) (_hh0 : 0 ≤ h₀) (hh1 : h₀ < 1) (hrL : 0 < rLow) (hrLH : rLow < rHigh) :
    (∀ b : ℝ, 0 < b →
      windowDiversity θ₀ b 0 rLow 0 = windowDiversity θ₀ b 0 rHigh 0 ∧
      sweepH12 h₀ 0 = h₀) ∧
    (∀ b u : ℝ, 0 < b → 0 < u →
      windowDiversity θ₀ b u rLow 0 < windowDiversity θ₀ b u rHigh 0 ∧
      sweepH12 h₀ 0 = h₀) ∧
    (∀ b u p_hh : ℝ, 0 < b → 0 ≤ u → 0 < p_hh → p_hh < 1 →
      h₀ < sweepH12 h₀ p_hh) ∧
    (∀ b₁ b₂ b₃ u₂ u₃ p₃ : ℝ,
      0 < b₁ → 0 < b₂ → 0 < b₃ → 0 < u₂ → 0 ≤ u₃ → 0 < p₃ → p₃ < 1 →
      genomicThreeChannel θ₀ h₀ rLow rHigh b₁ 0 0 ≠
        genomicThreeChannel θ₀ h₀ rLow rHigh b₂ u₂ 0 ∧
      genomicThreeChannel θ₀ h₀ rLow rHigh b₁ 0 0 ≠
        genomicThreeChannel θ₀ h₀ rLow rHigh b₃ u₃ p₃ ∧
      genomicThreeChannel θ₀ h₀ rLow rHigh b₂ u₂ 0 ≠
        genomicThreeChannel θ₀ h₀ rLow rHigh b₃ u₃ p₃) := by
  have hA : ∀ b : ℝ, 0 < b →
      windowDiversity θ₀ b 0 rLow 0 = windowDiversity θ₀ b 0 rHigh 0 ∧
      sweepH12 h₀ 0 = h₀ := by
    intro b _
    exact ⟨by simp [windowDiversity, bgsFactor_zero], by simp [sweepH12]⟩
  have hB : ∀ b u : ℝ, 0 < b → 0 < u →
      windowDiversity θ₀ b u rLow 0 < windowDiversity θ₀ b u rHigh 0 ∧
      sweepH12 h₀ 0 = h₀ := by
    intro b u hb hu
    refine ⟨?_, by simp [sweepH12]⟩
    unfold windowDiversity
    have hbgs := bgsFactor_strictMono_r hu hrL hrLH
    have hcoeff : 0 < θ₀ * b := mul_pos hθ hb
    nlinarith
  have hC : ∀ b u p_hh : ℝ, 0 < b → 0 ≤ u → 0 < p_hh → p_hh < 1 →
      h₀ < sweepH12 h₀ p_hh := by
    intro _ _ p_hh _ _ hp0 _
    unfold sweepH12
    have h1h : 0 < 1 - h₀ := sub_pos.mpr hh1
    have hsq : 0 < p_hh ^ 2 := sq_pos_of_pos hp0
    have hterm : 0 < (1 - h₀) * p_hh ^ 2 := mul_pos h1h hsq
    linarith
  refine ⟨hA, hB, hC, ?_⟩
  intro b₁ b₂ b₃ u₂ u₃ p₃ hb₁ hb₂ hb₃ hu₂ hu₃ hp₃0 hp₃1
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    unfold genomicThreeChannel at hEq
    rcases Prod.mk.inj hEq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, _⟩
    have heq1 := (hA b₁ hb₁).1
    have hlt2 := (hB b₂ u₂ hb₂ hu₂).1
    linarith
  · intro hEq
    unfold genomicThreeChannel at hEq
    rcases Prod.mk.inj hEq with ⟨_, h23⟩
    rcases Prod.mk.inj h23 with ⟨_, h3⟩
    have heq1 := (hA b₁ hb₁).2
    have hlt3 := hC b₃ u₃ p₃ hb₃ hu₃ hp₃0 hp₃1
    linarith
  · intro hEq
    unfold genomicThreeChannel at hEq
    rcases Prod.mk.inj hEq with ⟨_, h23⟩
    rcases Prod.mk.inj h23 with ⟨_, h3⟩
    have heq2 := (hB b₂ u₂ hb₂ hu₂).2
    have hlt3 := hC b₃ u₃ p₃ hb₃ hu₃ hp₃0 hp₃1
    linarith

theorem recomb_channel_sweep_gradient_bias
    {θ₀ rLow rHigh b u p_hhLow p_hhHigh : ℝ}
    (hθ : 0 < θ₀) (hrL : 0 < rLow) (hrLH : rLow < rHigh)
    (hb : 0 < b) (hpL1 : p_hhLow < 1) (hpH1 : p_hhHigh < 1) :
    recoverBgsU rLow rHigh
      (windowDiversity θ₀ b u rLow p_hhLow)
      (windowDiversity θ₀ b u rHigh p_hhHigh) =
    u + Real.log ((1 - p_hhHigh) / (1 - p_hhLow)) / (1 / rLow - 1 / rHigh) := by
  unfold recoverBgsU windowDiversity bgsFactor
  have hθ0 : θ₀ ≠ 0 := ne_of_gt hθ
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hrH : 0 < rHigh := lt_trans hrL hrLH
  have hrL0 : rLow ≠ 0 := ne_of_gt hrL
  have hrH0 : rHigh ≠ 0 := ne_of_gt hrH
  have h1pL : 0 < 1 - p_hhLow := sub_pos.mpr hpL1
  have h1pH : 0 < 1 - p_hhHigh := sub_pos.mpr hpH1
  have hinv_diff : 1 / rLow - 1 / rHigh ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_div_lt_one_div_of_lt hrL hrLH))
  have hratio :
      (θ₀ * b * Real.exp (-u / rHigh) * (1 - p_hhHigh)) /
        (θ₀ * b * Real.exp (-u / rLow) * (1 - p_hhLow)) =
      Real.exp (u * (1 / rLow - 1 / rHigh)) * ((1 - p_hhHigh) / (1 - p_hhLow)) := by
    have hcancel :
        (θ₀ * b * Real.exp (-u / rHigh) * (1 - p_hhHigh)) /
          (θ₀ * b * Real.exp (-u / rLow) * (1 - p_hhLow)) =
        (Real.exp (-u / rHigh) / Real.exp (-u / rLow)) * ((1 - p_hhHigh) / (1 - p_hhLow)) := by
      have he0 : Real.exp (-u / rLow) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hθ0, hb0, h1pL.ne', he0]
    rw [hcancel, ← Real.exp_sub]
    congr 2
    field_simp [hrL0, hrH0]
    ring
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' (div_pos h1pH h1pL).ne', Real.log_exp, add_div,
    mul_div_cancel_right₀ u hinv_diff]

theorem recomb_haplotype_channel_identifies_all_params
    {θ₀ h₀ rLow rHigh b u p_hhLow p_hhHigh : ℝ}
    (hθ : 0 < θ₀) (_hh0 : 0 ≤ h₀) (hh1 : h₀ < 1)
    (hrL : 0 < rLow) (hrLH : rLow < rHigh)
    (hb : 0 < b) (_hu : 0 ≤ u) (hp0 : 0 ≤ p_hhLow) (hp1 : p_hhLow < 1)
    (hconst_sweep : p_hhLow = p_hhHigh) :
    let πLow := windowDiversity θ₀ b u rLow p_hhLow
    let πHigh := windowDiversity θ₀ b u rHigh p_hhHigh
    let h12 := sweepH12 h₀ p_hhLow
    recoverSweepPhh h₀ h12 = p_hhLow ∧
    recoverBgsU rLow rHigh πLow πHigh = u ∧
    recoverBottleneckB θ₀ h₀ rLow rHigh πLow πHigh h12 = b := by
  subst hconst_sweep
  dsimp only
  have h1h : 1 - h₀ ≠ 0 := ne_of_gt (sub_pos.mpr hh1)
  have h1p : 1 - p_hhLow ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hrecP : recoverSweepPhh h₀ (sweepH12 h₀ p_hhLow) = p_hhLow := by
    unfold recoverSweepPhh sweepH12
    have hsimp : (h₀ + (1 - h₀) * p_hhLow ^ 2 - h₀) / (1 - h₀) = p_hhLow ^ 2 := by
      field_simp [h1h]
      ring
    rw [hsimp, Real.sqrt_sq hp0]
  have hrecU :
      recoverBgsU rLow rHigh
        (windowDiversity θ₀ b u rLow p_hhLow)
        (windowDiversity θ₀ b u rHigh p_hhLow) = u := by
    rw [recomb_channel_sweep_gradient_bias hθ hrL hrLH hb hp1 hp1, div_self h1p, Real.log_one,
      zero_div, add_zero]
  have hrecB :
      recoverBottleneckB θ₀ h₀ rLow rHigh
        (windowDiversity θ₀ b u rLow p_hhLow)
        (windowDiversity θ₀ b u rHigh p_hhLow)
        (sweepH12 h₀ p_hhLow) = b := by
    unfold recoverBottleneckB
    rw [hrecU, hrecP]
    unfold windowDiversity
    have hθ0 : θ₀ ≠ 0 := ne_of_gt hθ
    have hbgs0 : bgsFactor u rHigh ≠ 0 := ne_of_gt (bgsFactor_pos u rHigh)
    field_simp [hθ0, hbgs0, h1p]
  exact ⟨hrecP, hrecU, hrecB⟩

theorem genomicThreeChannel_injective
    {θ₀ h₀ rLow rHigh b₁ b₂ u₁ u₂ p₁ p₂ : ℝ}
    (hθ : 0 < θ₀) (hh0 : 0 ≤ h₀) (hh1 : h₀ < 1)
    (hrL : 0 < rLow) (hrLH : rLow < rHigh)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ < 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ < 1)
    (hEq : genomicThreeChannel θ₀ h₀ rLow rHigh b₁ u₁ p₁ =
      genomicThreeChannel θ₀ h₀ rLow rHigh b₂ u₂ p₂) :
    b₁ = b₂ ∧ u₁ = u₂ ∧ p₁ = p₂ := by
  unfold genomicThreeChannel at hEq
  rcases Prod.mk.inj hEq with ⟨hL, hRH⟩
  rcases Prod.mk.inj hRH with ⟨hH, h12⟩
  have h1 := recomb_haplotype_channel_identifies_all_params
    hθ hh0 hh1 hrL hrLH hb₁ hu₁ hp₁0 hp₁1 rfl
  have h2 := recomb_haplotype_channel_identifies_all_params
    hθ hh0 hh1 hrL hrLH hb₂ hu₂ hp₂0 hp₂1 rfl
  exact ⟨by rw [← h1.2.2, hL, hH, h12, h2.2.2],
    by rw [← h1.2.1, hL, hH, h2.2.1],
    by rw [← h1.1, h12, h2.1]⟩

end Wall7_BGS_Sweep_Demog

section Wall8_MendelianRandomization

noncomputable def empMean {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, x j) / (K : ℝ)

noncomputable def empCov {K : ℕ} (x y : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, (x j - empMean x) * (y j - empMean y)) / (K : ℝ)

noncomputable def empVar {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  empCov x x

noncomputable def mrOutcome {K : ℕ} (β : ℝ) (γ α : Fin K → ℝ) : Fin K → ℝ :=
  fun j => β * γ j + α j

noncomputable def waldRatio (γ₀ Γ₀ : ℝ) : ℝ :=
  Γ₀ / γ₀

noncomputable def ivwEstimate {K : ℕ} (γ Γ : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, γ j * Γ j) / (∑ j : Fin K, (γ j) ^ 2)

noncomputable def mrEggerSlope {K : ℕ} (γ Γ : Fin K → ℝ) : ℝ :=
  empCov γ Γ / empVar γ

noncomputable def mrEggerIntercept {K : ℕ} (γ Γ : Fin K → ℝ) : ℝ :=
  empMean Γ - mrEggerSlope γ Γ * empMean γ

theorem empMean_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    empMean (fun _ : Fin K => c) = c := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp [empMean, mul_div_cancel_left₀ c hK']

theorem empMean_add {K : ℕ} (x y : Fin K → ℝ) :
    empMean (fun j => x j + y j) = empMean x + empMean y := by
  simp [empMean, Finset.sum_add_distrib, add_div]

theorem empMean_const_mul {K : ℕ} (c : ℝ) (x : Fin K → ℝ) :
    empMean (fun j => c * x j) = c * empMean x := by
  simp [empMean, ← Finset.mul_sum, mul_div_assoc]

theorem empCov_add_right {K : ℕ} (x y z : Fin K → ℝ) :
    empCov x (fun j => y j + z j) = empCov x y + empCov x z := by
  unfold empCov
  rw [empMean_add]
  have hterm :
      ∀ j : Fin K,
        (x j - empMean x) * (y j + z j - (empMean y + empMean z)) =
          (x j - empMean x) * (y j - empMean y) + (x j - empMean x) * (z j - empMean z) := by
    intro j
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, add_div]

theorem empCov_const_right {K : ℕ} (x : Fin K → ℝ) (c : ℝ) :
    empCov x (fun _ => c) = 0 := by
  by_cases hK : K = 0
  · subst hK
    simp [empCov]
  · have hpos : 0 < K := Nat.pos_of_ne_zero hK
    simp [empCov, empMean_const hpos c]

theorem empCov_const_mul_right {K : ℕ} (c : ℝ) (x y : Fin K → ℝ) :
    empCov x (fun j => c * y j) = c * empCov x y := by
  unfold empCov
  rw [empMean_const_mul]
  have hterm :
      ∀ j : Fin K,
        (x j - empMean x) * (c * y j - c * empMean y) =
          c * ((x j - empMean x) * (y j - empMean y)) := by
    intro j
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem empVar_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ empVar x := by
  unfold empVar empCov
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro j _
    exact mul_self_nonneg (x j - empMean x)
  · exact Nat.cast_nonneg K

theorem empVar_pos_of_two_distinct {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ)
    (h : ∃ i j : Fin K, x i ≠ x j) : 0 < empVar x := by
  obtain ⟨i, j, hij⟩ := h
  have hex : ∃ k : Fin K, x k ≠ empMean x := by
    by_cases hi : x i = empMean x
    · refine ⟨j, ?_⟩
      intro hj
      exact hij (hi.trans hj.symm)
    · exact ⟨i, hi⟩
  obtain ⟨k, hk⟩ := hex
  unfold empVar empCov
  apply div_pos
  · apply Finset.sum_pos'
    · intro l _
      exact mul_self_nonneg (x l - empMean x)
    · refine ⟨k, Finset.mem_univ k, ?_⟩
      have hsub : x k - empMean x ≠ 0 := sub_ne_zero.mpr hk
      exact mul_self_pos.mpr hsub
  · exact Nat.cast_pos.mpr hK

theorem waldRatio_pleiotropy_bias {γ₀ : ℝ} (hγ : γ₀ ≠ 0) (β α₀ : ℝ) :
    waldRatio γ₀ (β * γ₀ + α₀) = β + α₀ / γ₀ := by
  unfold waldRatio
  rw [add_div, mul_div_cancel_right₀ β hγ]

theorem ivwEstimate_bias_eq {K : ℕ} (γ α : Fin K → ℝ) (β : ℝ)
    (hγ : ∑ j : Fin K, (γ j) ^ 2 ≠ 0) :
    ivwEstimate γ (mrOutcome β γ α) =
      β + (∑ j : Fin K, γ j * α j) / (∑ j : Fin K, (γ j) ^ 2) := by
  unfold ivwEstimate mrOutcome
  have hterm : ∀ j : Fin K, γ j * (β * γ j + α j) = β * (γ j) ^ 2 + γ j * α j := by
    intro j
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_cancel_right₀ β hγ]

theorem ivw_pleiotropy_nonidentifiable {K : ℕ} (γ : Fin K → ℝ) (β Δ : ℝ)
    (hsum : ∑ j : Fin K, γ j ≠ 0) (hsq : ∑ j : Fin K, (γ j) ^ 2 ≠ 0) :
    ∃ α₀ : ℝ, ivwEstimate γ (mrOutcome β γ (fun _ => α₀)) = β + Δ := by
  refine ⟨Δ * (∑ j : Fin K, (γ j) ^ 2) / (∑ j : Fin K, γ j), ?_⟩
  rw [ivwEstimate_bias_eq γ _ β hsq, ← Finset.sum_mul]
  field_simp [hsum, hsq]

theorem ivw_null_collides_with_causal {K : ℕ} (γ : Fin K → ℝ) (β_alt : ℝ)
    (hsum : ∑ j : Fin K, γ j ≠ 0) (hsq : ∑ j : Fin K, (γ j) ^ 2 ≠ 0) :
    ∃ α₀ : ℝ,
      ivwEstimate γ (mrOutcome 0 γ (fun _ => α₀)) =
        ivwEstimate γ (mrOutcome β_alt γ (fun _ => 0)) := by
  obtain ⟨α₀, hα⟩ := ivw_pleiotropy_nonidentifiable γ 0 β_alt hsum hsq
  refine ⟨α₀, ?_⟩
  rw [hα, zero_add, ivwEstimate_bias_eq γ (fun _ => 0) β_alt hsq]
  simp

theorem mrEggerSlope_decomp {K : ℕ} (γ α : Fin K → ℝ) (β : ℝ) (hvar : 0 < empVar γ) :
    mrEggerSlope γ (mrOutcome β γ α) = β + empCov γ α / empVar γ := by
  unfold mrEggerSlope mrOutcome
  rw [empCov_add_right, empCov_const_mul_right]
  change (β * empVar γ + empCov γ α) / empVar γ = β + empCov γ α / empVar γ
  rw [add_div, mul_div_cancel_right₀ β (ne_of_gt hvar)]

theorem mrEgger_breaks_directional_pleiotropy {K : ℕ} (hK : 0 < K) (γ α : Fin K → ℝ)
    (β α₀ : ℝ) (hvar : 0 < empVar γ) (hInSIDE : empCov γ α = 0) :
    mrEggerSlope γ (mrOutcome β γ (fun j => α₀ + α j)) = β ∧
      mrEggerIntercept γ (mrOutcome β γ (fun j => α₀ + α j)) = α₀ + empMean α := by
  have hslope : mrEggerSlope γ (mrOutcome β γ (fun j => α₀ + α j)) = β := by
    rw [mrEggerSlope_decomp γ (fun j => α₀ + α j) β hvar]
    rw [empCov_add_right, empCov_const_right, hInSIDE]
    simp
  refine ⟨hslope, ?_⟩
  unfold mrEggerIntercept
  rw [hslope]
  unfold mrOutcome
  rw [empMean_add, empMean_const_mul, empMean_add, empMean_const hK α₀]
  ring

theorem mrEgger_intercept_recovers_pleiotropy {K : ℕ} (hK : 0 < K) (γ α : Fin K → ℝ)
    (β α₀ : ℝ) (hvar : 0 < empVar γ) (hInSIDE : empCov γ α = 0) (hmean : empMean α = 0) :
    mrEggerIntercept γ (mrOutcome β γ (fun j => α₀ + α j)) = α₀ := by
  rw [(mrEgger_breaks_directional_pleiotropy hK γ α β α₀ hvar hInSIDE).2, hmean, add_zero]

theorem sum_sq_pos_of_sum_ne_zero {K : ℕ} (γ : Fin K → ℝ) (hsum : ∑ j : Fin K, γ j ≠ 0) :
    0 < ∑ j : Fin K, (γ j) ^ 2 := by
  have hex : ∃ j : Fin K, γ j ≠ 0 := by
    by_contra h
    exact hsum (Finset.sum_eq_zero (fun j _ => by by_contra hj; exact h ⟨j, hj⟩))
  obtain ⟨j, hj⟩ := hex
  apply Finset.sum_pos'
  · intro l _
    exact sq_nonneg (γ l)
  · exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩

theorem mrEgger_separates_null_from_causal {K : ℕ} (hK : 0 < K) (γ : Fin K → ℝ) (β_alt : ℝ)
    (hvar : 0 < empVar γ) (hsum : ∑ j : Fin K, γ j ≠ 0) (hβ : β_alt ≠ 0) :
    let α₀ : ℝ := β_alt * (∑ j : Fin K, (γ j) ^ 2) / (∑ j : Fin K, γ j)
    ivwEstimate γ (mrOutcome 0 γ (fun _ => α₀)) =
        ivwEstimate γ (mrOutcome β_alt γ (fun _ => 0)) ∧
      mrEggerSlope γ (mrOutcome 0 γ (fun _ => α₀)) = 0 ∧
      mrEggerSlope γ (mrOutcome β_alt γ (fun _ => 0)) = β_alt ∧
      mrEggerIntercept γ (mrOutcome 0 γ (fun _ => α₀)) = α₀ ∧
      α₀ ≠ 0 := by
  intro α₀
  have hsq_pos : 0 < ∑ j : Fin K, (γ j) ^ 2 := sum_sq_pos_of_sum_ne_zero γ hsum
  have hsq : ∑ j : Fin K, (γ j) ^ 2 ≠ 0 := ne_of_gt hsq_pos
  have hα₀_ne : α₀ ≠ 0 := div_ne_zero (mul_ne_zero hβ hsq) hsum
  have h_ivw :
      ivwEstimate γ (mrOutcome 0 γ (fun _ => α₀)) =
        ivwEstimate γ (mrOutcome β_alt γ (fun _ => 0)) := by
    rw [ivwEstimate_bias_eq γ (fun _ => α₀) 0 hsq,
      ivwEstimate_bias_eq γ (fun _ => 0) β_alt hsq]
    simp only [zero_add, mul_zero, Finset.sum_const_zero, zero_div, add_zero, ← Finset.sum_mul]
    dsimp only [α₀]
    field_simp [hsum, hsq]
  have hzero_cov : empCov γ (fun _ : Fin K => (0 : ℝ)) = 0 := empCov_const_right γ 0
  have hzero_mean : empMean (fun _ : Fin K => (0 : ℝ)) = 0 := empMean_const hK 0
  have h_null :=
    mrEgger_breaks_directional_pleiotropy hK γ (fun _ => 0) 0 α₀ hvar hzero_cov
  have h_causal :=
    mrEgger_breaks_directional_pleiotropy hK γ (fun _ => 0) β_alt 0 hvar hzero_cov
  have hfun_null : (fun _ : Fin K => α₀ + (0 : ℝ)) = (fun _ : Fin K => α₀) := by
    funext j
    ring
  have hfun_causal : (fun _ : Fin K => (0 : ℝ) + 0) = (fun _ : Fin K => (0 : ℝ)) := by
    funext j
    ring
  rw [hfun_null] at h_null
  rw [hfun_causal] at h_causal
  refine ⟨h_ivw, h_null.1, h_causal.1, ?_, hα₀_ne⟩
  rw [h_null.2, hzero_mean, add_zero]

end Wall8_MendelianRandomization

section Wall9_GWAS_FineMapping

noncomputable def marginalZSq (N r β : ℝ) : ℝ :=
  N * r ^ 2 * β ^ 2

noncomputable def profileLogBF (N r β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * marginalZSq N r β

noncomputable def wakefieldLogABF (W N r β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 / (1 + W)) +
    (1 / 2 : ℝ) * (W / (1 + W)) * marginalZSq N r β

noncomputable def twoVariantPipCausal (logBFc logBFt : ℝ) : ℝ :=
  Real.exp logBFc / (Real.exp logBFc + Real.exp logBFt)

noncomputable def twoVariantPipTag (logBFc logBFt : ℝ) : ℝ :=
  Real.exp logBFt / (Real.exp logBFc + Real.exp logBFt)

noncomputable def jointLogBF (N₁ r₁ N₂ r₂ β : ℝ) : ℝ :=
  profileLogBF N₁ r₁ β + profileLogBF N₂ r₂ β

noncomputable def jointWakefieldLogABF (W N₁ r₁ N₂ r₂ β : ℝ) : ℝ :=
  wakefieldLogABF W N₁ r₁ β + wakefieldLogABF W N₂ r₂ β

theorem twoVariantPip_sum_one (a b : ℝ) :
    twoVariantPipCausal a b + twoVariantPipTag a b = 1 := by
  unfold twoVariantPipCausal twoVariantPipTag
  have hpos : 0 < Real.exp a + Real.exp b := add_pos (Real.exp_pos a) (Real.exp_pos b)
  rw [← add_div, div_self (ne_of_gt hpos)]

theorem twoVariantPipCausal_eq_logistic (a b : ℝ) :
    twoVariantPipCausal a b = 1 / (1 + Real.exp (-(a - b))) := by
  unfold twoVariantPipCausal
  have hexp : Real.exp a * (1 + Real.exp (-(a - b))) = Real.exp a + Real.exp b := by
    rw [mul_add, mul_one, ← Real.exp_add]
    have harg : a + -(a - b) = b := by ring
    rw [harg]
  rw [← hexp]
  have ha : Real.exp a ≠ 0 := ne_of_gt (Real.exp_pos a)
  rw [div_mul_eq_div_div, div_self ha]

theorem twoVariantPipCausal_gt_half_iff (a b : ℝ) :
    (1 / 2 : ℝ) < twoVariantPipCausal a b ↔ b < a := by
  rw [twoVariantPipCausal_eq_logistic]
  have hpos : 0 < 1 + Real.exp (-(a - b)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [one_div_lt_one_div (by norm_num : (0 : ℝ) < 2) hpos]
  constructor
  · intro h
    have hexp : Real.exp (-(a - b)) < Real.exp 0 := by
      rw [Real.exp_zero]
      linarith
    have harg : -(a - b) < 0 := Real.exp_lt_exp.mp hexp
    linarith
  · intro h
    have harg : -(a - b) < 0 := by linarith
    have hexp : Real.exp (-(a - b)) < 1 := by
      simpa [Real.exp_zero] using Real.exp_lt_exp.mpr harg
    linarith

theorem single_ancestry_ld_tie {r₁ : ℝ} (hr₁ : r₁ ^ 2 = 1) (N₁ β W : ℝ) :
    marginalZSq N₁ 1 β = marginalZSq N₁ r₁ β ∧
      (profileLogBF N₁ 1 β = profileLogBF N₁ r₁ β ∧
        wakefieldLogABF W N₁ 1 β = wakefieldLogABF W N₁ r₁ β) ∧
      (twoVariantPipCausal (profileLogBF N₁ 1 β) (profileLogBF N₁ r₁ β) = 1 / 2 ∧
        twoVariantPipTag (profileLogBF N₁ 1 β) (profileLogBF N₁ r₁ β) = 1 / 2) ∧
      twoVariantPipCausal (wakefieldLogABF W N₁ 1 β) (wakefieldLogABF W N₁ r₁ β) = 1 / 2 := by
  have hz : marginalZSq N₁ 1 β = marginalZSq N₁ r₁ β := by
    simp [marginalZSq, hr₁]
  have hp : profileLogBF N₁ 1 β = profileLogBF N₁ r₁ β := by
    simp [profileLogBF, hz]
  have hw : wakefieldLogABF W N₁ 1 β = wakefieldLogABF W N₁ r₁ β := by
    simp [wakefieldLogABF, hz]
  have hpip_self : ∀ x : ℝ, twoVariantPipCausal x x = 1 / 2 ∧ twoVariantPipTag x x = 1 / 2 := by
    intro x
    have hx : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
    constructor
    · unfold twoVariantPipCausal
      field_simp [hx]
      ring
    · unfold twoVariantPipTag
      field_simp [hx]
      ring
  refine ⟨hz, ⟨hp, hw⟩, ?_, ?_⟩
  · rw [hp]
    exact hpip_self (profileLogBF N₁ r₁ β)
  · rw [hw]
    exact (hpip_self (wakefieldLogABF W N₁ r₁ β)).1

theorem jointLogBF_gap_eq (N₁ r₁ N₂ r₂ β : ℝ) :
    jointLogBF N₁ 1 N₂ 1 β - jointLogBF N₁ r₁ N₂ r₂ β =
      (1 / 2 : ℝ) * (N₁ * (1 - r₁ ^ 2) + N₂ * (1 - r₂ ^ 2)) * β ^ 2 := by
  simp only [jointLogBF, profileLogBF, marginalZSq]
  ring

theorem jointWakefieldLogABF_gap_eq (W N₁ r₁ N₂ r₂ β : ℝ) :
    jointWakefieldLogABF W N₁ 1 N₂ 1 β - jointWakefieldLogABF W N₁ r₁ N₂ r₂ β =
      (1 / 2 : ℝ) * (W / (1 + W)) * (N₁ * (1 - r₁ ^ 2) + N₂ * (1 - r₂ ^ 2)) * β ^ 2 := by
  simp only [jointWakefieldLogABF, wakefieldLogABF, marginalZSq]
  ring

theorem crossAncestry_fineMapping_breaks_ld_tie {r₁ r₂ N₂ β W : ℝ} (N₁ : ℝ)
    (hr₁ : r₁ ^ 2 = 1) (hN₂ : 0 < N₂) (hβ : β ≠ 0) (hr₂ : |r₂| < 1) (hW : 0 < W) :
    jointLogBF N₁ r₁ N₂ r₂ β < jointLogBF N₁ 1 N₂ 1 β ∧
      ((1 / 2 : ℝ) <
          twoVariantPipCausal (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β) ∧
        twoVariantPipTag (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β) < 1 / 2) ∧
      (jointWakefieldLogABF W N₁ r₁ N₂ r₂ β < jointWakefieldLogABF W N₁ 1 N₂ 1 β ∧
        (1 / 2 : ℝ) <
          twoVariantPipCausal (jointWakefieldLogABF W N₁ 1 N₂ 1 β)
            (jointWakefieldLogABF W N₁ r₁ N₂ r₂ β)) := by
  have hr₂_sq : r₂ ^ 2 < 1 := by nlinarith [abs_lt.mp hr₂]
  have h1r₂ : 0 < 1 - r₂ ^ 2 := sub_pos.mpr hr₂_sq
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hW_rat : 0 < W / (1 + W) := div_pos hW (by linarith)
  have hgap_prof : 0 < jointLogBF N₁ 1 N₂ 1 β - jointLogBF N₁ r₁ N₂ r₂ β := by
    rw [jointLogBF_gap_eq, hr₁]
    have hsimpl :
        (1 / 2 : ℝ) * (N₁ * (1 - 1) + N₂ * (1 - r₂ ^ 2)) * β ^ 2 =
          (1 / 2 : ℝ) * N₂ * (1 - r₂ ^ 2) * β ^ 2 := by
      ring
    rw [hsimpl]
    positivity
  have hlt_prof : jointLogBF N₁ r₁ N₂ r₂ β < jointLogBF N₁ 1 N₂ 1 β := sub_pos.mp hgap_prof
  have hpip_c :
      (1 / 2 : ℝ) <
        twoVariantPipCausal (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β) :=
    (twoVariantPipCausal_gt_half_iff _ _).mpr hlt_prof
  have hpip_t :
      twoVariantPipTag (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β) < 1 / 2 := by
    have hsum := twoVariantPip_sum_one (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β)
    linarith
  have hgap_wake :
      0 < jointWakefieldLogABF W N₁ 1 N₂ 1 β - jointWakefieldLogABF W N₁ r₁ N₂ r₂ β := by
    rw [jointWakefieldLogABF_gap_eq, hr₁]
    have hsimpl :
        (1 / 2 : ℝ) * (W / (1 + W)) * (N₁ * (1 - 1) + N₂ * (1 - r₂ ^ 2)) * β ^ 2 =
          (1 / 2 : ℝ) * (W / (1 + W)) * N₂ * (1 - r₂ ^ 2) * β ^ 2 := by
      ring
    rw [hsimpl]
    positivity
  have hlt_wake :
      jointWakefieldLogABF W N₁ r₁ N₂ r₂ β < jointWakefieldLogABF W N₁ 1 N₂ 1 β :=
    sub_pos.mp hgap_wake
  have hpip_w :
      (1 / 2 : ℝ) <
        twoVariantPipCausal (jointWakefieldLogABF W N₁ 1 N₂ 1 β)
          (jointWakefieldLogABF W N₁ r₁ N₂ r₂ β) :=
    (twoVariantPipCausal_gt_half_iff _ _).mpr hlt_wake
  exact ⟨hlt_prof, ⟨hpip_c, hpip_t⟩, ⟨hlt_wake, hpip_w⟩⟩

theorem tendsto_logistic_atTop_one {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => 1 / (1 + Real.exp (-(c * x)))) Filter.atTop (nhds 1) := by
  have hmul : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hneg : Filter.Tendsto (fun x : ℝ => -(c * x)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hmul
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-(c * x))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hden : Filter.Tendsto (fun x : ℝ => 1 + Real.exp (-(c * x))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp
  have hdiv :
      Filter.Tendsto (fun x : ℝ => 1 / (1 + Real.exp (-(c * x)))) Filter.atTop (nhds (1 / 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
  simpa using hdiv

theorem crossAncestry_pip_causal_tendsto_one {r₁ r₂ β : ℝ} (N₁ : ℝ)
    (hr₁ : r₁ ^ 2 = 1) (hβ : β ≠ 0) (hr₂ : |r₂| < 1) :
    Filter.Tendsto
        (fun N₂ : ℝ =>
          twoVariantPipCausal (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun N₂ : ℝ =>
          twoVariantPipTag (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β))
        Filter.atTop (nhds 0) := by
  have hr₂_sq : r₂ ^ 2 < 1 := by nlinarith [abs_lt.mp hr₂]
  have h1r₂ : 0 < 1 - r₂ ^ 2 := sub_pos.mpr hr₂_sq
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  set c : ℝ := (1 / 2 : ℝ) * (1 - r₂ ^ 2) * β ^ 2
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hfun :
      (fun N₂ : ℝ =>
          twoVariantPipCausal (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β)) =
        (fun N₂ : ℝ => 1 / (1 + Real.exp (-(c * N₂)))) := by
    funext N₂
    rw [twoVariantPipCausal_eq_logistic, jointLogBF_gap_eq, hr₁]
    have harg : (1 / 2 : ℝ) * (N₁ * (1 - 1) + N₂ * (1 - r₂ ^ 2)) * β ^ 2 = c * N₂ := by
      dsimp only [c]
      ring
    rw [harg]
  have hcausal :
      Filter.Tendsto
        (fun N₂ : ℝ =>
          twoVariantPipCausal (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β))
        Filter.atTop (nhds 1) := by
    rw [hfun]
    exact tendsto_logistic_atTop_one hc
  have htag_eq :
      (fun N₂ : ℝ =>
          twoVariantPipTag (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β)) =
        (fun N₂ : ℝ =>
          1 - twoVariantPipCausal (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β)) := by
    funext N₂
    have hsum := twoVariantPip_sum_one (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β)
    linarith
  have htag :
      Filter.Tendsto
        (fun N₂ : ℝ =>
          twoVariantPipTag (jointLogBF N₁ 1 N₂ 1 β) (jointLogBF N₁ r₁ N₂ r₂ β))
        Filter.atTop (nhds 0) := by
    rw [htag_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcausal
  exact ⟨hcausal, htag⟩

theorem crossAncestry_wakefield_pip_tendsto_one {r₁ r₂ β W : ℝ} (N₁ : ℝ)
    (hr₁ : r₁ ^ 2 = 1) (hβ : β ≠ 0) (hr₂ : |r₂| < 1) (hW : 0 < W) :
    Filter.Tendsto
      (fun N₂ : ℝ =>
        twoVariantPipCausal (jointWakefieldLogABF W N₁ 1 N₂ 1 β)
          (jointWakefieldLogABF W N₁ r₁ N₂ r₂ β))
      Filter.atTop (nhds 1) := by
  have hr₂_sq : r₂ ^ 2 < 1 := by nlinarith [abs_lt.mp hr₂]
  have h1r₂ : 0 < 1 - r₂ ^ 2 := sub_pos.mpr hr₂_sq
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hW_rat : 0 < W / (1 + W) := div_pos hW (by linarith)
  set c : ℝ := (1 / 2 : ℝ) * (W / (1 + W)) * (1 - r₂ ^ 2) * β ^ 2
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hfun :
      (fun N₂ : ℝ =>
          twoVariantPipCausal (jointWakefieldLogABF W N₁ 1 N₂ 1 β)
            (jointWakefieldLogABF W N₁ r₁ N₂ r₂ β)) =
        (fun N₂ : ℝ => 1 / (1 + Real.exp (-(c * N₂)))) := by
    funext N₂
    rw [twoVariantPipCausal_eq_logistic, jointWakefieldLogABF_gap_eq, hr₁]
    have harg :
        (1 / 2 : ℝ) * (W / (1 + W)) * (N₁ * (1 - 1) + N₂ * (1 - r₂ ^ 2)) * β ^ 2 = c * N₂ := by
      dsimp only [c]
      ring
    rw [harg]
  rw [hfun]
  exact tendsto_logistic_atTop_one hc

end Wall9_GWAS_FineMapping

section Wall10_ABBA_BABA

noncomputable def pattersonD (abba baba : ℝ) : ℝ :=
  (abba - baba) / (abba + baba)

def introgExcess (pILS f : ℝ) : ℝ :=
  f * (1 - pILS)

def introgAbba (pILS f : ℝ) : ℝ :=
  (1 - f) * pILS + introgExcess pILS f

def introgBaba (pILS f : ℝ) : ℝ :=
  (1 - f) * pILS

noncomputable def introgD (pILS f : ℝ) : ℝ :=
  pattersonD (introgAbba pILS f) (introgBaba pILS f)

noncomputable def meanTractLength (r t : ℝ) : ℝ :=
  1 / (r * t)

def introgT23 (f tAdmix tSplit τAnc : ℝ) : ℝ :=
  (1 - f) * (tSplit + τAnc) + f * (tAdmix + τAnc)

def baselineT13 (tSplit τAnc : ℝ) : ℝ :=
  tSplit + τAnc

def ancStructAbba (pILS q ΔAnc : ℝ) : ℝ :=
  pILS + q * ΔAnc

def ancStructBaba (pILS : ℝ) : ℝ :=
  pILS

noncomputable def ancStructD (pILS q ΔAnc : ℝ) : ℝ :=
  pattersonD (ancStructAbba pILS q ΔAnc) (ancStructBaba pILS)

def ancStructT23 (tSplit τAnc : ℝ) : ℝ :=
  tSplit + τAnc

noncomputable def introgChannel (pILS r f tAdmix tSplit τAnc : ℝ) : ℝ × ℝ × ℝ :=
  (introgD pILS f, meanTractLength r tAdmix, introgT23 f tAdmix tSplit τAnc)

noncomputable def ancStructChannel (pILS r q ΔAnc tCoal tSplit τAnc : ℝ) : ℝ × ℝ × ℝ :=
  (ancStructD pILS q ΔAnc, meanTractLength r tCoal, ancStructT23 tSplit τAnc)

noncomputable def recoverAdmixTime (r L : ℝ) : ℝ :=
  1 / (r * L)

noncomputable def recoverAdmixFrac (tSplit T13 T23 tAdmix : ℝ) : ℝ :=
  (T13 - T23) / (tSplit - tAdmix)

theorem introgAbba_sub_introgBaba (pILS f : ℝ) :
    introgAbba pILS f - introgBaba pILS f = f * (1 - pILS) := by
  unfold introgAbba introgBaba introgExcess
  ring

theorem introgD_eq (pILS f : ℝ) :
    introgD pILS f =
      (f * (1 - pILS)) / (2 * (1 - f) * pILS + f * (1 - pILS)) := by
  unfold introgD pattersonD introgAbba introgBaba introgExcess
  congr 1 <;> ring

theorem introgD_at_one {pILS : ℝ} (hp : pILS < 1) :
    introgD pILS 1 = 1 := by
  rw [introgD_eq]
  have h1p : 1 - pILS ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  simp [h1p]

theorem ancStructD_eq (pILS q ΔAnc : ℝ) :
    ancStructD pILS q ΔAnc = (q * ΔAnc) / (2 * pILS + q * ΔAnc) := by
  unfold ancStructD pattersonD ancStructAbba ancStructBaba
  congr 1 <;> ring

theorem introgT23_eq (f tAdmix tSplit τAnc : ℝ) :
    introgT23 f tAdmix tSplit τAnc =
      baselineT13 tSplit τAnc - f * (tSplit - tAdmix) := by
  unfold introgT23 baselineT13
  ring

theorem introgD_pos_and_lt_one {pILS f : ℝ}
    (hp0 : 0 < pILS) (hp1 : pILS < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    0 < introgD pILS f ∧ introgD pILS f < 1 := by
  rw [introgD_eq]
  have he : 0 < f * (1 - pILS) := mul_pos hf0 (sub_pos.mpr hp1)
  have hb : 0 < 2 * (1 - f) * pILS := by
    have h1f : 0 < 1 - f := sub_pos.mpr hf1
    positivity
  have hden : 0 < 2 * (1 - f) * pILS + f * (1 - pILS) := by linarith
  refine ⟨div_pos he hden, (div_lt_one hden).mpr (by linarith)⟩

theorem abba_baba_introgression_vs_ancestral_structure_collision
    {pILS f q : ℝ}
    (hp0 : 0 < pILS) (hp1 : pILS < 1) (hf0 : 0 < f) (hf1 : f < 1) (hq : 0 < q) :
    ∃ ΔAnc : ℝ, 0 < ΔAnc ∧
      ancStructD pILS q ΔAnc = introgD pILS f ∧
      0 < introgD pILS f := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  have h1p : 0 < 1 - pILS := sub_pos.mpr hp1
  refine ⟨f * (1 - pILS) / (q * (1 - f)),
    div_pos (mul_pos hf0 h1p) (mul_pos hq h1f), ?_,
    (introgD_pos_and_lt_one hp0 hp1 hf0 hf1).1⟩
  rw [ancStructD_eq, introgD_eq]
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1f0 : 1 - f ≠ 0 := ne_of_gt h1f
  have hden1 : 2 * pILS + q * (f * (1 - pILS) / (q * (1 - f))) ≠ 0 := by positivity
  have hden2 : 2 * (1 - f) * pILS + f * (1 - pILS) ≠ 0 := by positivity
  field_simp [hq0, h1f0, hden1, hden2]

theorem tract_length_and_t23_breaks_abba_baba_ambiguity
    {pILS r f tAdmix tSplit τAnc q ΔAnc tCoal : ℝ}
    (hp0 : 0 < pILS) (hr : 0 < r) (hf : 0 < f) (htAdmix : 0 < tAdmix)
    (ht : tAdmix < tSplit) (hτ : 0 ≤ τAnc) (htCoal : tSplit < tCoal) :
    (meanTractLength r tCoal < meanTractLength r tSplit ∧
      meanTractLength r tSplit < meanTractLength r tAdmix) ∧
    (introgT23 f tAdmix tSplit τAnc < baselineT13 tSplit τAnc ∧
      baselineT13 tSplit τAnc = ancStructT23 tSplit τAnc) ∧
    introgChannel pILS r f tAdmix tSplit τAnc ≠
      ancStructChannel pILS r q ΔAnc tCoal tSplit τAnc ∧
    (recoverAdmixTime r (meanTractLength r tAdmix) = tAdmix ∧
      recoverAdmixFrac tSplit (baselineT13 tSplit τAnc)
        (introgT23 f tAdmix tSplit τAnc) tAdmix = f) := by
  have _ : 0 < pILS + τAnc := by linarith
  have hL1 : meanTractLength r tCoal < meanTractLength r tSplit := by
    unfold meanTractLength
    exact one_div_lt_one_div_of_lt (mul_pos hr (lt_trans htAdmix ht))
      (mul_lt_mul_of_pos_left htCoal hr)
  have hL2 : meanTractLength r tSplit < meanTractLength r tAdmix := by
    unfold meanTractLength
    exact one_div_lt_one_div_of_lt (mul_pos hr htAdmix)
      (mul_lt_mul_of_pos_left ht hr)
  have hT1 : introgT23 f tAdmix tSplit τAnc < baselineT13 tSplit τAnc := by
    rw [introgT23_eq]
    have he : 0 < f * (tSplit - tAdmix) := mul_pos hf (sub_pos.mpr ht)
    linarith
  have hT2 : baselineT13 tSplit τAnc = ancStructT23 tSplit τAnc := rfl
  have hNe : introgChannel pILS r f tAdmix tSplit τAnc ≠
      ancStructChannel pILS r q ΔAnc tCoal tSplit τAnc := by
    intro hEq
    have hL := congrArg (fun x => x.2.1) hEq
    dsimp [introgChannel, ancStructChannel] at hL
    linarith
  have hRecT : recoverAdmixTime r (meanTractLength r tAdmix) = tAdmix := by
    unfold recoverAdmixTime meanTractLength
    have hr0 : r ≠ 0 := ne_of_gt hr
    have ht0 : tAdmix ≠ 0 := ne_of_gt htAdmix
    field_simp
  have hRecF : recoverAdmixFrac tSplit (baselineT13 tSplit τAnc)
      (introgT23 f tAdmix tSplit τAnc) tAdmix = f := by
    unfold recoverAdmixFrac
    rw [introgT23_eq]
    have hsub : tSplit - tAdmix ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    field_simp
    ring
  exact ⟨⟨hL1, hL2⟩, ⟨hT1, hT2⟩, hNe, ⟨hRecT, hRecF⟩⟩

end Wall10_ABBA_BABA

section MasterRationalWitness

theorem witness_all_breakable_walls_shattered_rat :
    ((2 : ℚ) + 1 / (2 * (1 / 4 : ℚ)) = 4 ∧
      (2 : ℚ) < 4 ∧
      (1 : ℚ) / (2 * (4 - 2)) = 1 / 4 ∧
      ((4 : ℚ) - 2) / 4 = 1 / 2) ∧
    ((1 : ℚ) * (1 / 2) * 1 * 1 = 1 / 2 ∧
      (1 : ℚ) * 1 * (1 / 2) * 1 = 1 / 2 ∧
      (1 : ℚ) * 1 * 1 * (1 - 1 / 2) = 1 / 2 ∧
      (1 / 2 : ℚ) < 3 / 4 ∧
      (1 / 10 : ℚ) + (1 - 1 / 10) * (1 / 2) ^ 2 = 13 / 40 ∧
      (1 / 10 : ℚ) < 13 / 40) ∧
    (((1 : ℚ) * 3 + 2 * 3) / (1 ^ 2 + 2 ^ 2) = 9 / 5 ∧
      (9 / 5 : ℚ) ≠ 0 ∧
      (((1 : ℚ) - 3 / 2) * (3 - 3) + (2 - 3 / 2) * (3 - 3)) /
        (((1 : ℚ) - 3 / 2) ^ 2 + (2 - 3 / 2) ^ 2) = 0 ∧
      (3 : ℚ) - 0 * (3 / 2) = 3 ∧
      (((1 : ℚ) - 3 / 2) * (5 - 6) + (2 - 3 / 2) * (7 - 6)) /
        (((1 : ℚ) - 3 / 2) ^ 2 + (2 - 3 / 2) ^ 2) = 2 ∧
      (6 : ℚ) - 2 * (3 / 2) = 3) ∧
    ((1 / 2 : ℚ) * 100 * (1 / 5) ^ 2 * (1 - 1 ^ 2) = 0 ∧
      (1 : ℚ) / (1 + 1) = 1 / 2 ∧
      (1 / 2 : ℚ) * 100 * (1 / 5) ^ 2 * (1 - (1 / 2) ^ 2) = 3 / 2 ∧
      (0 : ℚ) < 3 / 2 ∧
      (1 / 2 : ℚ) * (1 / 2) * 100 * (1 / 5) ^ 2 * (1 - (1 / 2) ^ 2) = 3 / 4 ∧
      (0 : ℚ) < 3 / 4) ∧
    (((1 - (1 / 3 : ℚ)) * (1 / 4) + (1 / 3) * (1 - 1 / 4) - (1 - 1 / 3) * (1 / 4) =
        (1 / 3) * (1 - 1 / 4)) ∧
      (((1 / 3 : ℚ) * (1 - 1 / 4)) / (2 * (1 - 1 / 3) * (1 / 4) + (1 / 3) * (1 - 1 / 4)) =
        3 / 7) ∧
      (((1 / 2 : ℚ) * (3 / 4)) / (2 * (1 / 4) + (1 / 2) * (3 / 4)) = 3 / 7) ∧
      (1 : ℚ) / ((1 / 10) * 1) = 10 ∧
      (1 : ℚ) / ((1 / 10) * 3) = 10 / 3 ∧
      (1 : ℚ) / ((1 / 10) * 5) = 2 ∧
      (2 : ℚ) < 10 / 3 ∧
      (10 / 3 : ℚ) < 10 ∧
      (1 - (1 / 3 : ℚ)) * (3 + 1) + (1 / 3) * (1 + 1) = 10 / 3 ∧
      (3 : ℚ) + 1 = 4 ∧
      (10 / 3 : ℚ) < 4 ∧
      (1 : ℚ) / ((1 / 10) * 10) = 1 ∧
      ((4 : ℚ) - 10 / 3) / (3 - 1) = 1 / 3) := by
  decide +kernel

end MasterRationalWitness

end Rhone.Statistics.Identifiability.Resolution
