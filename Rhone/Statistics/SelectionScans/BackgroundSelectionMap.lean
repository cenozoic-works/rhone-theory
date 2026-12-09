/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Basic
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.CompositeNullBetting

/-!
# Background selection B-map and recombination-strata betting e-process

Source: charlesworth1993; nordborg1996_bgs; mcvicker2009_bmap. -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.SelectionScans.BackgroundSelection

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section BMapDefinitionsAndClosedForm

noncomputable def bMapDiscrete {K : ℕ} (u t r : Fin K → ℝ) : ℝ :=
  Real.exp (-∑ k : Fin K, u k * t k / (t k + r k) ^ 2)

noncomputable def bMapSegment (u t d L : ℝ) : ℝ :=
  Real.exp (-u * ∫ y in Set.Icc d (d + L), t / (t + y) ^ 2)

theorem exonIntegral_interval_eq {t d L : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    ∫ y in d..(d + L), t / (t + y) ^ 2 = t * L / ((t + d) * (t + d + L)) := by
  have hle : d ≤ d + L := by linarith
  have hpos_mem : ∀ y ∈ Set.uIcc d (d + L), 0 < t + y := by
    intro y hy
    rw [Set.uIcc_of_le hle] at hy
    linarith [hy.1]
  have hderiv : ∀ y ∈ Set.uIcc d (d + L),
      HasDerivAt (fun x : ℝ => -t / (t + x)) (t / (t + y) ^ 2) y := by
    intro y hy
    have hne : t + y ≠ 0 := (hpos_mem y hy).ne'
    have h1 : HasDerivAt (fun x : ℝ => t + x) 1 y := (hasDerivAt_id y).const_add t
    have hdiv := (hasDerivAt_const y (-t)).div h1 hne
    have heq : (0 * (t + y) - -t * 1) / (t + y) ^ 2 = t / (t + y) ^ 2 := by ring
    rwa [heq] at hdiv
  have hcont : ContinuousOn (fun y : ℝ => t / (t + y) ^ 2) (Set.uIcc d (d + L)) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuousOn_const.add continuousOn_id).pow 2
    · intro y hy
      exact pow_ne_zero 2 (hpos_mem y hy).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have htd : t + d ≠ 0 := by linarith
  have htdL : t + (d + L) ≠ 0 := by linarith
  have htdL' : t + d + L ≠ 0 := by linarith
  field_simp [htd, htdL, htdL']
  ring

theorem exonIntegral_Icc_eq {t d L : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    ∫ y in Set.Icc d (d + L), t / (t + y) ^ 2 = t * L / ((t + d) * (t + d + L)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact exonIntegral_interval_eq ht hd hL

theorem bMapSegment_closedForm {u t d L : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    bMapSegment u t d L = Real.exp (-u * t * L / ((t + d) * (t + d + L))) := by
  unfold bMapSegment
  rw [exonIntegral_Icc_eq ht hd hL]
  congr 1
  ring

theorem bMapSegment_pos (u t d L : ℝ) : 0 < bMapSegment u t d L :=
  Real.exp_pos _

theorem bMapSegment_strictMono_d {u t d₁ d₂ L : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hL : 0 < L) (hd₁ : 0 ≤ d₁) (hlt : d₁ < d₂) :
    bMapSegment u t d₁ L < bMapSegment u t d₂ L := by
  have hd₂ : 0 ≤ d₂ := by linarith
  rw [bMapSegment_closedForm ht hd₁ hL.le, bMapSegment_closedForm ht hd₂ hL.le, Real.exp_lt_exp]
  simp only [neg_mul, neg_div, neg_lt_neg_iff]
  have hnum : 0 < u * t * L := mul_pos (mul_pos hu ht) hL
  have hden1 : 0 < (t + d₁) * (t + d₁ + L) := mul_pos (by linarith) (by linarith)
  have hden_lt : (t + d₁) * (t + d₁ + L) < (t + d₂) * (t + d₂ + L) := by nlinarith
  exact div_lt_div_of_pos_left hnum hden1 hden_lt

theorem bMapDiscrete_pos {K : ℕ} (u t r : Fin K → ℝ) : 0 < bMapDiscrete u t r :=
  Real.exp_pos _

theorem bMapDiscrete_le_one {K : ℕ} {u t r : Fin K → ℝ}
    (hu : ∀ k, 0 ≤ u k) (ht : ∀ k, 0 ≤ t k) :
    bMapDiscrete u t r ≤ 1 := by
  unfold bMapDiscrete
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg (hu k) (ht k)) (sq_nonneg _)

theorem bMapDiscrete_strictAnti_u {K : ℕ} {u₁ u₂ t r : Fin K → ℝ}
    (hu : ∀ k, u₁ k ≤ u₂ k) (ht : ∀ k, 0 ≤ t k)
    {k₀ : Fin K} (hu₀ : u₁ k₀ < u₂ k₀) (ht₀ : 0 < t k₀) (hr₀ : 0 ≤ r k₀) :
    bMapDiscrete u₂ t r < bMapDiscrete u₁ t r := by
  unfold bMapDiscrete
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · intro k _
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hu k) (ht k)) (sq_nonneg _)
  · have hden : 0 < (t k₀ + r k₀) ^ 2 := sq_pos_of_pos (by linarith)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hu₀ ht₀) hden

theorem bMapDiscrete_strictMono_r {K : ℕ} {u t r₁ r₂ : Fin K → ℝ}
    (hr : ∀ k, r₁ k ≤ r₂ k) (hu : ∀ k, 0 ≤ u k) (ht : ∀ k, 0 ≤ t k) (hr₁ : ∀ k, 0 ≤ r₁ k)
    {k₀ : Fin K} (hr₀ : r₁ k₀ < r₂ k₀) (hu₀ : 0 < u k₀) (ht₀ : 0 < t k₀) :
    bMapDiscrete u t r₁ < bMapDiscrete u t r₂ := by
  unfold bMapDiscrete
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · intro k _
    rcases (ht k).eq_or_lt with htk0 | htk_pos
    · simp [← htk0]
    · have h1 : 0 < t k + r₁ k := by linarith [hr₁ k]
      have hsq : (t k + r₁ k) ^ 2 ≤ (t k + r₂ k) ^ 2 := by nlinarith [hr k]
      exact div_le_div_of_nonneg_left (mul_nonneg (hu k) htk_pos.le) (sq_pos_of_pos h1) hsq
  · have h1 : 0 < t k₀ + r₁ k₀ := by linarith [hr₁ k₀]
    have hsq : (t k₀ + r₁ k₀) ^ 2 < (t k₀ + r₂ k₀) ^ 2 := by nlinarith [hr₀]
    exact div_lt_div_of_pos_left (mul_pos hu₀ ht₀) (sq_pos_of_pos h1) hsq

end BMapDefinitionsAndClosedForm

section LimitingRegimesAndIntermediateSelection

theorem bMapDiscrete_zero_recomb {K : ℕ} {u t r : Fin K → ℝ}
    (hr : ∀ k, r k = 0) (ht : ∀ k, t k ≠ 0) :
    bMapDiscrete u t r = Real.exp (-∑ k : Fin K, u k / t k) := by
  unfold bMapDiscrete
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hr k, add_zero]
  have htk := ht k
  field_simp [htk]

theorem bMapDiscrete_free_recomb_tendsto {K : ℕ} (u t r : Fin K → ℝ) :
    Tendsto (fun R : ℝ => bMapDiscrete u t (fun k => r k + R)) atTop (nhds 1) := by
  have hterm : ∀ k : Fin K,
      Tendsto (fun R : ℝ => u k * t k / (t k + (r k + R)) ^ 2) atTop (nhds 0) := by
    intro k
    have hlin : Tendsto (fun R : ℝ => t k + (r k + R)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (t k)
        (tendsto_atTop_add_const_left atTop (r k) tendsto_id)
    have hsq : Tendsto (fun R : ℝ => (t k + (r k + R)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact tendsto_const_nhds.div_atTop hsq
  have hsum : Tendsto (fun R : ℝ => ∑ k : Fin K, u k * t k / (t k + (r k + R)) ^ 2)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ => hterm k
  have hneg : Tendsto (fun R : ℝ => -∑ k : Fin K, u k * t k / (t k + (r k + R)) ^ 2)
      atTop (nhds 0) := by
    simpa using hsum.neg
  simpa [bMapDiscrete, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg

noncomputable def bgsKernel (t r : ℝ) : ℝ :=
  t / (t + r) ^ 2

theorem bgsKernel_le_max {t r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    bgsKernel t r ≤ 1 / (4 * r) := by
  unfold bgsKernel
  have hpos : 0 < t + r := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)]
  nlinarith [sq_nonneg (t - r)]

theorem bgsKernel_lt_max_of_ne {t r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hne : t ≠ r) :
    bgsKernel t r < 1 / (4 * r) := by
  unfold bgsKernel
  have hpos : 0 < t + r := by linarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos hpos) (by positivity)]
  have hsq : 0 < (t - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

theorem bgsKernel_at_r {r : ℝ} (hr : 0 < r) : bgsKernel r r = 1 / (4 * r) := by
  unfold bgsKernel
  field_simp [hr.ne']
  ring

theorem bgs_strongest_at_t_eq_r {u t r : ℝ} (hu : 0 < u) (hr : 0 < r) (ht : 0 ≤ t) :
    Real.exp (-u / (4 * r)) ≤ Real.exp (-u * bgsKernel t r) ∧
    (t ≠ r → Real.exp (-u / (4 * r)) < Real.exp (-u * bgsKernel t r)) := by
  constructor
  · rw [Real.exp_le_exp, neg_div, neg_mul, neg_le_neg_iff]
    have hle := bgsKernel_le_max hr ht
    have hmul : u * bgsKernel t r ≤ u * (1 / (4 * r)) := mul_le_mul_of_nonneg_left hle hu.le
    rwa [mul_one_div] at hmul
  · intro hne
    rw [Real.exp_lt_exp, neg_div, neg_mul, neg_lt_neg_iff]
    have hlt := bgsKernel_lt_max_of_ne hr ht hne
    have hmul : u * bgsKernel t r < u * (1 / (4 * r)) := mul_lt_mul_of_pos_left hlt hu
    rwa [mul_one_div] at hmul

end LimitingRegimesAndIntermediateSelection

section UnstratifiedOverdispersion

def pooledMeanB {K : ℕ} (w B : Fin K → ℝ) : ℝ :=
  ∑ k, w k * B k

def pooledPairTimeSecondMoment {K : ℕ} (w B : Fin K → ℝ) : ℝ :=
  2 * ∑ k, w k * (B k) ^ 2

def pooledPairTimeVar {K : ℕ} (w B : Fin K → ℝ) : ℝ :=
  pooledPairTimeSecondMoment w B - (pooledMeanB w B) ^ 2

theorem pooledPairTimeVar_eq {K : ℕ} {w B : Fin K → ℝ} (hw1 : ∑ k, w k = 1) :
    pooledPairTimeVar w B =
      (pooledMeanB w B) ^ 2 + 2 * ∑ k, w k * (B k - pooledMeanB w B) ^ 2 := by
  let μ := pooledMeanB w B
  have hsum_expand :
      ∑ k : Fin K, w k * (B k - μ) ^ 2 = (∑ k : Fin K, w k * (B k) ^ 2) - μ ^ 2 := by
    have hrew :
        ∑ k : Fin K, w k * (B k - μ) ^ 2 =
        (∑ k : Fin K, w k * (B k) ^ 2) - 2 * μ * (∑ k : Fin K, w k * B k) +
          μ ^ 2 * (∑ k : Fin K, w k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hrew, hw1]
    have hμ : ∑ k : Fin K, w k * B k = μ := rfl
    rw [hμ]
    ring
  unfold pooledPairTimeVar pooledPairTimeSecondMoment
  change 2 * ∑ k : Fin K, w k * (B k) ^ 2 - μ ^ 2 =
    μ ^ 2 + 2 * ∑ k : Fin K, w k * (B k - μ) ^ 2
  rw [hsum_expand]
  ring

theorem unstratified_bMap_overdispersion {K : ℕ} {w B : Fin K → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    (pooledMeanB w B) ^ 2 ≤ pooledPairTimeVar w B ∧
    ((∃ k₁ k₂ : Fin K, 0 < w k₁ ∧ 0 < w k₂ ∧ B k₁ ≠ B k₂) →
      (pooledMeanB w B) ^ 2 < pooledPairTimeVar w B) := by
  rw [pooledPairTimeVar_eq hw1]
  have hnonneg : ∀ k : Fin K, 0 ≤ w k * (B k - pooledMeanB w B) ^ 2 :=
    fun k => mul_nonneg (hw0 k) (sq_nonneg _)
  constructor
  · have hsum : 0 ≤ ∑ k : Fin K, w k * (B k - pooledMeanB w B) ^ 2 :=
      Finset.sum_nonneg fun k _ => hnonneg k
    linarith
  · rintro ⟨k₁, k₂, hw₁, hw₂, hne⟩
    have hex : ∃ k₀ : Fin K, 0 < w k₀ * (B k₀ - pooledMeanB w B) ^ 2 := by
      by_cases h1 : B k₁ = pooledMeanB w B
      · have h2 : B k₂ ≠ pooledMeanB w B := fun h => hne (h1.trans h.symm)
        exact ⟨k₂, mul_pos hw₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))⟩
      · exact ⟨k₁, mul_pos hw₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))⟩
    obtain ⟨k₀, hk₀⟩ := hex
    have hle : w k₀ * (B k₀ - pooledMeanB w B) ^ 2 ≤
        ∑ k : Fin K, w k * (B k - pooledMeanB w B) ^ 2 :=
      Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ k₀)
    linarith

end UnstratifiedOverdispersion

section RecombinationStrataBetting

noncomputable def bgsStrataLaw (pHi pLo : ℝ)
    (hHi : 0 ≤ pHi ∧ pHi ≤ 1) (hLo : 0 ≤ pLo ∧ pLo ≤ 1) :
    Law (Bool × Bool) where
  mass wb := (if wb.1 then pHi else 1 - pHi) * (if wb.2 then pLo else 1 - pLo)
  nonneg wb := by
    rcases wb with ⟨h, l⟩
    refine mul_nonneg ?_ ?_
    · cases h <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    · cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

def bgsStrataScore : Bool × Bool → ℝ :=
  fun (h, l) => (if h then 1 else 0) - (if l then 1 else 0)

def bgsStrataScoreRat : Bool × Bool → ℚ :=
  fun (h, l) => (if h then 1 else 0) - (if l then 1 else 0)

private lemma bgsStrataScoreRat_cast (wb : Bool × Bool) :
    (bgsStrataScoreRat wb : ℝ) = bgsStrataScore wb := by
  rcases wb with ⟨h, l⟩
  cases h <;> cases l <;> simp [bgsStrataScoreRat, bgsStrataScore]

theorem abs_bgsStrataScore_le_one (wb : Bool × Bool) : |bgsStrataScore wb| ≤ 1 := by
  rcases wb with ⟨h, l⟩
  cases h <;> cases l <;> unfold bgsStrataScore <;> norm_num

theorem rejection_bgsStrataScore (pHi pLo : ℝ)
    (hHi : 0 ≤ pHi ∧ pHi ≤ 1) (hLo : 0 ≤ pLo ∧ pLo ≤ 1) :
    rejection (bgsStrataLaw pHi pLo hHi hLo) bgsStrataScore = pHi - pLo := by
  unfold rejection bgsStrataLaw bgsStrataScore
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

noncomputable def bgsStrataBettingProcess (lam : ℝ) (t : ℕ) (ω : ℕ → Bool × Bool) : ℝ :=
  bettingProcess bgsStrataScore lam t ω

noncomputable def bgsStrataBettingTestSupermartingale (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration (Bool × Bool))
      (iidStreamMeasure (bgsStrataLaw p p hp hp)) :=
  bettingProcess_testSupermartingale (bgsStrataLaw p p hp hp) bgsStrataScore lam
    (fun wb => one_add_mul_nonneg_of_abs_le_one hlam (abs_bgsStrataScore_le_one wb))
    (by rw [rejection_bgsStrataScore, sub_self, mul_zero])

noncomputable def bgsStrataBettingFiniteEValue (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid (bgsStrataLaw p p hp hp) L) :=
  bettingProcess_finiteEValue (bgsStrataLaw p p hp hp) bgsStrataScore lam L
    (fun wb => one_add_mul_nonneg_of_abs_le_one hlam (abs_bgsStrataScore_le_one wb))
    (by rw [rejection_bgsStrataScore, sub_self, mul_zero])

theorem bgsStrataBetting_composite_null_valid (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := bgsStrataLaw p p hp hp
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ bgsStrataBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool × Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ bgsStrataBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal bgsStrataScore lam L) = 1) := by
  intro Q
  let M := bgsStrataBettingTestSupermartingale p hp hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  refine bettingProcess_finite_expect_eq_one Q bgsStrataScore lam L ?_
  rw [rejection_bgsStrataScore, sub_self]

theorem bgsStrataBetting_pos_log_growth {pHi pLo : ℝ}
    (hHi : 0 ≤ pHi ∧ pHi ≤ 1) (hLo : 0 ≤ pLo ∧ pLo ≤ 1) (hlt : pLo < pHi) :
    let Q := bgsStrataLaw pHi pLo hHi hLo
    let lam := (pHi - pLo) / 2
    0 < lam ∧ |lam| ≤ 1 ∧
    (∀ wb, 0 < 1 + lam * bgsStrataScore wb) ∧
    0 < (pHi - pLo) ^ 2 / 4 ∧
    (pHi - pLo) ^ 2 / 4 ≤ rejection Q (fun wb => Real.log (1 + lam * bgsStrataScore wb)) ∧
    ∀ L : ℕ, (L : ℝ) * ((pHi - pLo) ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal bgsStrataScore lam L ω)) := by
  intro Q lam
  have hμ : rejection Q bgsStrataScore = pHi - pLo := rejection_bgsStrataScore pHi pLo hHi hLo
  have hμ_pos : 0 < rejection Q bgsStrataScore := by
    rw [hμ]
    linarith
  have hkelly := bettingProcess_kelly_log_growth Q abs_bgsStrataScore_le_one hμ_pos.ne'
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    linarith
  have hlam_abs : |lam| ≤ 1 := by
    have hμ_abs : |pHi - pLo| ≤ 1 := by
      rw [← hμ]
      exact abs_rejection_le_one Q abs_bgsStrataScore_le_one
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [hμ] at hkelly
  exact ⟨hlam_pos, hlam_abs, fun wb => (hkelly.1 wb).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def evalBgsStrataBettingRat (lam : ℚ) (xs : List (Bool × Bool)) : RatInterval :=
  RatInterval.prodList (xs.map fun wb => RatInterval.point (1 + lam * bgsStrataScoreRat wb))

theorem evalBgsStrataBettingRat_mem {L : ℕ} (lam : ℚ) (ω : Fin L → Bool × Bool) :
    (evalBgsStrataBettingRat lam (List.ofFn ω)).containsReal
      (bettingFiniteVal bgsStrataScore (lam : ℝ) L ω) := by
  unfold evalBgsStrataBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  refine RatInterval.prodList_ofFn_mem
    (fun t => RatInterval.point (1 + lam * bgsStrataScoreRat (ω t)))
    (fun t => 1 + (lam : ℝ) * bgsStrataScore (ω t)) fun t => ?_
  have h := RatInterval.point_mem (1 + lam * bgsStrataScoreRat (ω t))
  simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_one, bgsStrataScoreRat_cast] using h

theorem bgsStrataBetting_ball_confidence_set_sound {L : ℕ} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {lam : ℚ} (hlam : |(lam : ℝ)| ≤ 1) (P : Law (Fin L → Bool × Bool))
    {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid (bgsStrataLaw p p hp hp) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun ω =>
        decideConfidenceSetMembershipRat α δ (evalBgsStrataBettingRat lam (List.ofFn ω)) = true) ∧
    probability P (fun ω =>
      decideConfidenceSetRejectionRat α δ (evalBgsStrataBettingRat lam (List.ofFn ω)) = true) ≤
      (α : ℝ) := by
  let E := bgsStrataBettingFiniteEValue p hp hlam L
  exact computable_ball_confidence_set_sound (Θ := Unit)
    (fun _ => E.val)
    (fun _ ω => evalBgsStrataBettingRat lam (List.ofFn ω))
    P (iid (bgsStrataLaw p p hp hp) L) (θ := ())
    (fun ω => evalBgsStrataBettingRat_mem lam ω)
    E.nonneg E.expect_le_one hα hTV

noncomputable def bgsHetProb (θ B : ℝ) : ℝ :=
  θ * B / (1 + θ * B)

theorem bgsHetProb_mem_unit {θ B : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B) :
    0 ≤ bgsHetProb θ B ∧ bgsHetProb θ B ≤ 1 := by
  unfold bgsHetProb
  have hprod : 0 ≤ θ * B := mul_nonneg hθ hB
  have hden : 0 < 1 + θ * B := by linarith
  exact ⟨div_nonneg hprod hden.le, (div_le_one hden).mpr (by linarith)⟩

theorem bgsHetProb_strictMono_B {θ B₁ B₂ : ℝ} (hθ : 0 < θ) (hB₁ : 0 ≤ B₁) (hlt : B₁ < B₂) :
    bgsHetProb θ B₁ < bgsHetProb θ B₂ := by
  unfold bgsHetProb
  have h1 : 0 < 1 + θ * B₁ := by nlinarith
  have h2 : 0 < 1 + θ * B₂ := by nlinarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

noncomputable def bgsMapStrataLaw {K : ℕ} (θ : ℝ) (hθ : 0 ≤ θ) (u t rHi rLo : Fin K → ℝ) :
    Law (Bool × Bool) :=
  bgsStrataLaw (bgsHetProb θ (bMapDiscrete u t rHi)) (bgsHetProb θ (bMapDiscrete u t rLo))
    (bgsHetProb_mem_unit hθ (bMapDiscrete_pos u t rHi).le)
    (bgsHetProb_mem_unit hθ (bMapDiscrete_pos u t rLo).le)

noncomputable def bgsSegmentStrataLaw (θ : ℝ) (hθ : 0 ≤ θ) (u t dHi dLo L : ℝ) :
    Law (Bool × Bool) :=
  bgsStrataLaw (bgsHetProb θ (bMapSegment u t dHi L)) (bgsHetProb θ (bMapSegment u t dLo L))
    (bgsHetProb_mem_unit hθ (bMapSegment_pos u t dHi L).le)
    (bgsHetProb_mem_unit hθ (bMapSegment_pos u t dLo L).le)

theorem bgsMapBetting_composite_null_valid {K : ℕ} (θ : ℝ) (hθ : 0 ≤ θ)
    (u t r : Fin K → ℝ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := bgsMapStrataLaw θ hθ u t r r
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ bgsStrataBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool × Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ bgsStrataBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal bgsStrataScore lam L) = 1) :=
  bgsStrataBetting_composite_null_valid (bgsHetProb θ (bMapDiscrete u t r))
    (bgsHetProb_mem_unit hθ (bMapDiscrete_pos u t r).le) hlam

theorem bgsSegmentBetting_composite_null_valid (θ : ℝ) (hθ : 0 ≤ θ)
    (u t d L : ℝ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := bgsSegmentStrataLaw θ hθ u t d d L
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ bgsStrataBettingProcess lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → Bool × Bool) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ bgsStrataBettingProcess lam (τ ω) ω} ≤ α) ∧
    (∀ M : ℕ, rejection (iid Q M) (bettingFiniteVal bgsStrataScore lam M) = 1) :=
  bgsStrataBetting_composite_null_valid (bgsHetProb θ (bMapSegment u t d L))
    (bgsHetProb_mem_unit hθ (bMapSegment_pos u t d L).le) hlam

theorem bgsMapBetting_pos_log_growth {K : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {u t rHi rLo : Fin K → ℝ}
    (hr : ∀ k, rLo k ≤ rHi k) (hu : ∀ k, 0 ≤ u k) (ht : ∀ k, 0 ≤ t k)
    (hrLo : ∀ k, 0 ≤ rLo k) {k₀ : Fin K} (hr₀ : rLo k₀ < rHi k₀)
    (hu₀ : 0 < u k₀) (ht₀ : 0 < t k₀) :
    let Q := bgsMapStrataLaw θ hθ.le u t rHi rLo
    let μ := bgsHetProb θ (bMapDiscrete u t rHi) - bgsHetProb θ (bMapDiscrete u t rLo)
    let lam := μ / 2
    0 < lam ∧ |lam| ≤ 1 ∧
    (∀ wb, 0 < 1 + lam * bgsStrataScore wb) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun wb => Real.log (1 + lam * bgsStrataScore wb)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal bgsStrataScore lam L ω)) := by
  have hB : bMapDiscrete u t rLo < bMapDiscrete u t rHi :=
    bMapDiscrete_strictMono_r hr hu ht hrLo hr₀ hu₀ ht₀
  have hp : bgsHetProb θ (bMapDiscrete u t rLo) < bgsHetProb θ (bMapDiscrete u t rHi) :=
    bgsHetProb_strictMono_B hθ (bMapDiscrete_pos u t rLo).le hB
  exact bgsStrataBetting_pos_log_growth
    (bgsHetProb_mem_unit hθ.le (bMapDiscrete_pos u t rHi).le)
    (bgsHetProb_mem_unit hθ.le (bMapDiscrete_pos u t rLo).le) hp

theorem bgsSegmentBetting_pos_log_growth {θ u t dHi dLo L : ℝ}
    (hθ : 0 < θ) (hu : 0 < u) (ht : 0 < t) (hL : 0 < L)
    (hdLo : 0 ≤ dLo) (hlt : dLo < dHi) :
    let Q := bgsSegmentStrataLaw θ hθ.le u t dHi dLo L
    let μ := bgsHetProb θ (bMapSegment u t dHi L) - bgsHetProb θ (bMapSegment u t dLo L)
    let lam := μ / 2
    0 < lam ∧ |lam| ≤ 1 ∧
    (∀ wb, 0 < 1 + lam * bgsStrataScore wb) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun wb => Real.log (1 + lam * bgsStrataScore wb)) ∧
    ∀ M : ℕ, (M : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q M) (fun ω => Real.log (bettingFiniteVal bgsStrataScore lam M ω)) := by
  have hB : bMapSegment u t dLo L < bMapSegment u t dHi L :=
    bMapSegment_strictMono_d hu ht hL hdLo hlt
  have hp : bgsHetProb θ (bMapSegment u t dLo L) < bgsHetProb θ (bMapSegment u t dHi L) :=
    bgsHetProb_strictMono_B hθ (bMapSegment_pos u t dLo L).le hB
  exact bgsStrataBetting_pos_log_growth
    (bgsHetProb_mem_unit hθ.le (bMapSegment_pos u t dHi L).le)
    (bgsHetProb_mem_unit hθ.le (bMapSegment_pos u t dLo L).le) hp

theorem bgsMapBetting_ball_confidence_set_sound {K L : ℕ} (θ : ℝ) (hθ : 0 ≤ θ)
    (u t r : Fin K → ℝ) {lam : ℚ} (hlam : |(lam : ℝ)| ≤ 1)
    (P : Law (Fin L → Bool × Bool)) {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid (bgsMapStrataLaw θ hθ u t r r) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun ω =>
        decideConfidenceSetMembershipRat α δ
          (evalBgsStrataBettingRat lam (List.ofFn ω)) = true) ∧
    probability P (fun ω =>
      decideConfidenceSetRejectionRat α δ
        (evalBgsStrataBettingRat lam (List.ofFn ω)) = true) ≤
      (α : ℝ) :=
  bgsStrataBetting_ball_confidence_set_sound (bgsHetProb θ (bMapDiscrete u t r))
    (bgsHetProb_mem_unit hθ (bMapDiscrete_pos u t r).le) hlam P hα hTV

theorem witness_bgsStrata_betting_rejects :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalBgsStrataBettingRat (1 / 2)
        [(true, false), (true, true), (true, false), (false, false), (true, false),
         (false, true), (true, false), (true, false), (true, false), (true, false),
         (true, false), (true, false), (true, false), (true, false), (true, false)]) = true := by
  decide +kernel

end RecombinationStrataBetting

end Rhone.Statistics.SelectionScans.BackgroundSelection
