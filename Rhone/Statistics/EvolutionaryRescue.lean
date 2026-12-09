/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure

/-! # Orr-Unckless evolutionary rescue probability and anytime-valid extinction-warning betting -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.EvolutionaryRescue

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section DeNovoRescueSupply

noncomputable def decliningPop (N0 d t : ℝ) : ℝ :=
  N0 * Real.exp (-d * t)

noncomputable def deNovoSupplyRate (N0 d Ub pest t : ℝ) : ℝ :=
  decliningPop N0 d t * Ub * pest

noncomputable def deNovoLambda (N0 d Ub pest : ℝ) : ℝ :=
  N0 * Ub * pest / d

noncomputable def standingLambda (N0 f0 pest : ℝ) : ℝ :=
  N0 * f0 * pest

theorem deNovo_rescue_supply_integrable (N0 Ub pest : ℝ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (deNovoSupplyRate N0 d Ub pest) (Set.Ioi (0 : ℝ)) volume := by
  have hfun : deNovoSupplyRate N0 d Ub pest = fun t => (N0 * Ub * pest) * Real.exp (-d * t) := by
    funext t
    unfold deNovoSupplyRate decliningPop
    ring
  rw [hfun]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).const_mul (N0 * Ub * pest)

theorem deNovo_rescue_supply_integral_eq (N0 Ub pest : ℝ) {d : ℝ} (hd : 0 < d) :
    ∫ t in Set.Ioi (0 : ℝ), N0 * Real.exp (-d * t) * Ub * pest = N0 * Ub * pest / d := by
  have hfun : (fun t : ℝ => N0 * Real.exp (-d * t) * Ub * pest) =
      fun t => (N0 * Ub * pest) * Real.exp (-d * t) := by
    funext t
    ring
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hd) 0]
  have hd_ne : d ≠ 0 := hd.ne'
  simp only [mul_zero, Real.exp_zero]
  field_simp [hd_ne]

theorem deNovo_rescue_supply_finite_horizon (N0 Ub pest : ℝ) {d T : ℝ} (hd : 0 < d)
    (_hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, N0 * Real.exp (-d * t) * Ub * pest =
      (N0 * Ub * pest / d) * (1 - Real.exp (-d * T)) := by
  have hd_ne : d ≠ 0 := hd.ne'
  let F : ℝ → ℝ := fun t => -(N0 * Ub * pest / d) * Real.exp (-d * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (N0 * Real.exp (-d * t) * Ub * pest) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -d * s) (-d) t := by
      simpa using (hasDerivAt_id t).const_mul (-d)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-d * s)) (Real.exp (-d * t) * (-d)) t :=
      hlin.exp
    have hF := hexp.const_mul (-(N0 * Ub * pest / d))
    have hEq : -(N0 * Ub * pest / d) * (Real.exp (-d * t) * -d) =
        N0 * Real.exp (-d * t) * Ub * pest := by
      field_simp [hd_ne]
    rwa [hEq] at hF
  have hint : IntervalIntegrable (fun t : ℝ => N0 * Real.exp (-d * t) * Ub * pest) volume 0 T := by
    have hcont : Continuous (fun t : ℝ => N0 * Real.exp (-d * t) * Ub * pest) := by
      fun_prop
    exact hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero]
  ring

end DeNovoRescueSupply

section OrrUncklessRescue

noncomputable def totalRescueRate (d Ub pest f0 : ℝ) : ℝ :=
  f0 * pest + Ub * pest / d

noncomputable def rescueProb (N0 d Ub pest f0 : ℝ) : ℝ :=
  1 - Real.exp (-N0 * (f0 * pest + Ub * pest / d))

noncomputable def standingRescueProb (N0 f0 pest : ℝ) : ℝ :=
  1 - Real.exp (-N0 * (f0 * pest))

noncomputable def deNovoRescueProb (N0 d Ub pest : ℝ) : ℝ :=
  1 - Real.exp (-N0 * (Ub * pest / d))

private lemma totalRescueRate_pos {d Ub pest f0 : ℝ} (hd : 0 < d) (hUb : 0 ≤ Ub)
    (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    0 < f0 * pest + Ub * pest / d := by
  rcases hsrc with hf0_pos | hUb_pos
  · have h1 : 0 < f0 * pest := mul_pos hf0_pos hpest
    have h2 : 0 ≤ Ub * pest / d := by positivity
    linarith
  · have h1 : 0 ≤ f0 * pest := by positivity
    have h2 : 0 < Ub * pest / d := by positivity
    linarith

theorem extinctionProb_factorizes (N0 d Ub pest f0 : ℝ) :
    1 - rescueProb N0 d Ub pest f0 =
      (1 - standingRescueProb N0 f0 pest) * (1 - deNovoRescueProb N0 d Ub pest) := by
  unfold rescueProb standingRescueProb deNovoRescueProb
  simp only [sub_sub_cancel]
  rw [← Real.exp_add]
  congr 1
  ring

theorem rescueProb_nonneg {N0 d Ub pest f0 : ℝ} (hN0 : 0 ≤ N0) (hd : 0 < d)
    (hUb : 0 ≤ Ub) (hpest : 0 ≤ pest) (hf0 : 0 ≤ f0) :
    0 ≤ rescueProb N0 d Ub pest f0 := by
  unfold rescueProb
  have hlam : 0 ≤ N0 * (f0 * pest + Ub * pest / d) := by positivity
  have hexp : Real.exp (-N0 * (f0 * pest + Ub * pest / d)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  linarith

theorem rescueProb_lt_one (N0 d Ub pest f0 : ℝ) :
    rescueProb N0 d Ub pest f0 < 1 := by
  unfold rescueProb
  linarith [Real.exp_pos (-N0 * (f0 * pest + Ub * pest / d))]

theorem rescueProb_bounds {N0 d Ub pest f0 : ℝ} (hN0 : 0 ≤ N0) (hd : 0 < d)
    (hUb : 0 ≤ Ub) (hpest : 0 ≤ pest) (hf0 : 0 ≤ f0) :
    0 ≤ rescueProb N0 d Ub pest f0 ∧ rescueProb N0 d Ub pest f0 < 1 :=
  ⟨rescueProb_nonneg hN0 hd hUb hpest hf0, rescueProb_lt_one N0 d Ub pest f0⟩

theorem rescueProb_pos {N0 d Ub pest f0 : ℝ} (hN0 : 0 < N0) (hd : 0 < d)
    (hUb : 0 ≤ Ub) (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    0 < rescueProb N0 d Ub pest f0 := by
  unfold rescueProb
  have hrate : 0 < f0 * pest + Ub * pest / d := totalRescueRate_pos hd hUb hpest hf0 hsrc
  have hneg : -N0 * (f0 * pest + Ub * pest / d) < 0 := by nlinarith
  have hexp : Real.exp (-N0 * (f0 * pest + Ub * pest / d)) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

theorem rescueProb_le_supply (N0 d Ub pest f0 : ℝ) :
    rescueProb N0 d Ub pest f0 ≤ N0 * (f0 * pest + Ub * pest / d) := by
  unfold rescueProb
  have h := Real.add_one_le_exp (-N0 * (f0 * pest + Ub * pest / d))
  linarith

theorem rescueProb_strictMono_N0 {N1 N2 d Ub pest f0 : ℝ} (hN : N1 < N2) (hd : 0 < d)
    (hUb : 0 ≤ Ub) (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    rescueProb N1 d Ub pest f0 < rescueProb N2 d Ub pest f0 := by
  unfold rescueProb
  have hrate : 0 < f0 * pest + Ub * pest / d := totalRescueRate_pos hd hUb hpest hf0 hsrc
  have hexp : Real.exp (-N2 * (f0 * pest + Ub * pest / d)) <
      Real.exp (-N1 * (f0 * pest + Ub * pest / d)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem rescueProb_strictMono_Ub {N0 d U1 U2 pest f0 : ℝ} (hN0 : 0 < N0) (hd : 0 < d)
    (hU : U1 < U2) (hpest : 0 < pest) :
    rescueProb N0 d U1 pest f0 < rescueProb N0 d U2 pest f0 := by
  unfold rescueProb
  have hdiv : U1 * pest / d < U2 * pest / d :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hU hpest) hd
  have hexp : Real.exp (-N0 * (f0 * pest + U2 * pest / d)) <
      Real.exp (-N0 * (f0 * pest + U1 * pest / d)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem rescueProb_strictMono_pest {N0 d Ub p1 p2 f0 : ℝ} (hN0 : 0 < N0) (hd : 0 < d)
    (hUb : 0 ≤ Ub) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) (hp : p1 < p2) :
    rescueProb N0 d Ub p1 f0 < rescueProb N0 d Ub p2 f0 := by
  unfold rescueProb
  have hcoeff : 0 < f0 + Ub / d := by
    rcases hsrc with hf0_pos | hUb_pos
    · have : 0 ≤ Ub / d := by positivity
      linarith
    · have : 0 < Ub / d := by positivity
      linarith
  have hrate : f0 * p1 + Ub * p1 / d < f0 * p2 + Ub * p2 / d := by
    have h1 : f0 * p1 + Ub * p1 / d = (f0 + Ub / d) * p1 := by ring
    have h2 : f0 * p2 + Ub * p2 / d = (f0 + Ub / d) * p2 := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hp hcoeff
  have hexp : Real.exp (-N0 * (f0 * p2 + Ub * p2 / d)) <
      Real.exp (-N0 * (f0 * p1 + Ub * p1 / d)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem rescueProb_strictMono_f0 {N0 d Ub pest f1 f2 : ℝ} (hN0 : 0 < N0)
    (hpest : 0 < pest) (hf : f1 < f2) :
    rescueProb N0 d Ub pest f1 < rescueProb N0 d Ub pest f2 := by
  unfold rescueProb
  have hmul : f1 * pest < f2 * pest := mul_lt_mul_of_pos_right hf hpest
  have hexp : Real.exp (-N0 * (f2 * pest + Ub * pest / d)) <
      Real.exp (-N0 * (f1 * pest + Ub * pest / d)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem rescueProb_strictAnti_d {N0 d1 d2 Ub pest f0 : ℝ} (hN0 : 0 < N0) (hd1 : 0 < d1)
    (hd : d1 < d2) (hUb : 0 < Ub) (hpest : 0 < pest) :
    rescueProb N0 d2 Ub pest f0 < rescueProb N0 d1 Ub pest f0 := by
  unfold rescueProb
  have hnum : 0 < Ub * pest := mul_pos hUb hpest
  have hdiv : Ub * pest / d2 < Ub * pest / d1 := div_lt_div_of_pos_left hnum hd1 hd
  have hexp : Real.exp (-N0 * (f0 * pest + Ub * pest / d1)) <
      Real.exp (-N0 * (f0 * pest + Ub * pest / d2)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem standing_variation_dominance_iff {N0 d Ub pest f0 : ℝ} (hN0 : 0 < N0) (_hd : 0 < d)
    (hpest : 0 < pest) :
    deNovoLambda N0 d Ub pest < standingLambda N0 f0 pest ↔ Ub / d < f0 := by
  unfold deNovoLambda standingLambda
  have hNp : 0 < N0 * pest := mul_pos hN0 hpest
  have h1 : N0 * Ub * pest / d = (N0 * pest) * (Ub / d) := by ring
  have h2 : N0 * f0 * pest = (N0 * pest) * f0 := by ring
  rw [h1, h2, mul_lt_mul_iff_right₀ hNp]

theorem standing_rescueProb_gt_deNovo_iff {N0 d Ub pest f0 : ℝ} (hN0 : 0 < N0) (hd : 0 < d)
    (hpest : 0 < pest) :
    deNovoRescueProb N0 d Ub pest < standingRescueProb N0 f0 pest ↔ Ub / d < f0 := by
  unfold deNovoRescueProb standingRescueProb
  have hstep : 1 - Real.exp (-N0 * (Ub * pest / d)) < 1 - Real.exp (-N0 * (f0 * pest)) ↔
      Real.exp (-N0 * (f0 * pest)) < Real.exp (-N0 * (Ub * pest / d)) := by
    constructor <;> intro h <;> linarith
  rw [hstep, Real.exp_lt_exp]
  have hneg : -N0 * (f0 * pest) < -N0 * (Ub * pest / d) ↔
      deNovoLambda N0 d Ub pest < standingLambda N0 f0 pest := by
    unfold deNovoLambda standingLambda
    have h1 : -N0 * (f0 * pest) = -(N0 * f0 * pest) := by ring
    have h2 : -N0 * (Ub * pest / d) = -(N0 * Ub * pest / d) := by ring
    rw [h1, h2]
    constructor <;> intro h <;> linarith
  rw [hneg]
  exact standing_variation_dominance_iff hN0 hd hpest

theorem standing_supply_share_gt_half_iff {d Ub f0 : ℝ} (hd : 0 < d) (_hUb : 0 ≤ Ub)
    (_hf0 : 0 ≤ f0) (hpos : 0 < f0 * d + Ub) :
    1 / 2 < (f0 * d) / (f0 * d + Ub) ↔ Ub / d < f0 := by
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

noncomputable def criticalPopSize50 (d Ub pest f0 : ℝ) : ℝ :=
  Real.log 2 / (f0 * pest + Ub * pest / d)

noncomputable def criticalPopSizeQ (q d Ub pest f0 : ℝ) : ℝ :=
  -Real.log (1 - q) / (f0 * pest + Ub * pest / d)

theorem criticalPopSize50_pos {d Ub pest f0 : ℝ} (hd : 0 < d) (hUb : 0 ≤ Ub)
    (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    0 < criticalPopSize50 d Ub pest f0 := by
  unfold criticalPopSize50
  exact div_pos (Real.log_pos (by norm_num)) (totalRescueRate_pos hd hUb hpest hf0 hsrc)

theorem rescueProb_at_N50 {d Ub pest f0 : ℝ} (hd : 0 < d) (hUb : 0 ≤ Ub)
    (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    rescueProb (criticalPopSize50 d Ub pest f0) d Ub pest f0 = 1 / 2 := by
  unfold rescueProb criticalPopSize50
  have hrate : f0 * pest + Ub * pest / d ≠ 0 :=
    (totalRescueRate_pos hd hUb hpest hf0 hsrc).ne'
  have harg : -(Real.log 2 / (f0 * pest + Ub * pest / d)) * (f0 * pest + Ub * pest / d) =
      -Real.log 2 := by
    rw [neg_mul, div_mul_cancel₀ _ hrate]
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem rescueProb_ge_half_iff {N0 d Ub pest f0 : ℝ} (hd : 0 < d) (hUb : 0 ≤ Ub)
    (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    1 / 2 ≤ rescueProb N0 d Ub pest f0 ↔ criticalPopSize50 d Ub pest f0 ≤ N0 := by
  unfold rescueProb criticalPopSize50
  have hrate : 0 < f0 * pest + Ub * pest / d := totalRescueRate_pos hd hUb hpest hf0 hsrc
  have h1 : (1 : ℝ) / 2 ≤ 1 - Real.exp (-N0 * (f0 * pest + Ub * pest / d)) ↔
      Real.exp (-N0 * (f0 * pest + Ub * pest / d)) ≤ Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  rw [h1, Real.exp_le_exp, div_le_iff₀ hrate]
  constructor <;> intro h <;> linarith

theorem rescueProb_at_NQ {q d Ub pest f0 : ℝ} (hq : q < 1) (hd : 0 < d) (hUb : 0 ≤ Ub)
    (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    rescueProb (criticalPopSizeQ q d Ub pest f0) d Ub pest f0 = q := by
  unfold rescueProb criticalPopSizeQ
  have hrate : f0 * pest + Ub * pest / d ≠ 0 :=
    (totalRescueRate_pos hd hUb hpest hf0 hsrc).ne'
  have hq_pos : 0 < 1 - q := by linarith
  have harg : -(-Real.log (1 - q) / (f0 * pest + Ub * pest / d)) *
      (f0 * pest + Ub * pest / d) = Real.log (1 - q) := by
    rw [neg_mul, div_mul_cancel₀ _ hrate, neg_neg]
  rw [harg, Real.exp_log hq_pos]
  ring

theorem rescueProb_tendsto_one_atTop {d Ub pest f0 : ℝ} (hd : 0 < d) (hUb : 0 ≤ Ub)
    (hpest : 0 < pest) (hf0 : 0 ≤ f0) (hsrc : 0 < f0 ∨ 0 < Ub) :
    Tendsto (fun N0 => rescueProb N0 d Ub pest f0) atTop (nhds 1) := by
  have hrate : 0 < f0 * pest + Ub * pest / d := totalRescueRate_pos hd hUb hpest hf0 hsrc
  have hmul : Tendsto (fun N0 : ℝ => N0 * (f0 * pest + Ub * pest / d)) atTop atTop :=
    Tendsto.atTop_mul_const hrate tendsto_id
  have hneg : Tendsto (fun N0 : ℝ => -N0 * (f0 * pest + Ub * pest / d)) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hmul
    simpa [Function.comp_def, neg_mul] using h
  have hexp : Tendsto (fun N0 : ℝ => Real.exp (-N0 * (f0 * pest + Ub * pest / d)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsub : Tendsto (fun N0 : ℝ => 1 - Real.exp (-N0 * (f0 * pest + Ub * pest / d)))
      atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  simpa [rescueProb] using hsub

end OrrUncklessRescue

section ExtinctionWarningBetting

noncomputable def logGrowthIncrement {X : Type*} (popRatio : X → ℝ) (x : X) : ℝ :=
  Real.log (popRatio x)

noncomputable def declineScore {X : Type*} (B : ℝ) (popRatio : X → ℝ) (x : X) : ℝ :=
  -(logGrowthIncrement popRatio x) / B

theorem logGrowthIncrement_neg_iff_lt_one {X : Type*} {popRatio : X → ℝ}
    (hpos : ∀ x, 0 < popRatio x) (x : X) :
    logGrowthIncrement popRatio x < 0 ↔ popRatio x < 1 := by
  unfold logGrowthIncrement
  exact Real.log_neg_iff (hpos x)

theorem declineScore_pos_iff_lt_one {X : Type*} {B : ℝ} (hB : 0 < B) {popRatio : X → ℝ}
    (hpos : ∀ x, 0 < popRatio x) (x : X) :
    0 < declineScore B popRatio x ↔ popRatio x < 1 := by
  unfold declineScore
  rw [div_pos_iff_of_pos_right hB, neg_pos]
  exact logGrowthIncrement_neg_iff_lt_one hpos x

theorem abs_declineScore_le_one {X : Type*} {B : ℝ} (hB : 0 < B) (popRatio : X → ℝ)
    (_hpos : ∀ x, 0 < popRatio x) (hbound : ∀ x, |logGrowthIncrement popRatio x| ≤ B) (x : X) :
    |declineScore B popRatio x| ≤ 1 := by
  unfold declineScore
  rw [abs_div, abs_neg, abs_of_pos hB, div_le_one hB]
  exact hbound x

theorem rejection_declineScore {X : Type*} [Fintype X] (Q : Law X) (B : ℝ)
    (popRatio : X → ℝ) :
    rejection Q (declineScore B popRatio) = -(rejection Q (logGrowthIncrement popRatio)) / B := by
  unfold rejection declineScore
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem rejection_declineScore_nonpos_of_persistence {X : Type*} [Fintype X] (Q : Law X)
    {B : ℝ} (hB : 0 < B) (popRatio : X → ℝ) (_hpos : ∀ x, 0 < popRatio x)
    (hpersist : 0 ≤ rejection Q (logGrowthIncrement popRatio)) :
    rejection Q (declineScore B popRatio) ≤ 0 := by
  rw [rejection_declineScore]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpersist) hB.le

theorem one_add_mul_declineScore_nonneg {X : Type*} {B : ℝ} (hB : 0 < B)
    (popRatio : X → ℝ) (_hpos : ∀ x, 0 < popRatio x)
    (hbound : ∀ x, |logGrowthIncrement popRatio x| ≤ B)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (x : X) :
    0 ≤ 1 + lam * declineScore B popRatio x := by
  have habs : |declineScore B popRatio x| ≤ 1 :=
    abs_declineScore_le_one hB popRatio _hpos hbound x
  have hlo : -1 ≤ declineScore B popRatio x := (abs_le.mp habs).1
  nlinarith

noncomputable def extinctionWarningProcess {X : Type*} (B : ℝ) (popRatio : X → ℝ) (lam : ℝ) :
    ℕ → (ℕ → X) → ℝ :=
  bettingProcess (declineScore B popRatio) lam

noncomputable def extinctionWarningTestSupermartingale {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X) {B : ℝ} (hB : 0 < B)
    (popRatio : X → ℝ) (_hpos : ∀ x, 0 < popRatio x)
    (hbound : ∀ x, |logGrowthIncrement popRatio x| ≤ B)
    (hpersist : 0 ≤ rejection Q (logGrowthIncrement popRatio))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    TestSupermartingale (coordFiltration X) (iidStreamMeasure Q) :=
  bettingProcess_testSupermartingale Q (declineScore B popRatio) lam
    (one_add_mul_declineScore_nonneg hB popRatio _hpos hbound hlam0 hlam1)
    (mul_nonpos_of_nonneg_of_nonpos hlam0
      (rejection_declineScore_nonpos_of_persistence Q hB popRatio _hpos hpersist))

noncomputable def extinctionWarningFiniteEValue {X : Type*} [Fintype X] (Q : Law X)
    {B : ℝ} (hB : 0 < B) (popRatio : X → ℝ) (_hpos : ∀ x, 0 < popRatio x)
    (hbound : ∀ x, |logGrowthIncrement popRatio x| ≤ B)
    (hpersist : 0 ≤ rejection Q (logGrowthIncrement popRatio))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (L : ℕ) :
    FiniteEValue (iid Q L) :=
  bettingProcess_finiteEValue Q (declineScore B popRatio) lam L
    (one_add_mul_declineScore_nonneg hB popRatio _hpos hbound hlam0 hlam1)
    (mul_nonpos_of_nonneg_of_nonpos hlam0
      (rejection_declineScore_nonpos_of_persistence Q hB popRatio _hpos hpersist))

theorem extinctionWarning_composite_null_valid {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (Q : Law X) {B : ℝ} (hB : 0 < B)
    (popRatio : X → ℝ) (_hpos : ∀ x, 0 < popRatio x)
    (hbound : ∀ x, |logGrowthIncrement popRatio x| ≤ B)
    (hpersist : 0 ≤ rejection Q (logGrowthIncrement popRatio))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ extinctionWarningProcess B popRatio lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → X) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ extinctionWarningProcess B popRatio lam (τ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal (declineScore B popRatio) lam L) ≤ 1) := by
  let M := extinctionWarningTestSupermartingale Q hB popRatio _hpos hbound hpersist hlam0 hlam1
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα, fun L => ?_⟩
  exact
    (extinctionWarningFiniteEValue Q hB popRatio _hpos hbound hpersist hlam0 hlam1 L).expect_le_one

theorem extinctionWarning_kelly_log_growth_under_decline {X : Type*} [Fintype X] (Q : Law X)
    {B : ℝ} (hB : 0 < B) (popRatio : X → ℝ) (_hpos : ∀ x, 0 < popRatio x)
    (hbound : ∀ x, |logGrowthIncrement popRatio x| ≤ B)
    (hdecline : rejection Q (logGrowthIncrement popRatio) < 0) :
    let d := -(rejection Q (logGrowthIncrement popRatio))
    let μ := d / B
    let lam := μ / 2
    (0 < d ∧ 0 < μ ∧ 0 < lam ∧ lam ≤ 1 / 2) ∧
    (∀ x, 0 < 1 + lam * declineScore B popRatio x) ∧
    0 < (d / B) ^ 2 / 4 ∧
    (d / B) ^ 2 / 4 ≤ rejection Q (fun x => Real.log (1 + lam * declineScore B popRatio x)) ∧
    ∀ L : ℕ, (L : ℝ) * ((d / B) ^ 2 / 4) ≤
      rejection (iid Q L)
        (fun ω => Real.log (bettingFiniteVal (declineScore B popRatio) lam L ω)) := by
  intro d μ lam
  have hd_pos : 0 < d := neg_pos.mpr hdecline
  have hμ_eq : rejection Q (declineScore B popRatio) = μ :=
    rejection_declineScore Q B popRatio
  have hμ_pos : 0 < μ := div_pos hd_pos hB
  have hμ_ne : rejection Q (declineScore B popRatio) ≠ 0 := by
    rw [hμ_eq]
    exact hμ_pos.ne'
  have hZ : ∀ x, |declineScore B popRatio x| ≤ 1 :=
    abs_declineScore_le_one hB popRatio _hpos hbound
  have hμ_abs : |μ| ≤ 1 := by
    rw [← hμ_eq]
    exact abs_rejection_le_one Q hZ
  have hμ_le : μ ≤ 1 := (abs_le.mp hμ_abs).2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_le : lam ≤ 1 / 2 := by dsimp only [lam]; linarith
  have hkelly := bettingProcess_kelly_log_growth Q hZ hμ_ne
  rw [hμ_eq] at hkelly
  exact ⟨⟨hd_pos, hμ_pos, hlam_pos, hlam_le⟩,
    fun x => (hkelly.1 x).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

end ExtinctionWarningBetting

section ConcreteCensusChannel

inductive CensusIncrement
  | SevereDecline
  | ModerateDecline
  | Stable
  | ModerateGrowth
  | StrongGrowth
  deriving DecidableEq, Repr

instance : Fintype CensusIncrement where
  elems := {.SevereDecline, .ModerateDecline, .Stable, .ModerateGrowth, .StrongGrowth}
  complete := by
    intro x
    cases x <;> simp

instance : MeasurableSpace CensusIncrement := ⊤

instance : DiscreteMeasurableSpace CensusIncrement :=
  ⟨fun _ => trivial⟩

def censusDeclineScoreRat : CensusIncrement → ℚ
  | .SevereDecline => 1
  | .ModerateDecline => 1 / 2
  | .Stable => 0
  | .ModerateGrowth => -(1 / 2)
  | .StrongGrowth => -1

noncomputable def censusPopRatio (B : ℝ) (x : CensusIncrement) : ℝ :=
  Real.exp (-B * (censusDeclineScoreRat x : ℝ))

theorem censusPopRatio_pos (B : ℝ) (x : CensusIncrement) :
    0 < censusPopRatio B x :=
  Real.exp_pos _

theorem logGrowthIncrement_censusPopRatio (B : ℝ) (x : CensusIncrement) :
    logGrowthIncrement (censusPopRatio B) x = -B * (censusDeclineScoreRat x : ℝ) := by
  unfold logGrowthIncrement censusPopRatio
  exact Real.log_exp _

theorem declineScore_censusPopRatio_eq_rat {B : ℝ} (hB : 0 < B) (x : CensusIncrement) :
    declineScore B (censusPopRatio B) x = (censusDeclineScoreRat x : ℝ) := by
  unfold declineScore
  rw [logGrowthIncrement_censusPopRatio]
  field_simp [hB.ne']

theorem abs_logGrowthIncrement_censusPopRatio_le {B : ℝ} (hB : 0 < B) (x : CensusIncrement) :
    |logGrowthIncrement (censusPopRatio B) x| ≤ B := by
  rw [logGrowthIncrement_censusPopRatio, abs_mul, abs_neg, abs_of_pos hB]
  have hscore : |(censusDeclineScoreRat x : ℝ)| ≤ 1 := by
    cases x <;> unfold censusDeclineScoreRat <;> push_cast <;> norm_num
  calc
    B * |(censusDeclineScoreRat x : ℝ)| ≤ B * 1 := mul_le_mul_of_nonneg_left hscore hB.le
    _ = B := mul_one B

def evalExtinctionWarningRat (lam : ℚ) (obs : List CensusIncrement) : RatInterval :=
  evalBettingWealthRat (obs.map fun x => (lam, RatInterval.point (censusDeclineScoreRat x)))

theorem evalExtinctionWarningRat_mem (lam : ℚ) (obs : List CensusIncrement) :
    (evalExtinctionWarningRat lam obs).containsReal
      (obs.map fun x => 1 + (lam : ℝ) * (censusDeclineScoreRat x : ℝ)).prod := by
  unfold evalExtinctionWarningRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun x => (lam, RatInterval.point (censusDeclineScoreRat x)))
        (obs.map fun x => (censusDeclineScoreRat x : ℝ)) =
      obs.map fun x => 1 + (lam : ℝ) * (censusDeclineScoreRat x : ℝ) := by
    induction obs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons x rest ih => exact List.Forall₂.cons (RatInterval.point_mem _) ih

theorem evalExtinctionWarningRat_ofFn_mem {L : ℕ} (lam : ℚ) (obs : Fin L → CensusIncrement) :
    (evalExtinctionWarningRat lam (List.ofFn obs)).containsReal
      (∏ t : Fin L, (1 + (lam : ℝ) * (censusDeclineScoreRat (obs t) : ℝ))) := by
  unfold evalExtinctionWarningRat
  rw [List.map_ofFn]
  exact evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point (censusDeclineScoreRat (obs t))))
    (fun t => (censusDeclineScoreRat (obs t) : ℝ))
    (fun t => RatInterval.point_mem (censusDeclineScoreRat (obs t)))

theorem extinctionWarning_computable_confidence_set_sound {L : ℕ} {B : ℝ} (hB : 0 < B)
    (P : Law (Fin L → CensusIncrement)) (Q : Law CensusIncrement)
    (hpersist : 0 ≤ rejection Q (logGrowthIncrement (censusPopRatio B)))
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {α δ : ℚ} (hα : 0 ≤ α) (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun obs =>
        decideConfidenceSetMembershipRat α δ (evalExtinctionWarningRat lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
        decideConfidenceSetRejectionRat α δ (evalExtinctionWarningRat lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  have hlam0R : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr hlam0
  have hlam1R : (lam : ℝ) ≤ 1 := by simpa using Rat.cast_le (K := ℝ).mpr hlam1
  let eVal := extinctionWarningFiniteEValue Q hB (censusPopRatio B)
    (censusPopRatio_pos B) (abs_logGrowthIncrement_censusPopRatio_le hB) hpersist hlam0R hlam1R L
  let E : Unit → (Fin L → CensusIncrement) → ℝ := fun _ => eVal.val
  let B_int : Unit → (Fin L → CensusIncrement) → RatInterval :=
    fun _ obs => evalExtinctionWarningRat lam (List.ofFn obs)
  have hB_mem : ∀ obs : Fin L → CensusIncrement, (B_int () obs).containsReal (E () obs) := by
    intro obs
    have hmem := evalExtinctionWarningRat_ofFn_mem lam obs
    have hEq : E () obs =
        ∏ t : Fin L, (1 + (lam : ℝ) * (censusDeclineScoreRat (obs t) : ℝ)) := by
      change bettingFiniteVal (declineScore B (censusPopRatio B)) (lam : ℝ) L obs = _
      unfold bettingFiniteVal
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [declineScore_censusPopRatio_eq_rat hB]
    rwa [hEq]
  exact computable_ball_confidence_set_sound E B_int P (iid Q L) (θ := ())
    hB_mem eVal.nonneg eVal.expect_le_one hα hTV

def decliningCensusWitness : List CensusIncrement :=
  [.SevereDecline, .SevereDecline, .ModerateDecline, .SevereDecline, .Stable,
   .SevereDecline, .ModerateGrowth, .SevereDecline, .SevereDecline, .ModerateDecline,
   .SevereDecline, .SevereDecline, .SevereDecline]

theorem witness_extinction_warning_triggers :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalExtinctionWarningRat (1 / 2) decliningCensusWitness) = true := by
  decide +kernel

theorem witness_extinction_warning_exact_wealth :
    (evalExtinctionWarningRat (1 / 2) decliningCensusWitness).lo = 1476225 / 32768 := by
  decide +kernel

end ConcreteCensusChannel

end Rhone.Statistics.EvolutionaryRescue
