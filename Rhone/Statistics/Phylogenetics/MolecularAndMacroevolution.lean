/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

/-! # Molecular evolution, speciation with gene flow, and macroevolutionary comparative theory -/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Rhone.Statistics.Phylogenetics

section KimuraOhtaGillespie

noncomputable def ohtaPhi (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / (1 - Real.exp (-x))

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  have h : Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hx)
  rw [Real.exp_zero] at h
  linarith

private lemma one_sub_exp_neg_neg {x : ℝ} (hx : x < 0) : 1 - Real.exp (-x) < 0 := by
  have h : Real.exp 0 < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_pos.mpr hx)
  rw [Real.exp_zero] at h
  linarith

private lemma one_sub_exp_neg_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 - Real.exp (-x) ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (one_sub_exp_neg_neg h).ne
  · exact (one_sub_exp_neg_pos h).ne'

theorem ohtaPhi_pos (x : ℝ) : 0 < ohtaPhi x := by
  unfold ohtaPhi
  split_ifs with hx
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne hx with h | h
    · exact div_pos_of_neg_of_neg h (one_sub_exp_neg_neg h)
    · exact div_pos h (one_sub_exp_neg_pos h)

private lemma one_lt_ohtaPhi_of_pos {x : ℝ} (hx : 0 < x) : 1 < ohtaPhi x := by
  unfold ohtaPhi
  rw [ite_eq_right hx.ne']
  have hden : 0 < 1 - Real.exp (-x) := one_sub_exp_neg_pos hx
  have hexp : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  exact (one_lt_div hden).mpr (by linarith)

private lemma ohtaPhi_lt_one_of_neg {x : ℝ} (hx : x < 0) : ohtaPhi x < 1 := by
  unfold ohtaPhi
  rw [ite_eq_right hx.ne]
  have hden : 1 - Real.exp (-x) < 0 := one_sub_exp_neg_neg hx
  have hexp : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne)
  rw [div_lt_one_of_neg hden]
  linarith

private lemma hasDerivAt_ohtaPhi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ohtaPhi
      ((1 - (1 + x) * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x := by
  have hden : 1 - Real.exp (-x) ≠ 0 := one_sub_exp_neg_ne_zero hx
  have hg : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      h1.exp
    convert (hasDerivAt_const x (1 : ℝ)).sub h2 using 1
    ring
  have hq : HasDerivAt (fun t : ℝ => t / (1 - Real.exp (-t)))
      ((1 * (1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x :=
    (hasDerivAt_id x).div hg hden
  have hnum : (1 * (1 - Real.exp (-x)) - x * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 =
      (1 - (1 + x) * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by
    ring
  rw [hnum] at hq
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with t ht
  simp [ohtaPhi, ht]

private lemma deriv_ohtaPhi_pos {x : ℝ} (hx : x ≠ 0) : 0 < deriv ohtaPhi x := by
  rw [(hasDerivAt_ohtaPhi hx).deriv]
  have hden : 0 < (1 - Real.exp (-x)) ^ 2 := sq_pos_of_ne_zero (one_sub_exp_neg_ne_zero hx)
  have hexp : x + 1 < Real.exp x := Real.add_one_lt_exp hx
  have hmul : (1 + x) * Real.exp (-x) < Real.exp x * Real.exp (-x) := by
    have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    nlinarith
  have hone : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hnum : 0 < 1 - (1 + x) * Real.exp (-x) := by linarith
  exact div_pos hnum hden

theorem ohtaPhi_strictMono : StrictMono ohtaPhi := by
  have hpos : StrictMonoOn ohtaPhi (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · intro x hx
      exact (hasDerivAt_ohtaPhi (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact deriv_ohtaPhi_pos (Set.mem_Ioi.mp hx).ne'
  have hneg : StrictMonoOn ohtaPhi (Set.Iio 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio (0 : ℝ)) ?_ ?_
    · intro x hx
      exact (hasDerivAt_ohtaPhi (Set.mem_Iio.mp hx).ne).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iio] at hx
      exact deriv_ohtaPhi_pos (Set.mem_Iio.mp hx).ne
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact hneg ha hb hab
    · simpa [ohtaPhi] using ohtaPhi_lt_one_of_neg ha
    · exact (ohtaPhi_lt_one_of_neg ha).trans (one_lt_ohtaPhi_of_pos hb)
  · simpa [ohtaPhi] using one_lt_ohtaPhi_of_pos hab
  · exact hpos ha (ha.trans hab) hab

private lemma ohtaPhi_tendsto_zero : Tendsto ohtaPhi (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hg : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (1 : ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * (-1)) 0 := h1.exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2 using 1
    simp
  have hslope : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h := hg.tendsto_slope_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [smul_eq_mul, div_eq_inv_mul]
  have hinv : Tendsto (fun t : ℝ => t / (1 - Real.exp (-t))) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h := hslope.inv₀ one_ne_zero
    simp only [inv_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inv_div]
  have hne : Tendsto ohtaPhi (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [ohtaPhi, Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    simp [ht]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), dist (ohtaPhi t) 1 < ε :=
    Metric.tendsto_nhds.mp hne ε hε
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with t ht
  by_cases h0 : t = 0
  · subst h0
    simpa [ohtaPhi] using hε
  · exact ht h0

noncomputable def kimuraFixProb (N s : ℝ) : ℝ :=
  if s = 0 then 1 / (2 * N) else (1 - Real.exp (-2 * s)) / (1 - Real.exp (-4 * N * s))

noncomputable def substRate (N μ s : ℝ) : ℝ :=
  2 * N * μ * kimuraFixProb N s

theorem kimura_neutral_clock_invariant_in_N {N μ : ℝ} (hN : N ≠ 0) :
    substRate N μ 0 = μ := by
  unfold substRate kimuraFixProb
  simp only [↓reduceIte]
  field_simp [hN]

private lemma kimuraFixProb_eq_ratio_ohtaPhi {N s : ℝ} (hN : N ≠ 0) :
    kimuraFixProb N s = (1 / (2 * N)) * (ohtaPhi (4 * N * s) / ohtaPhi (2 * s)) := by
  by_cases hs : s = 0
  · subst hs
    simp [kimuraFixProb, ohtaPhi]
  · have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
    have h4Ns : 4 * N * s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hN) hs
    have hd1 : 1 - Real.exp (-(2 * s)) ≠ 0 := one_sub_exp_neg_ne_zero h2s
    have hd2 : 1 - Real.exp (-(4 * N * s)) ≠ 0 := one_sub_exp_neg_ne_zero h4Ns
    unfold kimuraFixProb ohtaPhi
    rw [ite_eq_right hs, ite_eq_right h4Ns, ite_eq_right h2s]
    have he1 : -(2 * s) = -2 * s := by ring
    have he2 : -(4 * N * s) = -4 * N * s := by ring
    rw [he1] at hd1 ⊢
    rw [he2] at hd2 ⊢
    field_simp [hN, hs, hd1, hd2]
    ring

theorem substRate_eq_ratio_ohtaPhi {N μ s : ℝ} (hN : N ≠ 0) :
    substRate N μ s = μ * (ohtaPhi (4 * N * s) / ohtaPhi (2 * s)) := by
  unfold substRate
  rw [kimuraFixProb_eq_ratio_ohtaPhi hN]
  field_simp [hN]

theorem kimuraFixProb_pos {N s : ℝ} (hN : 0 < N) : 0 < kimuraFixProb N s := by
  rw [kimuraFixProb_eq_ratio_ohtaPhi hN.ne']
  exact mul_pos (div_pos one_pos (by linarith))
    (div_pos (ohtaPhi_pos (4 * N * s)) (ohtaPhi_pos (2 * s)))

theorem kimuraFixProb_lt_one {N s : ℝ} (hN : (1 : ℝ) / 2 < N) : kimuraFixProb N s < 1 := by
  unfold kimuraFixProb
  split_ifs with hs
  · rw [div_lt_one (by linarith)]
    linarith
  · rcases lt_or_gt_of_ne hs with h | h
    · have h1 : -2 * s < -4 * N * s := by nlinarith
      have h2 : (0 : ℝ) < -2 * s := by linarith
      have hexp1 : 1 < Real.exp (-2 * s) := by
        simpa [Real.exp_zero] using Real.exp_lt_exp.mpr h2
      have hexp2 : Real.exp (-2 * s) < Real.exp (-4 * N * s) := Real.exp_lt_exp.mpr h1
      have hden : 1 - Real.exp (-4 * N * s) < 0 := by linarith
      rw [div_lt_one_of_neg hden]
      linarith
    · have h1 : -4 * N * s < -2 * s := by nlinarith
      have h2 : -2 * s < 0 := by linarith
      have hexp1 : Real.exp (-2 * s) < 1 := by
        simpa [Real.exp_zero] using Real.exp_lt_exp.mpr h2
      have hexp2 : Real.exp (-4 * N * s) < Real.exp (-2 * s) := Real.exp_lt_exp.mpr h1
      have hden : 0 < 1 - Real.exp (-4 * N * s) := by linarith
      rw [div_lt_one hden]
      linarith

theorem ohta_deleterious_rate_strictAnti_N {μ s N₁ N₂ : ℝ} (hμ : 0 < μ) (hs : s < 0)
    (hN₁ : 0 < N₁) (hN : N₁ < N₂) : substRate N₂ μ s < substRate N₁ μ s := by
  have hN₂ : 0 < N₂ := hN₁.trans hN
  rw [substRate_eq_ratio_ohtaPhi hN₂.ne', substRate_eq_ratio_ohtaPhi hN₁.ne']
  have harg : 4 * N₂ * s < 4 * N₁ * s := by nlinarith
  have hphi : ohtaPhi (4 * N₂ * s) < ohtaPhi (4 * N₁ * s) := ohtaPhi_strictMono harg
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hphi (ohtaPhi_pos (2 * s))) hμ

theorem ohta_deleterious_rate_lt_mu {N μ s : ℝ} (hN : (1 : ℝ) / 2 < N) (hμ : 0 < μ)
    (hs : s < 0) : substRate N μ s < μ := by
  have hNpos : 0 < N := by linarith
  rw [substRate_eq_ratio_ohtaPhi hNpos.ne']
  have harg : 4 * N * s < 2 * s := by nlinarith
  have hratio : ohtaPhi (4 * N * s) / ohtaPhi (2 * s) < 1 :=
    (div_lt_one (ohtaPhi_pos (2 * s))).mpr (ohtaPhi_strictMono harg)
  nlinarith

theorem ohta_beneficial_rate_strictMono_N {μ s N₁ N₂ : ℝ} (hμ : 0 < μ) (hs : 0 < s)
    (hN₁ : 0 < N₁) (hN : N₁ < N₂) : substRate N₁ μ s < substRate N₂ μ s := by
  have hN₂ : 0 < N₂ := hN₁.trans hN
  rw [substRate_eq_ratio_ohtaPhi hN₁.ne', substRate_eq_ratio_ohtaPhi hN₂.ne']
  have harg : 4 * N₁ * s < 4 * N₂ * s := by nlinarith
  have hphi : ohtaPhi (4 * N₁ * s) < ohtaPhi (4 * N₂ * s) := ohtaPhi_strictMono harg
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hphi (ohtaPhi_pos (2 * s))) hμ

theorem ohta_beneficial_rate_gt_mu {N μ s : ℝ} (hN : (1 : ℝ) / 2 < N) (hμ : 0 < μ)
    (hs : 0 < s) : μ < substRate N μ s := by
  have hNpos : 0 < N := by linarith
  rw [substRate_eq_ratio_ohtaPhi hNpos.ne']
  have harg : 2 * s < 4 * N * s := by nlinarith
  have hratio : 1 < ohtaPhi (4 * N * s) / ohtaPhi (2 * s) :=
    (one_lt_div (ohtaPhi_pos (2 * s))).mpr (ohtaPhi_strictMono harg)
  nlinarith

private lemma ohtaPhi_neg_tendsto_zero :
    Tendsto (fun y : ℝ => ohtaPhi (-y)) atTop (𝓝 (0 : ℝ)) := by
  have h4 : Tendsto (fun y : ℝ => (4 : ℝ) / y) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h4
  · filter_upwards with y
    exact (ohtaPhi_pos (-y)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hny : -y ≠ 0 := neg_ne_zero.mpr hy.ne'
    unfold ohtaPhi
    rw [ite_eq_right hny, neg_neg]
    have hhalf : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
    have hsq : (y / 2 + 1) ^ 2 ≤ Real.exp y := by
      have hnonneg : 0 ≤ y / 2 + 1 := by linarith
      have hmul := mul_self_le_mul_self hnonneg hhalf
      have hexp : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]
        ring_nf
      nlinarith
    have hden : y ^ 2 / 4 < Real.exp y - 1 := by nlinarith
    have hpos1 : 0 < y ^ 2 / 4 := by positivity
    have hpos2 : 0 < Real.exp y - 1 := hpos1.trans hden
    have heq : (-y) / (1 - Real.exp y) = y / (Real.exp y - 1) := by
      have h1 : 1 - Real.exp y = -(Real.exp y - 1) := by ring
      rw [h1, neg_div_neg_eq]
    rw [heq]
    have hle : y / (Real.exp y - 1) ≤ y / (y ^ 2 / 4) :=
      div_le_div_of_nonneg_left hy.le hpos1 hden.le
    have hsimp : y / (y ^ 2 / 4) = 4 / y := by
      field_simp [hy.ne']
    linarith

theorem ohta_deleterious_tendsto_zero {μ s : ℝ} (hs : s < 0) :
    Tendsto (fun N => substRate N μ s) atTop (𝓝 0) := by
  have hc : 0 < -4 * s := by linarith
  have hlin : Tendsto (fun N : ℝ => (-4 * s) * N) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hcomp : Tendsto (fun N : ℝ => ohtaPhi (-((-4 * s) * N))) atTop (𝓝 0) :=
    ohtaPhi_neg_tendsto_zero.comp hlin
  have hmul : Tendsto (fun N : ℝ => (μ / ohtaPhi (2 * s)) * ohtaPhi (-((-4 * s) * N)))
      atTop (𝓝 ((μ / ohtaPhi (2 * s)) * 0)) :=
    hcomp.const_mul (μ / ohtaPhi (2 * s))
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [substRate_eq_ratio_ohtaPhi hN.ne']
  have harg : -((-4 * s) * N) = 4 * N * s := by ring
  rw [harg]
  ring

theorem kimuraFixProb_tendsto_neutral {N : ℝ} (hN : 0 < N) :
    Tendsto (fun s => kimuraFixProb N s) (𝓝 0) (𝓝 (1 / (2 * N))) := by
  have h1 : Tendsto (fun s : ℝ => ohtaPhi (4 * N * s)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hmul : Tendsto (fun s : ℝ => 4 * N * s) (𝓝 (0 : ℝ)) (𝓝 (4 * N * 0)) :=
      (continuous_const.mul continuous_id).continuousAt
    rw [mul_zero] at hmul
    exact ohtaPhi_tendsto_zero.comp hmul
  have h2 : Tendsto (fun s : ℝ => ohtaPhi (2 * s)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hmul : Tendsto (fun s : ℝ => 2 * s) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
      (continuous_const.mul continuous_id).continuousAt
    rw [mul_zero] at hmul
    exact ohtaPhi_tendsto_zero.comp hmul
  have hratio : Tendsto (fun s : ℝ => (1 / (2 * N)) * (ohtaPhi (4 * N * s) / ohtaPhi (2 * s)))
      (𝓝 (0 : ℝ)) (𝓝 ((1 / (2 * N)) * (1 / 1))) :=
    (h1.div h2 one_ne_zero).const_mul (1 / (2 * N))
  simp only [div_one, mul_one] at hratio
  refine hratio.congr fun s => ?_
  exact (kimuraFixProb_eq_ratio_ohtaPhi hN.ne').symm

theorem substRate_tendsto_neutral {N μ : ℝ} (hN : 0 < N) :
    Tendsto (fun s => substRate N μ s) (𝓝 0) (𝓝 μ) := by
  have h := (kimuraFixProb_tendsto_neutral hN).const_mul (2 * N * μ)
  have hval : 2 * N * μ * (1 / (2 * N)) = μ := by
    field_simp [hN.ne']
  rw [hval] at h
  exact h

def rateMean {n : ℕ} (w Λ : Fin n → ℝ) : ℝ :=
  ∑ i, w i * Λ i

def rateVar {n : ℕ} (w Λ : Fin n → ℝ) : ℝ :=
  ∑ i, w i * (Λ i - rateMean w Λ) ^ 2

def coxMean {n : ℕ} (w Λ : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * (Λ i * t)

def coxVar {n : ℕ} (w Λ : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, w i * (Λ i * t)) + (∑ i, w i * (Λ i * t - coxMean w Λ t) ^ 2)

noncomputable def dispersionIndex {n : ℕ} (w Λ : Fin n → ℝ) (t : ℝ) : ℝ :=
  coxVar w Λ t / coxMean w Λ t

theorem coxMean_eq_rateMean_mul {n : ℕ} (w Λ : Fin n → ℝ) (t : ℝ) :
    coxMean w Λ t = rateMean w Λ * t := by
  unfold coxMean rateMean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dispersionIndex_eq {n : ℕ} {w Λ : Fin n → ℝ} {t : ℝ} (ht : 0 < t)
    (hm : 0 < rateMean w Λ) :
    dispersionIndex w Λ t = 1 + t * (rateVar w Λ / rateMean w Λ) := by
  unfold dispersionIndex coxVar
  have hmean : coxMean w Λ t = rateMean w Λ * t := coxMean_eq_rateMean_mul w Λ t
  have hvar : ∑ i, w i * (Λ i * t - coxMean w Λ t) ^ 2 = t ^ 2 * rateVar w Λ := by
    rw [hmean]
    unfold rateVar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum1 : ∑ i, w i * (Λ i * t) = rateMean w Λ * t := hmean
  rw [hvar, hsum1, hmean]
  field_simp [ht.ne', hm.ne']

theorem rateVar_nonneg {n : ℕ} {w Λ : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ rateVar w Λ := by
  unfold rateVar
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem rateVar_pos_of_two_distinct {n : ℕ} {w Λ : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {i j : Fin n} (hwi : 0 < w i) (hwj : 0 < w j) (hne : Λ i ≠ Λ j) :
    0 < rateVar w Λ := by
  have hterm : ∀ k : Fin n, 0 ≤ w k * (Λ k - rateMean w Λ) ^ 2 :=
    fun k => mul_nonneg (hw k) (sq_nonneg _)
  by_cases hi : Λ i = rateMean w Λ
  · have hj : Λ j ≠ rateMean w Λ := fun h => hne (hi.trans h.symm)
    have hpos : 0 < w j * (Λ j - rateMean w Λ) ^ 2 :=
      mul_pos hwj (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))
    exact hpos.trans_le
      (Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j))
  · have hpos : 0 < w i * (Λ i - rateMean w Λ) ^ 2 :=
      mul_pos hwi (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
    exact hpos.trans_le
      (Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ i))

theorem gillespie_overdispersion_ge_one {n : ℕ} {w Λ : Fin n → ℝ} {t : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hm : 0 < rateMean w Λ) :
    1 ≤ dispersionIndex w Λ t := by
  rw [dispersionIndex_eq ht hm]
  have hnonneg : 0 ≤ t * (rateVar w Λ / rateMean w Λ) :=
    mul_nonneg ht.le (div_nonneg (rateVar_nonneg hw) hm.le)
  linarith

theorem gillespie_constant_rate_dispersion_eq_one {n : ℕ} {w : Fin n → ℝ} {c t : ℝ}
    (hsum : ∑ i, w i = 1) (hc : 0 < c) (ht : 0 < t) :
    dispersionIndex w (fun _ => c) t = 1 := by
  have hm : rateMean w (fun _ => c) = c := by
    unfold rateMean
    rw [← Finset.sum_mul, hsum, one_mul]
  have hv : rateVar w (fun _ => c) = 0 := by
    unfold rateVar
    simp [hm]
  rw [dispersionIndex_eq ht (by rwa [hm]), hv, zero_div, mul_zero, add_zero]

theorem gillespie_overdispersion_gt_one {n : ℕ} {w Λ : Fin n → ℝ} {t : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hm : 0 < rateMean w Λ) {i j : Fin n}
    (hwi : 0 < w i) (hwj : 0 < w j) (hne : Λ i ≠ Λ j) :
    1 < dispersionIndex w Λ t := by
  rw [dispersionIndex_eq ht hm]
  have hv : 0 < rateVar w Λ := rateVar_pos_of_two_distinct hw hwi hwj hne
  have hpos : 0 < t * (rateVar w Λ / rateMean w Λ) := mul_pos ht (div_pos hv hm)
  linarith

theorem gillespie_overdispersion_strictMono_t {n : ℕ} {w Λ : Fin n → ℝ} {t₁ t₂ : ℝ}
    (hm : 0 < rateMean w Λ) (hv : 0 < rateVar w Λ) (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    dispersionIndex w Λ t₁ < dispersionIndex w Λ t₂ := by
  rw [dispersionIndex_eq ht₁ hm, dispersionIndex_eq (ht₁.trans ht) hm]
  have hq : 0 < rateVar w Λ / rateMean w Λ := div_pos hv hm
  nlinarith

end KimuraOhtaGillespie

section HaldaneSpeciation

def hybridIncompatLoadXY (gX h : ℝ) : ℝ := 2 * (1 - gX) * h + gX

def hybridIncompatLoadXX (gX h : ℝ) : ℝ := 2 * (1 - gX) * h + 2 * gX * h

def turelliOrrLoadXY (gX h0 h1 : ℝ) : ℝ := (1 - gX) ^ 2 * h0 + gX * (1 - gX) * h1

def turelliOrrLoadXX (gX h0 _h1 : ℝ) : ℝ :=
  ((1 - gX) ^ 2 + 2 * gX * (1 - gX) + gX ^ 2) * h0

theorem hybridIncompatLoad_diff (gX h : ℝ) :
    hybridIncompatLoadXY gX h - hybridIncompatLoadXX gX h = gX * (1 - 2 * h) := by
  unfold hybridIncompatLoadXY hybridIncompatLoadXX
  ring

theorem haldane_rule_xy_load_gt_xx_load {gX h : ℝ} (hgX : 0 < gX) (hh : h < (1 : ℝ) / 2) :
    hybridIncompatLoadXX gX h < hybridIncompatLoadXY gX h := by
  have hdiff := hybridIncompatLoad_diff gX h
  have h1 : 0 < 1 - 2 * h := by linarith
  have h2 : 0 < gX * (1 - 2 * h) := mul_pos hgX h1
  linarith

theorem haldane_rule_codominant_eq (gX : ℝ) :
    hybridIncompatLoadXY gX ((1 : ℝ) / 2) = hybridIncompatLoadXX gX ((1 : ℝ) / 2) := by
  unfold hybridIncompatLoadXY hybridIncompatLoadXX
  ring

theorem haldane_rule_dominant_reverse {gX h : ℝ} (hgX : 0 < gX) (hh : (1 : ℝ) / 2 < h) :
    hybridIncompatLoadXY gX h < hybridIncompatLoadXX gX h := by
  have hdiff := hybridIncompatLoad_diff gX h
  have h1 : 1 - 2 * h < 0 := by linarith
  have h2 : gX * (1 - 2 * h) < 0 := mul_neg_of_pos_of_neg hgX h1
  linarith

theorem haldane_rule_xy_load_strictMono_gX {h g1 g2 : ℝ} (hh : h < (1 : ℝ) / 2) (hg : g1 < g2) :
    hybridIncompatLoadXY g1 h < hybridIncompatLoadXY g2 h := by
  unfold hybridIncompatLoadXY
  nlinarith

theorem turelliOrrLoadXX_eq (gX h0 h1 : ℝ) : turelliOrrLoadXX gX h0 h1 = h0 := by
  unfold turelliOrrLoadXX
  ring

theorem turelliOrrLoad_diff (gX h0 h1 : ℝ) :
    turelliOrrLoadXY gX h0 h1 - turelliOrrLoadXX gX h0 h1 =
      gX * ((1 - gX) * h1 - (2 - gX) * h0) := by
  unfold turelliOrrLoadXY turelliOrrLoadXX
  ring

theorem turelliOrr_xy_gt_xx_iff {gX h0 h1 : ℝ} (hg0 : 0 < gX) (hg1 : gX < 1) (hh1 : 0 < h1) :
    turelliOrrLoadXX gX h0 h1 < turelliOrrLoadXY gX h0 h1 ↔
      h0 / h1 < (1 - gX) / (2 - gX) := by
  have h2g : 0 < 2 - gX := by linarith
  rw [← sub_pos, turelliOrrLoad_diff, mul_pos_iff_of_pos_left hg0, sub_pos,
    div_lt_div_iff₀ hh1 h2g]
  constructor <;> intro h <;> linarith

def migSelRHS (s m p : ℝ) : ℝ := s * p * (1 - p) - m * p

noncomputable def migSelEquil (s m : ℝ) : ℝ := 1 - m / s

noncomputable def migSelSolDiv (s m p0 t : ℝ) : ℝ :=
  let pStar := migSelEquil s m
  (pStar * p0) / (p0 + (pStar - p0) * Real.exp (-(s - m) * t))

noncomputable def migSelSolSwamp (s m p0 t : ℝ) : ℝ :=
  let d := m - s
  (d * p0) / ((d + s * p0) * Real.exp (d * t) - s * p0)

noncomputable def migSelSolCrit (s p0 t : ℝ) : ℝ := p0 / (1 + s * p0 * t)

theorem migSelRHS_factor (s m p : ℝ) : migSelRHS s m p = p * ((s - m) - s * p) := by
  unfold migSelRHS
  ring

theorem migSelEquil_pos_iff {s m : ℝ} (hs : 0 < s) : 0 < migSelEquil s m ↔ m < s := by
  unfold migSelEquil
  rw [sub_pos, div_lt_one hs]

theorem migSelRHS_equil_eq_zero {s m : ℝ} (hs : s ≠ 0) :
    migSelRHS s m (migSelEquil s m) = 0 := by
  unfold migSelRHS migSelEquil
  field_simp [hs]
  ring

theorem migration_selection_divergence_threshold {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) :
    ((∃ p, 0 < p ∧ p ≤ 1 ∧ migSelRHS s m p = 0) ↔ m < s) ∧
      (m < s → ∀ p, 0 < p → migSelRHS s m p = 0 → p = migSelEquil s m) ∧
      (s ≤ m → ∀ p, 0 < p → migSelRHS s m p < 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨p, hp0, -, hp⟩
    rw [migSelRHS_factor] at hp
    have hfac : (s - m) - s * p = 0 := (mul_eq_zero.mp hp).resolve_left hp0.ne'
    nlinarith
  · intro hms
    refine ⟨migSelEquil s m, (migSelEquil_pos_iff hs).mpr hms, ?_, migSelRHS_equil_eq_zero hs.ne'⟩
    unfold migSelEquil
    have hdiv : 0 ≤ m / s := div_nonneg hm hs.le
    linarith
  · intro _ p hp0 hp
    rw [migSelRHS_factor] at hp
    have hfac : (s - m) - s * p = 0 := (mul_eq_zero.mp hp).resolve_left hp0.ne'
    unfold migSelEquil
    have hsne : s ≠ 0 := hs.ne'
    field_simp [hsne]
    linarith
  · intro hsm p hp0
    rw [migSelRHS_factor]
    have hneg : (s - m) - s * p < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hp0 hneg

theorem migSelSolDiv_zero {s m p0 : ℝ} (hs : 0 < s) (hsm : m < s) :
    migSelSolDiv s m p0 0 = p0 := by
  unfold migSelSolDiv
  have hpStar : 0 < migSelEquil s m := (migSelEquil_pos_iff hs).mpr hsm
  have hpStar_ne : migSelEquil s m ≠ 0 := hpStar.ne'
  simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
  exact mul_div_cancel_left₀ p0 hpStar_ne

theorem migSelSolDiv_denom_pos {s m p0 t : ℝ} (hs : 0 < s) (hsm : m < s) (hp0 : 0 < p0)
    (ht : 0 ≤ t) :
    0 < p0 + (migSelEquil s m - p0) * Real.exp (-(s - m) * t) := by
  have hpStar : 0 < migSelEquil s m := (migSelEquil_pos_iff hs).mpr hsm
  have hexp_pos : 0 < Real.exp (-(s - m) * t) := Real.exp_pos _
  have hexp_le : Real.exp (-(s - m) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hdecomp :
      p0 + (migSelEquil s m - p0) * Real.exp (-(s - m) * t) =
        p0 * (1 - Real.exp (-(s - m) * t)) + migSelEquil s m * Real.exp (-(s - m) * t) := by
    ring
  rw [hdecomp]
  have h1 : 0 ≤ p0 * (1 - Real.exp (-(s - m) * t)) := by nlinarith
  have h2 : 0 < migSelEquil s m * Real.exp (-(s - m) * t) := mul_pos hpStar hexp_pos
  linarith

theorem hasDerivAt_migSelSolDiv {s m p0 t : ℝ} (hs : 0 < s) (hsm : m < s) (hp0 : 0 < p0)
    (ht : 0 ≤ t) :
    HasDerivAt (migSelSolDiv s m p0) (migSelRHS s m (migSelSolDiv s m p0 t)) t := by
  have hDpos := migSelSolDiv_denom_pos hs hsm hp0 ht
  have hDne : p0 + (migSelEquil s m - p0) * Real.exp (-(s - m) * t) ≠ 0 := hDpos.ne'
  have hexp :
      HasDerivAt (fun x => Real.exp (-(s - m) * x))
        (Real.exp (-(s - m) * t) * -(s - m)) t := by
    have hlin : HasDerivAt (fun x => -(s - m) * x) (-(s - m)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(s - m))
    exact hlin.exp
  have hden :
      HasDerivAt (fun x => p0 + (migSelEquil s m - p0) * Real.exp (-(s - m) * x))
        ((migSelEquil s m - p0) * (Real.exp (-(s - m) * t) * -(s - m))) t := by
    exact (hexp.const_mul (migSelEquil s m - p0)).const_add p0
  have hquot := HasDerivAt.div (hasDerivAt_const t (migSelEquil s m * p0)) hden hDne
  convert hquot using 1
  · rfl
  · unfold migSelRHS migSelSolDiv
    dsimp only
    have hsstar : s * migSelEquil s m = s - m := by
      unfold migSelEquil
      have hsne : s ≠ 0 := hs.ne'
      field_simp [hsne]
    set pStar := migSelEquil s m
    set e := Real.exp (-(s - m) * t)
    have hDne' : p0 + (pStar - p0) * e ≠ 0 := hDne
    have hm : m = s - s * pStar := by linarith
    field_simp [hDne']
    rw [hm]
    ring

theorem migSelSolDiv_tendsto_equil {s m p0 : ℝ} (hs : 0 < s) (hsm : m < s) (hp0 : 0 < p0) :
    Tendsto (migSelSolDiv s m p0) atTop (𝓝 (migSelEquil s m)) := by
  have _ : 0 < migSelEquil s m := (migSelEquil_pos_iff hs).mpr hsm
  have hlin : Tendsto (fun t => -(s - m) * t) atTop atBot := by
    have hpos : 0 < s - m := sub_pos.mpr hsm
    have hmul : Tendsto (fun t => (s - m) * t) atTop atTop :=
      Tendsto.const_mul_atTop hpos tendsto_id
    have hneg : Tendsto (fun t => -((s - m) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    exact hneg.congr fun t => (neg_mul (s - m) t).symm
  have hexp : Tendsto (fun t => Real.exp (-(s - m) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hden :
      Tendsto (fun t => p0 + (migSelEquil s m - p0) * Real.exp (-(s - m) * t)) atTop (𝓝 p0) := by
    simpa using tendsto_const_nhds.add (hexp.const_mul (migSelEquil s m - p0))
  have hquot :
      Tendsto (migSelSolDiv s m p0) atTop (𝓝 ((migSelEquil s m * p0) / p0)) :=
    tendsto_const_nhds.div hden hp0.ne'
  simpa [mul_div_cancel_right₀ _ hp0.ne'] using hquot

theorem migSelSolSwamp_zero {s m p0 : ℝ} (hms : s < m) :
    migSelSolSwamp s m p0 0 = p0 := by
  unfold migSelSolSwamp
  have hdne : m - s ≠ 0 := (sub_pos.mpr hms).ne'
  simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel_right]
  exact mul_div_cancel_left₀ p0 hdne

theorem migSelSolSwamp_denom_pos {s m p0 t : ℝ} (hs : 0 ≤ s) (hms : s < m) (hp0 : 0 ≤ p0)
    (ht : 0 ≤ t) :
    0 < ((m - s) + s * p0) * Real.exp ((m - s) * t) - s * p0 := by
  have hd : 0 < m - s := sub_pos.mpr hms
  have hexp_ge : 1 ≤ Real.exp ((m - s) * t) := Real.one_le_exp (mul_nonneg hd.le ht)
  have hdecomp :
      ((m - s) + s * p0) * Real.exp ((m - s) * t) - s * p0 =
        (m - s) * Real.exp ((m - s) * t) + s * p0 * (Real.exp ((m - s) * t) - 1) := by
    ring
  rw [hdecomp]
  have h1 : 0 < (m - s) * Real.exp ((m - s) * t) := mul_pos hd (Real.exp_pos _)
  have h2 : 0 ≤ s * p0 * (Real.exp ((m - s) * t) - 1) :=
    mul_nonneg (mul_nonneg hs hp0) (sub_nonneg.mpr hexp_ge)
  linarith

theorem hasDerivAt_migSelSolSwamp {s m p0 t : ℝ} (hs : 0 ≤ s) (hms : s < m) (hp0 : 0 ≤ p0)
    (ht : 0 ≤ t) :
    HasDerivAt (migSelSolSwamp s m p0) (migSelRHS s m (migSelSolSwamp s m p0 t)) t := by
  have hDpos := migSelSolSwamp_denom_pos hs hms hp0 ht
  have hDne : ((m - s) + s * p0) * Real.exp ((m - s) * t) - s * p0 ≠ 0 := hDpos.ne'
  have hexp :
      HasDerivAt (fun x => Real.exp ((m - s) * x))
        (Real.exp ((m - s) * t) * (m - s)) t := by
    have hlin : HasDerivAt (fun x => (m - s) * x) (m - s) t := by
      simpa using (hasDerivAt_id t).const_mul (m - s)
    exact hlin.exp
  have hden :
      HasDerivAt (fun x => ((m - s) + s * p0) * Real.exp ((m - s) * x) - s * p0)
        (((m - s) + s * p0) * (Real.exp ((m - s) * t) * (m - s))) t := by
    exact (hexp.const_mul ((m - s) + s * p0)).sub_const (s * p0)
  have hquot := HasDerivAt.div (hasDerivAt_const t ((m - s) * p0)) hden hDne
  convert hquot using 1
  · rfl
  · unfold migSelRHS migSelSolSwamp
    field_simp [hDne]
    ring

theorem migSelSolSwamp_tendsto_zero {s m p0 : ℝ} (hs : 0 ≤ s) (hms : s < m) (hp0 : 0 ≤ p0) :
    Tendsto (migSelSolSwamp s m p0) atTop (𝓝 0) := by
  have hd : 0 < m - s := sub_pos.mpr hms
  have hc : 0 < (m - s) + s * p0 := by nlinarith
  have hlin : Tendsto (fun t => (m - s) * t) atTop atTop :=
    Tendsto.const_mul_atTop hd tendsto_id
  have hexp : Tendsto (fun t => Real.exp ((m - s) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hden :
      Tendsto (fun t => ((m - s) + s * p0) * Real.exp ((m - s) * t) - s * p0) atTop atTop :=
    (Tendsto.const_mul_atTop hc hexp).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden

theorem migSelSolCrit_zero (s p0 : ℝ) : migSelSolCrit s p0 0 = p0 := by
  unfold migSelSolCrit
  simp

theorem hasDerivAt_migSelSolCrit {s p0 t : ℝ} (hs : 0 < s) (hp0 : 0 < p0) (ht : 0 ≤ t) :
    HasDerivAt (migSelSolCrit s p0) (migSelRHS s s (migSelSolCrit s p0 t)) t := by
  have hDpos : 0 < 1 + s * p0 * t := by
    have hspt : 0 ≤ s * p0 * t := mul_nonneg (mul_nonneg hs.le hp0.le) ht
    linarith
  have hDne : 1 + s * p0 * t ≠ 0 := hDpos.ne'
  have hden : HasDerivAt (fun x => 1 + s * p0 * x) (s * p0) t := by
    have hlin : HasDerivAt (fun x => s * p0 * x) (s * p0) t := by
      simpa using (hasDerivAt_id t).const_mul (s * p0)
    exact hlin.const_add 1
  have hquot := HasDerivAt.div (hasDerivAt_const t p0) hden hDne
  convert hquot using 1
  · rfl
  · unfold migSelRHS migSelSolCrit
    field_simp [hDne]
    ring

theorem migSelSolCrit_tendsto_zero {s p0 : ℝ} (hs : 0 < s) (hp0 : 0 < p0) :
    Tendsto (migSelSolCrit s p0) atTop (𝓝 0) := by
  have hsp : 0 < s * p0 := mul_pos hs hp0
  have hlin : Tendsto (fun t => s * p0 * t) atTop atTop :=
    Tendsto.const_mul_atTop hsp tendsto_id
  have hden : Tendsto (fun t => 1 + s * p0 * t) atTop atTop :=
    tendsto_const_nhds.add_atTop hlin
  exact tendsto_const_nhds.div_atTop hden

end HaldaneSpeciation

section FelsensteinHansenMacro

def bmTipCov (σSq sharedLen : ℝ) : ℝ := σSq * sharedLen

def picVariance (σSq v1 v2 : ℝ) : ℝ := σSq * (v1 + v2)

noncomputable def picContrast (σSq v1 v2 x1 x2 : ℝ) : ℝ :=
  (x1 - x2) / Real.sqrt (picVariance σSq v1 v2)

def bmTree3Cov (σSq vr v0 v1 v2 v3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => σSq * (vr + v0 + v1)
  | 1, 1 => σSq * (vr + v0 + v2)
  | 2, 2 => σSq * (vr + v3)
  | 0, 1 | 1, 0 => σSq * (vr + v0)
  | 0, 2 | 2, 0 | 1, 2 | 2, 1 => σSq * vr

def bmLinearCov (V : Fin 3 → Fin 3 → ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, a i * V i j * b j

def picRawWeights1 : Fin 3 → ℝ := ![1, -1, 0]

noncomputable def picStdWeights1 (σSq v1 v2 : ℝ) : Fin 3 → ℝ :=
  fun i => picRawWeights1 i / Real.sqrt (picVariance σSq v1 v2)

noncomputable def picEffectiveStem (v0 v1 v2 : ℝ) : ℝ :=
  v0 + v1 * v2 / (v1 + v2)

noncomputable def picRawWeights2 (v1 v2 : ℝ) : Fin 3 → ℝ :=
  ![v2 / (v1 + v2), v1 / (v1 + v2), -1]

noncomputable def picVariance2 (σSq v0 v1 v2 v3 : ℝ) : ℝ :=
  σSq * (picEffectiveStem v0 v1 v2 + v3)

noncomputable def picStdWeights2 (σSq v0 v1 v2 v3 : ℝ) : Fin 3 → ℝ :=
  fun i => picRawWeights2 v1 v2 i / Real.sqrt (picVariance2 σSq v0 v1 v2 v3)

private theorem bmLinearCov_div (V : Fin 3 → Fin 3 → ℝ) (a b : Fin 3 → ℝ) (c d : ℝ) :
    bmLinearCov V (fun i => a i / c) (fun i => b i / d) = bmLinearCov V a b / (c * d) := by
  simp only [bmLinearCov, Fin.sum_univ_three]
  ring

theorem pic_raw_contrast1_var (σSq vr v0 v1 v2 v3 : ℝ) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3) picRawWeights1 picRawWeights1 =
      picVariance σSq v1 v2 := by
  simp only [bmLinearCov, Fin.sum_univ_three, bmTree3Cov, picRawWeights1, picVariance,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem pic_standardized_variance_eq_one {σSq vr v0 v1 v2 v3 : ℝ}
    (hσ : 0 < σSq) (hv1 : 0 < v1) (hv2 : 0 < v2) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3)
      (picStdWeights1 σSq v1 v2) (picStdWeights1 σSq v1 v2) = 1 := by
  have hpos : 0 < picVariance σSq v1 v2 := mul_pos hσ (add_pos hv1 hv2)
  unfold picStdWeights1
  rw [bmLinearCov_div, pic_raw_contrast1_var, Real.mul_self_sqrt hpos.le,
    div_self hpos.ne']

theorem pic_raw_contrast2_var {σSq vr v0 v1 v2 v3 : ℝ} (hsum : v1 + v2 ≠ 0) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3)
      (picRawWeights2 v1 v2) (picRawWeights2 v1 v2) = picVariance2 σSq v0 v1 v2 v3 := by
  simp only [bmLinearCov, Fin.sum_univ_three, bmTree3Cov, picRawWeights2, picVariance2,
    picEffectiveStem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hsum]
  ring

theorem pic_contrast2_standardized_variance_eq_one {σSq vr v0 v1 v2 v3 : ℝ}
    (hσ : 0 < σSq) (hv0 : 0 ≤ v0) (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3)
      (picStdWeights2 σSq v0 v1 v2 v3) (picStdWeights2 σSq v0 v1 v2 v3) = 1 := by
  have hsum_pos : 0 < v1 + v2 := add_pos hv1 hv2
  have hstem : 0 < picEffectiveStem v0 v1 v2 := by
    unfold picEffectiveStem
    have hfrac : 0 < v1 * v2 / (v1 + v2) := div_pos (mul_pos hv1 hv2) hsum_pos
    linarith
  have hpos : 0 < picVariance2 σSq v0 v1 v2 v3 := mul_pos hσ (add_pos hstem hv3)
  unfold picStdWeights2
  rw [bmLinearCov_div, pic_raw_contrast2_var hsum_pos.ne',
    Real.mul_self_sqrt hpos.le, div_self hpos.ne']

theorem pic_raw_contrasts_uncorrelated {σSq vr v0 v1 v2 v3 : ℝ} (hsum : v1 + v2 ≠ 0) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3)
      picRawWeights1 (picRawWeights2 v1 v2) = 0 := by
  simp only [bmLinearCov, Fin.sum_univ_three, bmTree3Cov, picRawWeights1, picRawWeights2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hsum]
  ring

theorem pic_contrasts_uncorrelated {σSq vr v0 v1 v2 v3 : ℝ} (hsum : v1 + v2 ≠ 0) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3)
      (picStdWeights1 σSq v1 v2) (picStdWeights2 σSq v0 v1 v2 v3) = 0 := by
  unfold picStdWeights1 picStdWeights2
  rw [bmLinearCov_div, pic_raw_contrasts_uncorrelated hsum, zero_div]

theorem pic_weights_unique_orthogonal {σSq vr v0 v1 v2 v3 w : ℝ}
    (hσ : 0 < σSq) (hsum : v1 + v2 ≠ 0) :
    bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3) picRawWeights1 ![w, 1 - w, -1] = 0 ↔
      w = v2 / (v1 + v2) := by
  have hlhs :
      bmLinearCov (bmTree3Cov σSq vr v0 v1 v2 v3) picRawWeights1 ![w, 1 - w, -1] =
        σSq * (w * (v1 + v2) - v2) := by
    simp only [bmLinearCov, Fin.sum_univ_three, bmTree3Cov, picRawWeights1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [hlhs, mul_eq_zero, or_iff_right hσ.ne', sub_eq_zero, eq_div_iff hsum]

noncomputable def ouMean (α θ x0 t : ℝ) : ℝ :=
  θ + (x0 - θ) * Real.exp (-α * t)

noncomputable def ouVar (α σSq v0 t : ℝ) : ℝ :=
  σSq / (2 * α) + (v0 - σSq / (2 * α)) * Real.exp (-2 * α * t)

noncomputable def ouCov (α σSq tShared t1 t2 : ℝ) : ℝ :=
  (σSq / (2 * α)) * Real.exp (-α * (t1 + t2)) * (1 - Real.exp (-2 * α * tShared))

noncomputable def ouStationaryCov (α σSq d : ℝ) : ℝ :=
  (σSq / (2 * α)) * Real.exp (-α * d)

def bmVar (σSq v0 t : ℝ) : ℝ := v0 + σSq * t

noncomputable def ouHalfLife (α : ℝ) : ℝ := Real.log 2 / α

theorem ouMean_zero (α θ x0 : ℝ) : ouMean α θ x0 0 = x0 := by
  simp [ouMean]

theorem hasDerivAt_ouMean (α θ x0 t : ℝ) :
    HasDerivAt (ouMean α θ x0) (-α * (ouMean α θ x0 t - θ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -α * s) (-α * 1) t :=
    (hasDerivAt_id t).const_mul (-α)
  have h2 : HasDerivAt (ouMean α θ x0)
      ((x0 - θ) * (Real.exp (-α * t) * (-α * 1))) t :=
    (h1.exp.const_mul (x0 - θ)).const_add θ
  refine h2.congr_deriv ?_
  simp only [ouMean]
  ring

theorem ouMean_tendsto_theta {α : ℝ} (hα : 0 < α) (θ x0 : ℝ) :
    Tendsto (ouMean α θ x0) atTop (𝓝 θ) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hlim : Tendsto (ouMean α θ x0) atTop (𝓝 (θ + (x0 - θ) * 0)) :=
    (hexp.const_mul (x0 - θ)).const_add θ
  simpa using hlim

theorem ouVar_zero (α σSq v0 : ℝ) : ouVar α σSq v0 0 = v0 := by
  simp [ouVar]

theorem hasDerivAt_ouVar {α : ℝ} (hα : α ≠ 0) (σSq v0 t : ℝ) :
    HasDerivAt (ouVar α σSq v0) (-2 * α * ouVar α σSq v0 t + σSq) t := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * α * s) (-2 * α * 1) t :=
    (hasDerivAt_id t).const_mul (-2 * α)
  have h2 : HasDerivAt (ouVar α σSq v0)
      ((v0 - σSq / (2 * α)) * (Real.exp (-2 * α * t) * (-2 * α * 1))) t :=
    (h1.exp.const_mul (v0 - σSq / (2 * α))).const_add (σSq / (2 * α))
  refine h2.congr_deriv ?_
  simp only [ouVar]
  field_simp [hα]
  ring

theorem ouVar_tendsto_stationary {α : ℝ} (hα : 0 < α) (σSq v0 : ℝ) :
    Tendsto (ouVar α σSq v0) atTop (𝓝 (σSq / (2 * α))) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * α < 0))
  have hlim : Tendsto (ouVar α σSq v0) atTop (𝓝 (σSq / (2 * α) + (v0 - σSq / (2 * α)) * 0)) :=
    (hexp.const_mul (v0 - σSq / (2 * α))).const_add (σSq / (2 * α))
  simpa using hlim

theorem ouVar_from_zero_lt_stationary {α σSq t : ℝ}
    (hα : 0 < α) (hσ : 0 < σSq) (ht : 0 ≤ t) :
    ouVar α σSq 0 t < σSq / (2 * α) := by
  have _ : 0 ≤ t := ht
  have hstat : 0 < σSq / (2 * α) := div_pos hσ (by linarith)
  have hexp : 0 < Real.exp (-2 * α * t) := Real.exp_pos _
  have hprod : 0 < σSq / (2 * α) * Real.exp (-2 * α * t) := mul_pos hstat hexp
  have hrew : ouVar α σSq 0 t = σSq / (2 * α) - σSq / (2 * α) * Real.exp (-2 * α * t) := by
    unfold ouVar
    ring
  linarith

theorem ouVar_from_zero_le_bmVar {α σSq t : ℝ}
    (hα : 0 < α) (hσ : 0 < σSq) (ht : 0 ≤ t) :
    ouVar α σSq 0 t ≤ bmVar σSq 0 t := by
  have _ : 0 ≤ t := ht
  have hstat : 0 < σSq / (2 * α) := div_pos hσ (by linarith)
  have hexp : 1 - Real.exp (-2 * α * t) ≤ 2 * α * t := by
    have h := Real.add_one_le_exp (-2 * α * t)
    linarith
  have hmul : σSq / (2 * α) * (1 - Real.exp (-2 * α * t)) ≤ σSq / (2 * α) * (2 * α * t) :=
    mul_le_mul_of_nonneg_left hexp hstat.le
  have h2α : 2 * α ≠ 0 := by linarith
  have hrew : σSq / (2 * α) * (2 * α * t) = σSq * t := by
    field_simp [h2α]
  have hou : ouVar α σSq 0 t = σSq / (2 * α) * (1 - Real.exp (-2 * α * t)) := by
    simp only [ouVar]
    ring
  rw [hou, bmVar, zero_add]
  linarith

theorem bm_var_unbounded_vs_ou_bounded {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq) :
    (∀ t, 0 ≤ t → ouVar α σSq 0 t < σSq / (2 * α)) ∧ Tendsto (bmVar σSq 0) atTop atTop := by
  refine ⟨fun t ht => ouVar_from_zero_lt_stationary hα hσ ht, ?_⟩
  have hbm : bmVar σSq 0 = fun t => σSq * t := by
    funext t
    simp [bmVar]
  rw [hbm]
  exact tendsto_id.const_mul_atTop hσ

theorem ouStationaryCov_halfLife {α : ℝ} (hα : α ≠ 0) (σSq : ℝ) :
    ouStationaryCov α σSq (ouHalfLife α) = (σSq / (2 * α)) / 2 := by
  unfold ouStationaryCov ouHalfLife
  have harg : -α * (Real.log 2 / α) = -Real.log 2 := by
    field_simp [hα]
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

theorem ouStationaryCov_tendsto_zero {α : ℝ} (hα : 0 < α) (σSq : ℝ) :
    Tendsto (ouStationaryCov α σSq) atTop (𝓝 0) := by
  have hexp : Tendsto (fun d : ℝ => Real.exp (-α * d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hlim : Tendsto (ouStationaryCov α σSq) atTop (𝓝 (σSq / (2 * α) * 0)) :=
    hexp.const_mul (σSq / (2 * α))
  simpa using hlim

theorem ouCov_le_stationary {α σSq tShared t1 t2 : ℝ}
    (hα : 0 < α) (hσ : 0 < σSq) (ht : 0 ≤ tShared) :
    ouCov α σSq tShared t1 t2 ≤ ouStationaryCov α σSq (t1 + t2) := by
  have _ : 0 ≤ tShared := ht
  have hstat : 0 ≤ ouStationaryCov α σSq (t1 + t2) :=
    mul_nonneg (div_pos hσ (by linarith)).le (Real.exp_pos _).le
  have hfac : 1 - Real.exp (-2 * α * tShared) ≤ 1 := by
    linarith [Real.exp_pos (-2 * α * tShared)]
  have hmul : ouStationaryCov α σSq (t1 + t2) * (1 - Real.exp (-2 * α * tShared)) ≤
      ouStationaryCov α σSq (t1 + t2) * 1 :=
    mul_le_mul_of_nonneg_left hfac hstat
  simpa [ouCov, ouStationaryCov] using hmul

theorem molecular_macro_rational_witness :
    (2 * (100 : ℚ) * (1 / 1000000) * (1 / (2 * 100)) = (1 / 1000000 : ℚ)) ∧
    (2 * (10000 : ℚ) * (1 / 1000000) * (1 / (2 * 10000)) = (1 / 1000000 : ℚ)) ∧
    (1 + (2 : ℚ) * (1 / 2) = 2) ∧ ((1 : ℚ) < 2) ∧
    (2 * (1 - (1 / 5 : ℚ)) * (1 / 10) + (1 / 5) = 9 / 25) ∧
    (2 * (1 - (1 / 5 : ℚ)) * (1 / 10) + 2 * (1 / 5) * (1 / 10) = 5 / 25) ∧
    ((5 / 25 : ℚ) < 9 / 25) ∧
    ((1 - (1 / 5 : ℚ)) / (2 - (1 / 5)) = 4 / 9) ∧
    (1 - ((1 / 25 : ℚ) / (1 / 10)) = 3 / 5) ∧
    ((3 : ℚ) + 6 = 9) ∧ (2 + (3 * 6 : ℚ) / (3 + 6) = 4) ∧ (4 + (5 : ℚ) = 9) ∧
    ((3 : ℚ) * (6 / 9) - 6 * (3 / 9) = 0) ∧
    ((3 : ℚ) / (2 * (1 / 2)) = 3) := by
  decide +kernel

end FelsensteinHansenMacro

end Rhone.Statistics.Phylogenetics
