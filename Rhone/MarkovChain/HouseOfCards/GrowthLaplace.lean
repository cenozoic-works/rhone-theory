/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteLaws.BernoulliLaplaceFactor
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDAtomLaplace
public import Rhone.MarkovChain.HouseOfCards.OptimumCountCovariance
public import Rhone.MarkovChain.HouseOfCards.GrowthLaplaceCountSurvival

/-! # The actual census row has a Laplace comparison with a growth cap -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁

theorem census_growth_laplaceCountTest_expect_le (M : ℝ)
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (htop : ∀ j, h j ≤ h none)
    (t : ℝ) (ht : 0 ≤ t) (hδt : t * (b / (h none) ^ 2) ≤ 1)
    (hηt : (b * u * (b / (h none) ^ 2) ^ 2 / 8) * t ≤ 1) (x : CensusRoster N A)
    (hmean : (C).expect (fun y => (N : ℝ) * weightedOptimumFrequency h y) x ≤
      M * ((N : ℝ) * weightedOptimumFrequency h x)) :
    let η := b * u * (b / (h none) ^ 2) ^ 2 / 8
    let F (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
    (C).expect (fun y => laplaceCountTest t (F y)) x ≤
      laplaceCountTest (growthLaplaceCountRateStep M η t) (F x) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let δ := b / (h none) ^ 2
  let η := b*u*δ^2/8
  let F := weightedDrawCount (I := Fin N) h none
  let q := mutationSelection ν a S u (censusFrequency x)
  let p := q none
  let μ := iidExpect q F
  have hq := mutationSelection_prob ν a S u _ hν₀ hν hu₀ hu₁
    (censusFrequency_nonneg x) (censusFrequency_sum hN x)
  have hp : 0 ≤ p := hq.1 _
  have hp' : p ≤ 1-u := censusChild_optimum_le ν a S u hN hu₁ x
  have hp₁ : p ≤ 1 := hp'.trans (sub_le_self _ hu₀)
  have hδ : 0 ≤ δ := div_nonneg hb.le (sq_nonneg _)
  have hm : μ ≤ M * F x := by
    simp_rw [← weightedDrawCount_none_eq hN h] at hmean
    exact hmean
  have hcnt : b * μ ≤ (N : ℝ) * p := by
    have hraw := iidExpect_drawCount (I := Fin N) q hq.2 none
    rw [Fintype.card_fin] at hraw
    change b * iidExpect q F ≤ _
    rw [← hraw, ← iidExpect_const_mul]
    exact iidExpect_mono q hq.1 _ _ fun y => by
      rw [mul_comm b]
      exact (le_div_iff₀ hb).mp (weightedDrawCount_bounds h none b hb hl htop y).2.2
  have hvariance : b*u*μ ≤ (N : ℝ)*p*(1-p) := calc
    _ = u*(b*μ) := by ring
    _ ≤ u*((N : ℝ)*p) := mul_le_mul_of_nonneg_left hcnt hu₀
    _ ≤ _ := by
      rw [mul_comm u]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) hp)
  have hlap := iidExpect_exp_neg_ge_of_atom_slope q hq.1 hq.2 none t δ ht hδ F
    (fun y i => weightedDrawCount_taggedUpdate_ge h none b hb hl htop y i)
  have hfac := bernoulli_centeredLaplace_ge hp hp₁ (mul_nonneg ht hδ) hδt
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hfac N
  have hgain : η * t^2 * μ ≤ (N : ℝ) * (p*(1-p)*(t*δ) ^ 2/8) := by
    calc
      _ = (b*u*μ)*(t*δ) ^ 2/8 := by unfold η; ring
      _ ≤ ((N : ℝ)*p*(1-p))*(t*δ) ^ 2/8 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hvariance (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hrate : 0 ≤ laplaceCountRateStep η t := by
    unfold laplaceCountRateStep
    rw [show t - η*t^2 = t*(1-η*t) by ring]
    exact mul_nonneg ht (sub_nonneg.mpr hηt)
  have hcomparison : Real.exp (-(growthLaplaceCountRateStep M η t * F x)) ≤
      iidExpect q (fun y => Real.exp (-(t * F y))) := calc
    _ ≤ Real.exp (-(laplaceCountRateStep η t * μ)) :=
      Real.exp_le_exp.mpr (neg_le_neg (by
        unfold growthLaplaceCountRateStep
        rw [mul_comm M, mul_assoc]
        exact mul_le_mul_of_nonneg_left hm hrate))
    _ ≤ Real.exp ((N : ℝ)*(p*(1-p)*(t*δ) ^ 2/8) - t*μ) := by
      apply Real.exp_le_exp.mpr
      unfold laplaceCountRateStep
      nlinarith only [hgain]
    _ = Real.exp (p*(1-p)*(t*δ) ^ 2/8)^N * Real.exp (-(t*μ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hlap
  dsimp only
  simp_rw [← weightedDrawCount_none_eq hN h]
  change iidExpect q (fun y => 1 - Real.exp (-(t * F y))) ≤
    1 - Real.exp (-(growthLaplaceCountRateStep M η t * F x))
  rw [iidExpect_sub, iidExpect_const q hq.2]
  exact sub_le_sub_left hcomparison _

theorem census_survival_le_of_weightedCount_growth
    (h : Option A → ℝ) (b : ℝ) (hb : 0 < b) (hl : ∀ j, b ≤ h j) (htop : ∀ j, h j ≤ h none)
    (M a₀ : ℝ) (hM : 1 ≤ M) (ha₀ : 0 < a₀) (hu : 0 < u)
    (hδa : a₀ * (b / (h none) ^ 2) ≤ 1)
    (hsmall : 2 * (b * u * (b / (h none) ^ 2) ^ 2 / 8) * a₀ < 1)
    (hedge : M * (1 - (b * u * (b / (h none) ^ 2) ^ 2 / 8) * a₀) ≤ 1)
    (hmean : ∀ x, (C).expect (fun y => (N : ℝ) * weightedOptimumFrequency h y) x ≤
      M * ((N : ℝ) * weightedOptimumFrequency h x))
    (t : ℕ) (x : CensusRoster N A) :
    let η := b * u * (b / (h none) ^ 2) ^ 2 / 8
    (C).survival (optimumFree N A) t x ≤
      (M ^ t * ((N : ℝ) * weightedOptimumFrequency h x)) /
        (laplaceCountTest a₀ (1 / h none) * (1 / a₀ + η * (t : ℝ))) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let δ := b / (h none) ^ 2
  let η := b * u * δ ^ 2 / 8
  let f (y : CensusRoster N A) := (N : ℝ) * weightedOptimumFrequency h y
  have hB : 0 < h none := hb.trans_le (hl _)
  have hδ : 0 < δ := div_pos hb (sq_pos_of_pos hB)
  have hη : 0 < η := div_pos (mul_pos (mul_pos hb hu) (pow_pos hδ _)) (by norm_num)
  have hf (y : CensusRoster N A) : 0 ≤ f y ∧ (censusCount y none : ℝ) / h none ≤ f y := by
    dsimp only [f]
    rw [← weightedDrawCount_none_eq hN, ← drawCount_none_eq_censusCount]
    exact ⟨(weightedDrawCount_bounds h none b hb hl htop y).1,
      (weightedDrawCount_bounds h none b hb hl htop y).2.1⟩
  have hlive (y : CensusRoster N A) (hy : y ∈ (optimumFree N A)ᶜ) : 1 / h none ≤ f y := by
    have hf' := censusFrequency_optimum_pos_of_live hN ⟨y, hy⟩
    rw [censusFrequency_eq_count] at hf'
    have hc : 0 < censusCount y none := by
      exact_mod_cast ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mp hf')
    have hc' : (1 : ℝ) ≤ censusCount y none := by exact_mod_cast hc
    exact (div_le_div_of_nonneg_right hc' hB.le).trans (hf y).2
  have hstep (r : ℝ) (ha : 0 < r) (ha' : r ≤ a₀) (y : CensusRoster N A) :
      (C).expect (fun z => laplaceCountTest r (f z)) y ≤
        laplaceCountTest (growthLaplaceCountRateStep M η r) (f y) := by
    have hδa' : r * δ ≤ 1 := (mul_le_mul_of_nonneg_right ha' hδ.le).trans hδa
    have hηa : η * r ≤ 1 := by
      have h₁ := mul_le_mul_of_nonneg_left ha' hη.le
      change 2 * η * a₀ < 1 at hsmall
      nlinarith only [h₁, hsmall]
    exact census_growth_laplaceCountTest_expect_le ν a S u hν₀ hν hu₀ hu₁ hN M
      h b hb hl htop r ha.le hδa' hηa y (hmean y)
  exact FinChain.survival_le_count_div_of_growth_laplace (C) (optimumFree N A)
    f (fun y => (hf y).1) (1 / h none) M a₀ η (div_pos one_pos hB)
    hM ha₀ hη hsmall hedge hlive hstep t x

end Rhone.MarkovChain.HouseOfCards
