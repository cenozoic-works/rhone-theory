/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.VariableSizeWatterson

/-!
# Identifying a two-epoch history from pair and three-copy singleton means

Source: griffiths_tavare1994, sec. 2; polanski_kimmel2003, eq. (1). -/

@[expose] public section

namespace Rhone.Statistics.VariableSizeWatterson

open MeasureTheory Finset Coalescent
open scoped NNReal

noncomputable def pairAndSingleton (θ : ℝ≥0) (τ u v : ℝ) : ℝ × ℝ :=
  let ν := piecewiseSize 1 (changeTimes τ) (epochSizes u v)
  (∫ x, markedKingmanWatterson 2 x ∂variableSizeMarkedLaw 2 ν θ,
   ∫ x, markedKingmanSfs 3 1 x ∂variableSizeMarkedLaw 3 ν θ)

theorem three_singleton_mean {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (θ : ℝ≥0) :
    ∫ x, markedKingmanSfs 3 1 x
        ∂variableSizeMarkedLaw 3 (piecewiseSize 1 (changeTimes τ) (epochSizes u v)) θ =
      (θ : ℝ) / 4 * (3 * (u + (v - u) * Real.exp (-(τ / u))) +
        (u + (v - u) * Real.exp (-(τ / u)) ^ 3)) := by
  have h := two_epoch_schedule hτ hu hv
  rw [variableSizeMarkedLaw_piecewise_sfs_mean h (by decide) (by decide) θ]
  have hi : Icc (2 : ℕ) 3 = {2, 3} := by decide
  have he : Real.exp (-(3 * (τ / u))) = Real.exp (-(τ / u)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  norm_num [piecewiseExpSfs, piecewiseLevelTime, hi, lineageCoeff, coalRate, subtendProb,
    epochIntensity, changeTimes, epochSizes, Nat.factorial, Nat.choose]
  rw [he]
  ring

private theorem two_clock_values_injective {u w v z y : ℝ} (huv : u ≠ v)
    (hz : 0 < z) (hz1 : z < 1) (hy : 0 < y)
    (h1 : u + (v - u) * z = w + (v - w) * y)
    (h3 : u + (v - u) * z ^ 3 = w + (v - w) * y ^ 3) : z = y ∧ u = w := by
  have hn : v - (u + (v - u) * z) ≠ 0 := by
    rw [show v - (u + (v - u) * z) = (v - u) * (1 - z) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr huv.symm) (sub_pos.mpr hz1).ne'
  have hprod : (v - (u + (v - u) * z)) * (1 + z + z ^ 2) =
      (v - (u + (v - u) * z)) * (1 + y + y ^ 2) := by
    conv_rhs => rw [h1]
    linear_combination -h3
  have hmono := mul_left_cancel₀ hn hprod
  have hzprod : (z - y) * (1 + z + y) = 0 := by linarith only [hmono]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hzprod).resolve_right (by positivity))
  subst y
  have huprod : (u - w) * (1 - z) = 0 := by linarith only [h1]
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp huprod).resolve_right (sub_pos.mpr hz1).ne')⟩

theorem pair_and_singleton_identify {τ τ' u w v : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ')
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (huv : u ≠ v) (θ : ℝ≥0)
    (hθ : 0 < (θ : ℝ)) :
    pairAndSingleton θ τ u v = pairAndSingleton θ τ' w v ↔ τ = τ' ∧ u = w := by
  constructor
  · intro hp
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    simp only [pairAndSingleton, pair_watterson_mean hτ hu hv,
      pair_watterson_mean hτ' hw hv] at hp1
    simp only [pairAndSingleton, three_singleton_mean hτ hu hv θ,
      three_singleton_mean hτ' hw hv θ] at hp2
    have h1 := mul_left_cancel₀ hθ.ne' hp1
    have h2 := mul_left_cancel₀ (show (θ : ℝ) / 4 ≠ 0 by positivity) hp2
    obtain ⟨hz, huw⟩ := two_clock_values_injective huv (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hτ hu))) (Real.exp_pos _) h1
      (by linarith only [h1, h2])
    subst w
    have ht := Real.exp_injective hz
    exact ⟨by simpa only [neg_inj, div_left_inj' hu.ne'] using ht, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem two_contractions_same_pair_distinct_singletons (θ : ℝ≥0) :
    pairAndSingleton θ (Real.log 2) (1/2) 1 =
      (5 * (θ : ℝ) / 8, 305 * (θ : ℝ) / 512) ∧
    pairAndSingleton θ (Real.log 2 / 4) (1/4) 1 =
      (5 * (θ : ℝ) / 8, 71 * (θ : ℝ) / 128) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e₁ : Real.exp (-(Real.log 2 / (1 / 2))) = (1 / 4 : ℝ) := by
    rw [show -(Real.log 2 / (1 / 2)) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have e₂ : Real.exp (-((Real.log 2 / 4) / (1 / 4))) = (1 / 2 : ℝ) := by
    rw [show -((Real.log 2 / 4) / (1 / 4)) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  constructor
  · apply Prod.ext
    · exact half_size_log_two_mean θ
    · change (∫ x, markedKingmanSfs 3 1 x ∂_) = _
      rw [three_singleton_mean ht (by norm_num) (by norm_num) θ, e₁]
      ring
  · apply Prod.ext
    · change (∫ x, markedKingmanWatterson 2 x ∂_) = _
      rw [pair_watterson_mean (div_pos ht (by norm_num)) (by norm_num) (by norm_num) θ, e₂]
      ring
    · change (∫ x, markedKingmanSfs 3 1 x ∂_) = _
      rw [three_singleton_mean (div_pos ht (by norm_num)) (by norm_num) (by norm_num) θ, e₂]
      ring

theorem free_ancestral_size_same_observations (θ : ℝ≥0) :
    pairAndSingleton θ ((2/3) * Real.log 2) (2/3) (4/3) = ((θ : ℝ), 15 * (θ : ℝ) / 16) ∧
    pairAndSingleton θ ((23/32) * Real.log 3) (23/32) (25/16) = ((θ : ℝ), 15 * (θ : ℝ) / 16) := by
  have hz (u k : ℝ) (hu : 0 < u) (hk : 0 < k) :
      Real.exp (-(u * Real.log k / u)) = 1 / k := by
    rw [mul_div_cancel_left₀ _ hu.ne', Real.exp_neg, Real.exp_log hk, one_div]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · dsimp only [pairAndSingleton]
    rw [pair_watterson_mean (u := 2/3) (v := 4/3) (τ := (2/3) * Real.log 2)
        (mul_pos (by norm_num) hlog2) (by norm_num) (by norm_num) θ,
      three_singleton_mean (u := 2/3) (v := 4/3) (τ := (2/3) * Real.log 2)
        (mul_pos (by norm_num) hlog2) (by norm_num) (by norm_num) θ,
      hz (2/3) 2 (by norm_num) (by norm_num)]
    congr 1 <;> ring
  · dsimp only [pairAndSingleton]
    rw [pair_watterson_mean (u := 23/32) (v := 25/16) (τ := (23/32) * Real.log 3)
        (mul_pos (by norm_num) hlog3) (by norm_num) (by norm_num) θ,
      three_singleton_mean (u := 23/32) (v := 25/16) (τ := (23/32) * Real.log 3)
        (mul_pos (by norm_num) hlog3) (by norm_num) (by norm_num) θ,
      hz (23/32) 3 (by norm_num) (by norm_num)]
    congr 1 <;> ring

end Rhone.Statistics.VariableSizeWatterson
