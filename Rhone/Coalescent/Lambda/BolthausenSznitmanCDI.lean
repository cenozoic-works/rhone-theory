/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.CDILambdaNecessity
public import Rhone.Coalescent.Lambda.DecreaseRates
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.PSeries

/-! # Divergence of the Bolthausen-Sznitman reciprocal criterion -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Set Filter ExchangeablePartition
open scoped ENNReal NNReal

/-- Source: berestycki2009, eq. (66), p. 76; mathlib4_2026_projective. -/
theorem decreaseRate_lebesgue_two_pow_le (n : ℕ) :
    decreaseRate (lambdaRate (volume.restrict (Icc 0 1))) (2 ^ n) ≤
      (2 : ℝ) ^ n * (n + 1) := by
  have hsum (b : ℕ) : (∑ k ∈ Finset.Icc 2 b, 1 / (k : ℝ)) ≤ (harmonic b : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k _ _
      positivity
  have hh := harmonic_le_one_add_log (2 ^ n)
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hh
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hb : (harmonic (2 ^ n) : ℝ) ≤ n + 1 := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  rw [decreaseRate_lebesgue, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((hsum _).trans hb) (by positivity)

/-- Source: berestycki2009, Cor. 3.2, p. 79; mathlib4_2026_projective. -/
theorem not_summable_reciprocal_decreaseRate_lebesgue :
    ¬ Summable (fun b : ℕ => 1 /
      decreaseRate (lambdaRate (volume.restrict (Icc 0 1))) b) := by
  let Λ : Measure ℝ := volume.restrict (Icc 0 1)
  let γ : ℕ → ℝ := decreaseRate (lambdaRate Λ)
  have hΛ : Λ (Icc 0 1) ≠ ⊤ := by simp [Λ, Real.volume_Icc]
  have hpos (b : ℕ) (hb : 2 ≤ b) : 0 < γ b := by
    apply (decreaseRate_lambda_pos_iff Λ hΛ b hb).mpr
    simp [Λ, Real.volume_Icc]
  intro hs
  have hmono : ∀ᶠ b : ℕ in atTop, (γ (b + 1))⁻¹ ≤ (γ b)⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with b hb
    exact inv_anti₀ (hpos b hb) (decreaseRate_mono Λ hΛ (by omega) (by omega))
  have hn : ∀ᶠ b : ℕ in atTop, 0 ≤ (γ b)⁻¹ :=
    Eventually.of_forall fun b => inv_nonneg.mpr (decreaseRate_lambda_nonneg Λ b)
  have hc : Summable (fun n : ℕ => (2 : ℝ)^n * (γ (2^n))⁻¹) :=
    (summable_condensed_iff_of_eventually_nonneg hn hmono).mpr (by simpa [γ, Λ, one_div] using hs)
  have hshift := (summable_nat_add_iff 1).mpr hc
  have hle (n : ℕ) : 1 / ((n : ℝ) + 2) ≤
      (2 : ℝ) ^ (n + 1) * (γ (2 ^ (n + 1)))⁻¹ := by
    have hp : (0 : ℝ) < (2 : ℝ)^(n+1) := by positivity
    have hγ := hpos (2 ^ (n+1)) (by
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [pow_succ]
      omega)
    have hg : γ (2 ^ (n+1)) ≤ (2 : ℝ)^(n+1) * ((n : ℝ)+2) := by
      convert decreaseRate_lebesgue_two_pow_le (n+1) using 1
      norm_num [γ, Λ, Nat.cast_add, Nat.cast_one, add_assoc]
    calc
      1 / ((n : ℝ)+2) = (2 : ℝ)^(n+1) / ((2 : ℝ)^(n+1) * ((n : ℝ)+2)) := by
        field_simp
      _ ≤ (2 : ℝ)^(n+1) / γ (2 ^ (n+1)) :=
        div_le_div_of_nonneg_left hp.le hγ hg
      _ = _ := div_eq_mul_inv _ _
  have hd : Summable (fun n : ℕ => 1 / ((n : ℝ)+2)) :=
    hshift.of_nonneg_of_le (fun n => by positivity) hle
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 2).mp (by simpa using hd)

/-- Source: berestycki2009, Cor. 3.2, p. 79. -/
theorem reciprocal_decreaseRate_lebesgue_tsum_eq_top :
    (∑' b : ℕ, (ENNReal.ofReal
      (decreaseRate (lambdaRate (volume.restrict (Icc 0 1))) (b + 2)))⁻¹) = ⊤ := by
  by_contra h
  have hs := extendedReciprocalCriterion_summable
    (decreaseRate (lambdaRate (volume.restrict (Icc 0 1)))) h
  exact not_summable_reciprocal_decreaseRate_lebesgue ((summable_nat_add_iff 2).mp hs)

/-- Source: berestycki2009, Cor. 3.2, p. 79. -/
theorem infiniteBolthausenSznitmanEnvelope_not_ae_comesDown :
    ¬ (∀ᵐ y ∂lambdaObservationLaw
      (Λ := volume.restrict (Icc 0 1)) (by simp [Real.volume_Icc]),
      ∀ t : ℝ≥0, 0 < t →
        Finite (Quotient (rationalRightEnvelope
          (fun s => infiniteLambdaProcess s y) t))) := by
  intro h
  have hc := (infiniteLambdaEnvelope_comesDown_iff_reciprocal
    (Λ := volume.restrict (Icc 0 1)) (by simp [Real.volume_Icc])).mp h
  rw [reciprocal_decreaseRate_lebesgue_tsum_eq_top] at hc
  exact lt_irrefl _ hc

end Rhone.Coalescent
