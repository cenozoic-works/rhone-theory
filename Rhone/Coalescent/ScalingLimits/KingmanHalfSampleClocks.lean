/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.CDIKingmanTail
public import Rhone.Coalescent.KingmanClockMoments
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldCap
public import Mathlib.Probability.Moments.Variance

/-! # Concentration of the early Kingman holding clocks -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory MarkovChain ProbabilityTheory
open scoped ENNReal

theorem weightedClockSum_moments (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) :
    let X (e : ℕ → ℝ) := ∑ k ∈ s, a k * e k
    MemLp X 2 clockLaw ∧ (∫ e, X e ∂clockLaw) = ∑ k ∈ s, a k ∧
      variance X clockLaw = ∑ k ∈ s, (a k) ^ 2 := by
  let X (e : ℕ → ℝ) := ∑ k ∈ s, a k * e k
  have hX : Measurable X := by
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul (measurable_pi_apply k)
  have hAe : ∀ᵐ e ∂clockLaw,
      ENNReal.ofReal (X e) = ∑ k ∈ s, ENNReal.ofReal (a k) * ENNReal.ofReal (e k) := by
    filter_upwards [ae_clockLaw_pos] with e he
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (ha i hi) (he i).le)]
    exact sum_congr rfl (fun k hk => ENNReal.ofReal_mul (ha k hk))
  have hPos : ∀ᵐ e ∂clockLaw, 0 ≤ X e := by
    filter_upwards [ae_clockLaw_pos] with e he
    exact sum_nonneg fun k hk => mul_nonneg (ha k hk) (he k).le
  have hFirst : ∫⁻ e, ENNReal.ofReal (X e) ∂clockLaw = ENNReal.ofReal (∑ k ∈ s, a k) := by
    rw [lintegral_congr_ae hAe, lintegral_finsetSum s (by fun_prop)]
    have ht (k : ℕ) : (∫⁻ e, ENNReal.ofReal (a k) * ENNReal.ofReal (e k) ∂clockLaw) =
        ENNReal.ofReal (a k) := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_ofReal_clockLaw, mul_one]
    simp_rw [ht]
    exact (ENNReal.ofReal_sum_of_nonneg ha).symm
  have hSecond : (∫⁻ e, ENNReal.ofReal ((X e) ^ 2) ∂clockLaw) =
      ENNReal.ofReal ((∑ k ∈ s, a k) ^ 2 + ∑ k ∈ s, (a k) ^ 2) := by
    refine (lintegral_congr_ae ?_).trans (lintegral_weighted_clock_sum_sq s a ha)
    filter_upwards [hAe, hPos] with e he hp
    rw [ENNReal.ofReal_pow hp, he]
  have hS : Integrable (fun e => (X e) ^ 2) clockLaw := by
    have h := integrable_toReal_of_lintegral_ne_top (hX.pow_const 2).ennreal_ofReal.aemeasurable
      (by rw [hSecond]; exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hLp : MemLp X 2 clockLaw := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 hS
  have hM : (∫ e, X e ∂clockLaw) = ∑ k ∈ s, a k := by
    rw [integral_eq_lintegral_of_nonneg_ae hPos hX.aestronglyMeasurable, hFirst,
      ENNReal.toReal_ofReal (sum_nonneg ha)]
  have hSq : (∫ e, (X e) ^ 2 ∂clockLaw) = (∑ k ∈ s, a k) ^ 2 + ∑ k ∈ s, (a k) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hS.aestronglyMeasurable, hSecond, ENNReal.toReal_ofReal]
    exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨hLp, hM, ?_⟩
  rw [variance_eq_sub hLp]
  change (∫ e, (X e) ^ 2 ∂clockLaw) - (∫ e, X e ∂clockLaw) ^ 2 = _
  rw [hSq, hM]
  ring

private theorem sum_countdown_half (b : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range b, f (2 * b - j)) = ∑ j ∈ Icc (b + 1) (2 * b), f j := by
  apply sum_nbij' (fun j => 2 * b - j) (fun j => 2 * b - j)
  · intro j hj
    have := mem_range.1 hj
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · intro j hj
    have := mem_Icc.1 hj
    exact mem_range.2 (by omega)
  · intro j hj
    have := mem_range.1 hj
    omega
  · intro j hj
    have := mem_Icc.1 hj
    omega
  · intro j _
    rfl

noncomputable def kingmanHalfClock (b : ℕ) (e : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range b, ((b : ℝ) * (holdingTime (2 * b - j) : ℝ)) * e j

theorem integral_kingmanHalfClock (b : ℕ) (hb : 0 < b) :
    ∫ e, kingmanHalfClock b e ∂clockLaw = 1 := by
  have h := (weightedClockSum_moments (range b)
    (fun j => (b : ℝ) * (holdingTime (2 * b - j) : ℝ)) (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        exact_mod_cast div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (coalRate_nonneg (2 * b - j))))).2.1
  change ∫ e, kingmanHalfClock b e ∂clockLaw = _ at h
  rw [h, sum_countdown_half b (fun j => (b : ℝ) * (holdingTime j : ℝ)),
    ← mul_sum, sum_holdingTime_tail b (2 * b) (by omega) (by omega)]
  push_cast
  have hb' : (b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem variance_kingmanHalfClock_le (b : ℕ) (hb : 0 < b) :
    variance (kingmanHalfClock b) clockLaw ≤ 4 / (b : ℝ) := by
  let s := Icc (b + 1) (2 * b)
  let a (j : ℕ) : ℝ := (b : ℝ) * (holdingTime j : ℝ)
  have ha (j : ℕ) : 0 ≤ a j := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact_mod_cast div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (coalRate_nonneg j)
  have hv := (weightedClockSum_moments (range b) (fun j => a (2 * b - j))
    (fun j _ => ha (2 * b - j))).2.2
  change variance (kingmanHalfClock b) clockLaw = ∑ j ∈ range b, (a (2 * b - j)) ^ 2 at hv
  rw [sum_countdown_half b (fun j => (a j) ^ 2)] at hv
  have hb' : (0 : ℝ) < b := by positivity
  have hBound (j : ℕ) (hj : j ∈ s) : a j ≤ 2 / (b : ℝ) := by
    have h₁ : b + 1 ≤ j := (mem_Icc.1 hj).1
    have h₂ : (b : ℝ) ≤ j := by exact_mod_cast (show b ≤ j by omega)
    have h₃ : (b : ℝ) ≤ (j : ℝ) - 1 := by
      have h : (b : ℝ) + 1 ≤ j := by exact_mod_cast h₁
      linarith
    have hD : 0 < (j : ℝ) * ((j : ℝ) - 1) :=
      mul_pos (hb'.trans_le h₂) (hb'.trans_le h₃)
    have hh : (holdingTime j : ℝ) = 2 / ((j : ℝ) * ((j : ℝ) - 1)) := by
      exact_mod_cast holdingTime_eq (by omega : 2 ≤ j)
    rw [show a j = (b : ℝ) * (holdingTime j : ℝ) from rfl, hh, ← mul_div_assoc]
    apply (div_le_div_iff₀ hD hb').2
    nlinarith [mul_le_mul h₂ h₃ hb'.le (hb'.trans_le h₂).le]
  rw [hv]
  calc
    _ ≤ ∑ _j ∈ s, (2 / (b : ℝ)) ^ 2 :=
      sum_le_sum fun j hj => pow_le_pow_left₀ (ha j) (hBound j hj) _
    _ = 4 / (b : ℝ) := by
      have hc : s.card = b := by dsimp [s]; rw [Nat.card_Icc]; omega
      rw [sum_const, nsmul_eq_mul, hc]
      field_simp
      norm_num

theorem kingmanHalfClock_deviation (b : ℕ) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    clockLaw {e | ε ≤ |kingmanHalfClock b e - 1|} ≤
      ENNReal.ofReal (4 / ((b : ℝ) * ε ^ 2)) := by
  have hLp := (weightedClockSum_moments (range b)
    (fun j => (b : ℝ) * (holdingTime (2 * b - j) : ℝ)) (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        exact_mod_cast div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (coalRate_nonneg (2 * b - j))))).1
  change MemLp (kingmanHalfClock b) 2 clockLaw at hLp
  have h := meas_ge_le_variance_div_sq hLp hε
  rw [integral_kingmanHalfClock b hb] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← div_div]
  exact div_le_div_of_nonneg_right (variance_kingmanHalfClock_le b hb) (sq_nonneg _)

end Rhone.Coalescent
