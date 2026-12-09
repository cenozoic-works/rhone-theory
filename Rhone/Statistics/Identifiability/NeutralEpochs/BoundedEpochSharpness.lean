/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.NeutralEpochs.BoundedEpochIdentifiability
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Sharpness of neutral finite-epoch moment identifiability -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory Polynomial
open scoped NNReal Polynomial

private theorem exists_positive_below_samples (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) :
    ∃ x : ℝ, 0 < x ∧ ∀ r ∈ R, x < r := by
  classical
  let S : Finset ℝ := insert 1 R
  have hS : S.Nonempty := ⟨1, mem_insert_self ..⟩
  let a := S.min' hS
  have ha : 0 < a := by
    have hh : a ∈ insert 1 R := S.min'_mem hS
    rcases mem_insert.mp hh with h | h
    · rw [h]
      norm_num
    · exact hR _ h
  refine ⟨a / 2, half_pos ha, fun r hr => ?_⟩
  exact (half_lt_self ha).trans_le (S.min'_le r (mem_insert_of_mem hr))

private theorem eval_eq_split_clock_coefficients {p : ℝ[X]} {K : ℕ}
    (hp : p.natDegree ≤ 2 * K) (r : ℝ) :
    p.eval (Real.exp (-r)) =
      p.coeff 0 + (∑ j ∈ range K, p.coeff (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * r)) +
        (∑ j ∈ range K, p.coeff (K + j + 1) * Real.exp (-((K + j + 1 : ℕ) : ℝ) * r)) := by
  have hexp (j : ℕ) : Real.exp (-r) ^ j = Real.exp (-(j : ℝ) * r) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [eval_eq_sum_range' (show p.natDegree < 2 * K + 1 by omega),
    sum_range_succ', pow_zero, mul_one, show 2 * K = K + K by omega, sum_range_add]
  simp only [hexp]
  ring

private theorem baseline_dominates_drift (u v : ℕ → ℝ) (K : ℕ) :
    ∃ B : ℝ, (∀ e ≤ K, 0 < B + u e) ∧ ∀ e ≤ K, 0 < B + v e := by
  let B : ℝ := 1 + ∑ j ∈ range (K + 1), (|u j| + |v j|)
  have hB (e : ℕ) (he : e ≤ K) : |u e| + |v e| < B := by
    have h := single_le_sum (s := range (K + 1)) (f := fun j => |u j| + |v j|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mem_range.mpr (Nat.lt_succ_of_le he))
    unfold B
    linarith
  refine ⟨B, ?_, ?_⟩
  · intro e he
    linarith only [hB e he, neg_abs_le (u e), abs_nonneg (v e)]
  · intro e he
    linarith only [hB e he, neg_abs_le (v e), abs_nonneg (u e)]

/-- Source: bhaskar_song2014. -/
theorem exists_distinct_positive_epochs_same_clock_samples
    (K : ℕ) (R : Finset ℝ) (hR : R.card ≤ 2 * K) (hpos : ∀ r ∈ R, 0 < r) :
    ∃ c a d b : ℕ → ℝ, IsEpochSchedule K c a ∧ IsEpochSchedule K d b ∧
      piecewiseSize K c a ≠ piecewiseSize K d b ∧
      ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize K d b) r := by
  let P : ℝ[X] := ∏ r ∈ R, (X - C (Real.exp (-r)))
  have hdeg : P.natDegree ≤ 2 * K := by
    unfold P
    rw [natDegree_prod_of_monic R (fun r => X - C (Real.exp (-r)))
      (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, mul_one]
    exact hR
  let x (e : ℕ) : ℝ := e
  let y (e : ℕ) : ℝ := if e = 0 then 0 else (K + e : ℕ)
  let u (e : ℕ) := P.coeff 0 + ∑ j ∈ range e, P.coeff (j + 1)
  let v (e : ℕ) := -(∑ j ∈ range e, P.coeff (K + j + 1))
  obtain ⟨B, hB₁, hB₂⟩ := baseline_dominates_drift u v K
  let a (e : ℕ) := B + u e
  let b (e : ℕ) := B + v e
  let c := gridChangePoint x a
  let d := gridChangePoint y b
  have hx₀ : x 0 = 0 := Nat.cast_zero
  have hy₀ : y 0 = 0 := by simp [y]
  have hx (e : ℕ) (_ : e < K) : x e < x (e + 1) := by
    change (e : ℝ) < ((e + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.lt_succ_self e
  have hy (e : ℕ) (_ : e < K) : y e < y (e + 1) := by
    by_cases he : e = 0
    · subst e
      change y 0 < y 1
      rw [hy₀, show y 1 = ((K + 1 : ℕ) : ℝ) from ite_eq_right (by decide)]
      positivity
    · have hes : e + 1 ≠ 0 := by omega
      simp only [y, ite_eq_right he, ite_eq_right hes]
      exact_mod_cast (show K + e < K + (e + 1) by omega)
  have hs₁ : IsEpochSchedule K c a := isEpochSchedule_gridChangePoint hx hB₁
  have hs₂ : IsEpochSchedule K d b := isEpochSchedule_gridChangePoint hy hB₂
  have hn₀ : a 0 - b 0 = P.coeff 0 := by simp [a, b, u, v]
  have hn₁ (e : ℕ) : a (e + 1) - a e = P.coeff (e + 1) := by
    simp only [a, u, sum_range_succ]
    ring
  have hn₂ (e : ℕ) : b (e + 1) - b e = -P.coeff (K + e + 1) := by
    simp only [b, v, sum_range_succ]
    ring
  have hform (r : ℝ) (hr : 0 < r) :
      r * clockLaplace (piecewiseSize K c a) r - r * clockLaplace (piecewiseSize K d b) r =
        P.eval (Real.exp (-r)) := by
    rw [mul_clockLaplace_eq_epoch_jump_functional hs₁ hr,
      mul_clockLaplace_eq_epoch_jump_functional hs₂ hr, eval_eq_split_clock_coefficients hdeg]
    have hsum₁ : (∑ j ∈ range K, (a (j + 1) - a j) * Real.exp (-epochIntensity c a (j + 1) * r)) =
        ∑ j ∈ range K, P.coeff (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * r) := by
      apply sum_congr rfl
      intro j hj
      have hj' := Nat.succ_le_of_lt (mem_range.mp hj)
      rw [hn₁, epochIntensity_gridChangePoint hx₀ hB₁ hj']
    have hsum₂ : (∑ j ∈ range K, (b (j + 1) - b j) * Real.exp (-epochIntensity d b (j + 1) * r)) =
        -(∑ j ∈ range K, P.coeff (K + j + 1) * Real.exp (-((K + j + 1 : ℕ) : ℝ) * r)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := Nat.succ_le_of_lt (mem_range.mp hj)
      rw [hn₂, epochIntensity_gridChangePoint hy₀ hB₂ hj']
      simp only [y, ite_eq_right (show j + 1 ≠ 0 by omega), Nat.add_assoc, neg_mul]
    simp only [epochJumpFunctional, zero_mul, Real.exp_zero, mul_one, hsum₁, hsum₂]
    linear_combination hn₀
  refine ⟨c, a, d, b, hs₁, hs₂, ?_, ?_⟩
  · obtain ⟨r, hr, hrl⟩ := exists_positive_below_samples R hpos
    have hp : 0 < P.eval (Real.exp (-r)) := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      apply prod_pos
      intro q hq
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (hrl q hq)))
    intro he
    have he' := hform r hr
    rw [he, sub_self] at he'
    exact hp.ne' he'.symm
  · intro r hr
    have hroot : P.eval (Real.exp (-r)) = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero hr (sub_self _)
    have h := hform r (hpos r hr)
    rw [hroot] at h
    exact mul_left_cancel₀ (hpos r hr).ne' (sub_eq_zero.mp h)

/-- Source: bhaskar_song2014. -/
theorem exists_distinct_positive_epochs_same_mean_sfs_up_to {n K : ℕ}
    (hn : 2 ≤ n) (hKn : n ≤ 2 * K + 1) :
    ∃ c a d b : ℕ → ℝ, IsEpochSchedule K c a ∧ IsEpochSchedule K d b ∧
      piecewiseSize K c a ≠ piecewiseSize K d b ∧
      ∀ {m : ℕ}, m ≤ n → ∀ (θ : ℝ≥0) {i : ℕ}, 1 ≤ i → i < m →
        (∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m (piecewiseSize K c a) θ) =
          ∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m (piecewiseSize K d b) θ := by
  classical
  let R : Finset ℝ := (Icc 2 n).image (fun k => (coalRate k : ℝ))
  have hR : R.card ≤ 2 * K := by
    apply card_image_le.trans
    rw [Nat.card_Icc]
    omega
  have hpos (r : ℝ) (hr : r ∈ R) : 0 < r := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
    exact_mod_cast (coalRate_pos (mem_Icc.mp hk).1)
  obtain ⟨c, a, d, b, hs₁, hs₂, hne, hM⟩ :=
    exists_distinct_positive_epochs_same_clock_samples K R hR hpos
  have hI₁ : IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K c a) t))
      (Set.Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs₁ (one_pos : (0 : ℝ) < 1)).1
  have hI₂ : IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K d b) t))
      (Set.Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs₂ (one_pos : (0 : ℝ) < 1)).1
  refine ⟨c, a, d, b, hs₁, hs₂, hne, fun {m} hm θ {i} hi him => ?_⟩
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace (isSizeFunction_piecewiseSize hs₁) hI₁ hi him,
    variableSizeMarkedLaw_sfs_mean_clockLaplace (isSizeFunction_piecewiseSize hs₂) hI₂ hi him]
  congr 1
  apply sum_congr rfl
  intro k hk
  congr 1
  apply sum_congr rfl
  intro j hj
  exact congrArg (fun z => lineageCoeff m k j * z)
    (hM _ (mem_image_of_mem _ (mem_Icc.mpr
      ⟨(mem_Icc.mp hk).1.trans (mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hm⟩)))

/-- Source: bhaskar_song2014. -/
theorem bounded_epoch_clock_observation_injective_iff
    (K : ℕ) (R : Finset ℝ) (hpos : ∀ r ∈ R, 0 < r) :
    (∀ (J L : ℕ) (c a d b : ℕ → ℝ), J ≤ K → L ≤ K →
      IsEpochSchedule J c a → IsEpochSchedule L d b →
      (∀ r ∈ R, clockLaplace (piecewiseSize J c a) r = clockLaplace (piecewiseSize L d b) r) →
      piecewiseSize J c a = piecewiseSize L d b) ↔ 2 * K + 1 ≤ R.card := by
  constructor
  · intro h
    by_contra! hlo
    obtain ⟨c, a, d, b, hs₁, hs₂, hne, hm⟩ :=
      exists_distinct_positive_epochs_same_clock_samples K R (by omega) hpos
    exact hne (h K K c a d b le_rfl le_rfl hs₁ hs₂ hm)
  · intro hR J L c a d b hJ hL hs₁ hs₂ hm
    exact piecewiseSize_eq_of_epoch_clock_samples hs₁ hs₂ R (by omega) hpos hm

/-- Source: bhaskar_song2014. -/
theorem bounded_epoch_mean_sfs_observation_injective_iff
    (K n : ℕ) (hn : 2 ≤ n) (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) :
    (∀ (J L : ℕ) (c a d b : ℕ → ℝ), J ≤ K → L ≤ K →
      IsEpochSchedule J c a → IsEpochSchedule L d b →
      (∀ i, 0 < i → i < n →
        (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize J c a) θ) =
          ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize L d b) θ) →
      piecewiseSize J c a = piecewiseSize L d b) ↔ 2 * (K + 1) ≤ n := by
  constructor
  · intro h
    by_contra! hlo
    obtain ⟨c, a, d, b, hs₁, hs₂, hne, hm⟩ :=
      exists_distinct_positive_epochs_same_mean_sfs_up_to hn (by omega : n ≤ 2 * K + 1)
    exact hne (h K K c a d b le_rfl le_rfl hs₁ hs₂
      (fun _ hi hin => hm le_rfl θ (Nat.succ_le_of_lt hi) hin))
  · intro hN J L c a d b hJ hL hs₁ hs₂ hm
    exact piecewiseSize_eq_of_epoch_mean_sfs hs₁ hs₂ (by omega) θ hθ hm

end Rhone.Statistics.Identifiability
