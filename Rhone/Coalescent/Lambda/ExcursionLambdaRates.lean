/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaBlockChain
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Data.Nat.Choose.Sum

/-! # Merger rates from excursions and binary background mergers -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset
open scoped ENNReal NNReal

noncomputable section

def excursionLambda (η : ℝ≥0) (ν : Measure ℝ) : Measure ℝ :=
  (η : ℝ≥0∞) • Measure.dirac 0 + ν.withDensity (fun x => ENNReal.ofReal (x ^ 2))

private theorem excursionDensity_Icc_ne_top (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (ν.withDensity (fun x => ENNReal.ofReal (x ^ 2))) (Set.Icc 0 1) ≠ ∞ := by
  rw [withDensity_apply _ measurableSet_Icc]
  have hbound : (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (x ^ 2) ∂ν) ≤
      ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂ν := by
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Icc).2
    exact Filter.Eventually.of_forall fun x hx => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hx.1 hx.2)
  exact ne_of_lt (hbound.trans_lt (by simp))

theorem excursionLambda_Icc_ne_top (η : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    excursionLambda η ν (Set.Icc 0 1) ≠ ∞ := by
  rw [excursionLambda, Measure.add_apply]
  exact ENNReal.add_ne_top.mpr ⟨by simp [Measure.smul_apply], excursionDensity_Icc_ne_top ν⟩

theorem lambdaRate_excursionLambda (η : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {b k : ℕ} (hk : 2 ≤ k) :
    lambdaRate (excursionLambda η ν) b k =
      (if k = 2 then (η : ℝ) else 0) +
        ∫ x in Set.Icc (0 : ℝ) 1, x ^ k * (1 - x) ^ (b - k) ∂ν := by
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2)
  have hw : Measurable w := by fun_prop
  have hweight : ν.withDensity w (Set.Icc 0 1) ≠ ∞ := excursionDensity_Icc_ne_top ν
  have hdirac : ((η : ℝ≥0∞) • Measure.dirac 0) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
    simp [Measure.smul_apply]
  unfold excursionLambda lambdaRate
  change (∫ x in Set.Icc (0 : ℝ) 1, x ^ (k - 2) * (1 - x) ^ (b - k)
    ∂((η : ℝ≥0∞) • Measure.dirac 0 + ν.withDensity w)) = _
  rw [Measure.restrict_add, integral_add_measure
    (integrableOn_lambdaIntegrand hdirac (k - 2) (b - k))
    (integrableOn_lambdaIntegrand hweight (k - 2) (b - k))]
  rw [Measure.restrict_smul, integral_smul_measure]
  change (η : ℝ) * lambdaRate (Measure.dirac 0) b k + _ = _
  congr 1
  · by_cases h : k = 2
    · simp [h, lambdaRate_dirac_zero_two]
    · simp [h, lambdaRate_dirac_zero_of_three_le b (by omega : 3 ≤ k)]
  · rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [show (w x).toReal = x ^ 2 from ENNReal.toReal_ofReal (sq_nonneg x), smul_eq_mul,
      ← mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]

theorem lambdaRate_excursionLambda_of_ae_mem (η : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 1) {b k : ℕ} (hk : 2 ≤ k) :
    lambdaRate (excursionLambda η ν) b k =
      (if k = 2 then (η : ℝ) else 0) + ∫ x, x ^ k * (1 - x) ^ (b - k) ∂ν := by
  rw [lambdaRate_excursionLambda η ν hk, Measure.restrict_eq_self_of_ae_mem hν]

/-- Source: pitman1999, Lemma 18, eq. (22). -/
theorem lambdaTotalRate_succ (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ∞)
    {b : ℕ} (hb : 1 ≤ b) :
    lambdaTotalRate Λ (b + 1) = lambdaTotalRate Λ b + (b : ℝ) * lambdaRate Λ (b + 1) 2 := by
  classical
  let f (k : ℕ) := (b.choose k : ℝ) * lambdaRate Λ (b + 1) k
  let g (k : ℕ) := (b.choose (k - 1) : ℝ) * lambdaRate Λ (b + 1) k
  have hfirst : (∑ k ∈ Icc 2 (b + 1), f k) = ∑ k ∈ Icc 2 b, f k := by
    rw [sum_Icc_succ_top (by omega)]
    simp [f]
  have hshift : (∑ k ∈ Icc 2 b, g (k + 1)) = ∑ k ∈ Icc 3 (b + 1), g k := by
    apply sum_nbij' (fun k => k + 1) (fun k => k - 1)
    · intro k hk
      have := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      have := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k _
      omega
    · intro k hk
      have := mem_Icc.mp hk
      omega
    · intro k _
      rfl
  have hsecond : (∑ k ∈ Icc 2 (b + 1), g k) =
      (b : ℝ) * lambdaRate Λ (b + 1) 2 + ∑ k ∈ Icc 2 b, g (k + 1) := by
    have hset : Icc 2 (b + 1) = insert 2 (Icc 3 (b + 1)) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, sum_insert (by simp : 2 ∉ Icc 3 (b + 1)), hshift]
    simp [g, Nat.choose_one_right]
  have hnext : lambdaTotalRate Λ (b + 1) =
      (∑ k ∈ Icc 2 (b + 1), f k) + ∑ k ∈ Icc 2 (b + 1), g k := by
    rw [lambdaTotalRate, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_succ_left b k (by have := (mem_Icc.mp hk).1; omega), Nat.cast_add]
    dsimp [f, g]
    ring
  have hprev : lambdaTotalRate Λ b =
      (∑ k ∈ Icc 2 b, f k) + ∑ k ∈ Icc 2 b, g (k + 1) := by
    rw [lambdaTotalRate, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [lambdaRate_consistency hΛ (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]
    simp only [f, g, Nat.add_sub_cancel]
    ring
  rw [hnext, hfirst, hsecond, hprev]
  ring

theorem lambdaTotalRate_eq_sum_pair (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ∞)
    (b : ℕ) :
    lambdaTotalRate Λ b = ∑ j ∈ range (b - 1), (j + 1 : ℝ) * lambdaRate Λ (j + 2) 2 := by
  cases b with
  | zero => simp [lambdaTotalRate]
  | succ b =>
    simp only [Nat.succ_sub_one]
    induction b with
    | zero => simp [lambdaTotalRate]
    | succ b ih =>
      rw [lambdaTotalRate_succ Λ hΛ (by omega : 1 ≤ b + 1), ih, sum_range_succ]
      simp only [Nat.cast_succ]

def excursionMergerProbability (b : ℕ) (x : ℝ) : ℝ :=
  1 - (1 - x) ^ b - (b : ℝ) * x * (1 - x) ^ (b - 1)

theorem excursionMergerProbability_eq_sum {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    excursionMergerProbability b x =
      ∑ k ∈ Icc 2 b, x ^ k * (1 - x) ^ (b - k) * (b.choose k : ℝ) := by
  let f (k : ℕ) := x ^ k * (1 - x) ^ (b - k) * (b.choose k : ℝ)
  have hset : range (b + 1) = insert 0 (insert 1 (Icc 2 b)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hbin := add_pow x (1 - x) b
  change (x + (1 - x)) ^ b = ∑ k ∈ range (b + 1), f k at hbin
  rw [show x + (1 - x) = 1 by ring, one_pow, hset,
    sum_insert (by simp : 0 ∉ insert 1 (Icc 2 b)), sum_insert (by simp : 1 ∉ Icc 2 b)] at hbin
  change 1 = f 0 + (f 1 + ∑ k ∈ Icc 2 b, f k) at hbin
  simp only [f, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, pow_one, Nat.choose_one_right] at hbin
  unfold excursionMergerProbability
  linear_combination hbin

theorem lambdaTotalRate_excursionLambda (η : ℝ≥0) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {b : ℕ} (hb : 2 ≤ b) :
    lambdaTotalRate (excursionLambda η ν) b =
      (η : ℝ) * (b.choose 2 : ℝ) + ∫ x in Set.Icc (0 : ℝ) 1, excursionMergerProbability b x ∂ν := by
  classical
  unfold lambdaTotalRate
  have hsum :
      (∑ k ∈ Icc 2 b, (b.choose k : ℝ) * lambdaRate (excursionLambda η ν) b k) =
      ∑ k ∈ Icc 2 b, ((b.choose k : ℝ) * (if k = 2 then (η : ℝ) else 0) +
        ∫ x in Set.Icc (0 : ℝ) 1, (b.choose k : ℝ) * (x ^ k * (1 - x) ^ (b - k)) ∂ν) := by
    apply sum_congr rfl
    intro k hk
    rw [lambdaRate_excursionLambda η ν (mem_Icc.mp hk).1, mul_add, integral_const_mul]
  rw [hsum, sum_add_distrib, sum_eq_single 2, ← integral_finsetSum]
  · simp only [ite_true]
    rw [mul_comm (b.choose 2 : ℝ) (η : ℝ)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [excursionMergerProbability_eq_sum hb]
    exact sum_congr rfl fun k _ => by ring
  · intro k _
    exact (integrableOn_lambdaIntegrand (measure_lt_top ν _).ne k (b - k)).const_mul _
  · intro k _ hne
    simp [hne]
  · simp [mem_Icc, hb]

end

end Rhone.Coalescent
