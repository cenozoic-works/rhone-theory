/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Diffusion.FiniteDualVariation
public import Rhone.Diffusion.PathSpace.HalfLineJ1TightFDD
public import Rhone.Probability.ContinuousPathMoments
public import Rhone.Analysis.HausdorffMoment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Selected Ξ-Fleming–Viot martingale problem, non-explosive Ξ-ASG dual, and path-law uniqueness

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18;
gonzalez_casanova_spano2018, Proposition 2.9, Eq. 17, p. 15 and Proposition 3.8, pp. 24–25.
-/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial
open Rhone.MarkovChain Rhone.Diffusion Rhone.Probability Rhone.Coalescent.ExchangeablePartition
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable local instance selXiMetric : MetricSpace (HalfLineCadlag ℝ) :=
  averagedLogHalfLineMetric ℝ
noncomputable local instance selXiUniform : UniformSpace (HalfLineCadlag ℝ) :=
  (averagedLogHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace
noncomputable local instance selXiTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedLogHalfLineUniformity ℝ).toTopologicalSpace
noncomputable local instance selXiMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance selXiBorel : BorelSpace (HalfLineCadlag ℝ) := by
  constructor
  change @borel _ (averagedHalfLineTopology ℝ) =
    @borel _ (averagedLogHalfLineUniformity ℝ).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]

section XiBlockRates

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockRateNat (Ξ : Measure RankedMass) (n j : ℕ) : ℝ :=
  if hj : j ≤ n then
    xiBlockRate Ξ (n := n) ⟨n, Nat.lt_succ_self n⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  else 0

theorem xiBlockRateNat_of_le (Ξ : Measure RankedMass) {n j : ℕ} (hj : j ≤ n) :
    xiBlockRateNat Ξ n j =
      xiBlockRate Ξ (n := n) ⟨n, Nat.lt_succ_self n⟩ ⟨j, Nat.lt_succ_of_le hj⟩ :=
  dite_eq_left hj

theorem xiBlockRateNat_of_gt (Ξ : Measure RankedMass) {n j : ℕ} (hj : n < j) :
    xiBlockRateNat Ξ n j = 0 :=
  dite_eq_right (not_le.mpr hj)

theorem xiBlockRateNat_nonneg_of_ne (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n j : ℕ} (h : j ≠ n) : 0 ≤ xiBlockRateNat Ξ n j := by
  by_cases hj : j ≤ n
  · rw [xiBlockRateNat_of_le Ξ hj]
    exact (xiBlockChain Ξ n).off_diag_nonneg ⟨n, Nat.lt_succ_self n⟩ ⟨j, Nat.lt_succ_of_le hj⟩
      (fun heq => h (congrArg Fin.val heq).symm)
  · rw [xiBlockRateNat_of_gt Ξ (lt_of_not_ge hj)]

theorem xiBlockRateNat_row_sum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j = 0 := by
  have h : ∑ j : Fin (n + 1), xiBlockRate Ξ (n := n) ⟨n, Nat.lt_succ_self n⟩ j = 0 :=
    (xiBlockChain Ξ n).row_sum ⟨n, Nat.lt_succ_self n⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k => xiBlockRateNat Ξ n k)]
  convert h using 1
  exact Finset.sum_congr rfl fun j _ => xiBlockRateNat_of_le Ξ (Nat.lt_succ_iff.mp j.isLt)

theorem xiBlockRateNat_abs_bound (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n j : ℕ) :
    |xiBlockRateNat Ξ n j| ≤ (n.choose 2 : ℝ) * Ξ.real Set.univ := by
  by_cases hj : j ≤ n
  · rw [xiBlockRateNat_of_le Ξ hj, xiBlockRate]
    calc |∫ p, xiBlockQ p (n := n) ⟨n, Nat.lt_succ_self n⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ∂Ξ|
        ≤ ∫ p, |xiBlockQ p (n := n) ⟨n, Nat.lt_succ_self n⟩ ⟨j, Nat.lt_succ_of_le hj⟩| ∂Ξ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _p, (n.choose 2 : ℝ) ∂Ξ :=
          integral_mono (integrable_xiBlockQ Ξ _ _).abs (integrable_const _)
            (fun p => xiBlockQ_abs_bound p _ _)
      _ = (n.choose 2 : ℝ) * Ξ.real Set.univ := by
          simp only [integral_const, smul_eq_mul, mul_comm]
  · rw [xiBlockRateNat_of_gt Ξ (lt_of_not_ge hj), abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem xiBlockRateNat_zero_zero (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiBlockRateNat Ξ 0 0 = 0 := by
  simpa only [Nat.zero_add, Finset.sum_range_one] using xiBlockRateNat_row_sum Ξ 0

theorem xiBlockRateNat_one (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (j : ℕ) :
    xiBlockRateNat Ξ 1 j = 0 := by
  by_cases hj : j ≤ 1
  · have h11 : xiBlockRateNat Ξ 1 1 = 0 := by
      have h := xiBlockChain_rate_of_le_one (Ξ := Ξ) 1 ⟨1, by omega⟩ le_rfl
      change -xiBlockRate Ξ (n := 1) ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 at h
      rw [xiBlockRateNat_of_le Ξ le_rfl]
      linarith
    have hsum := xiBlockRateNat_row_sum Ξ 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, h11, add_zero] at hsum
    interval_cases j
    · exact hsum
    · exact h11
  · exact xiBlockRateNat_of_gt Ξ (by omega)

theorem xiBlockRateNat_two_zero (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiBlockRateNat Ξ 2 0 = 0 := by
  rw [xiBlockRateNat_of_le Ξ (by omega), xiBlockRate]
  have h0 (p : RankedMass) : xiBlockQ p (n := 2) ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := by
    classical
    by_cases hp : paintboxCollisionMass p = 0
    · simp [xiBlockQ, hp, blockQ]
    · have hempty : {z : ℕ → ℕ | xiColourCount 2 z = 0} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hne : (Finset.univ.image (fun i : Fin 2 =>
            xiColourTag (fun j : Fin 2 => z j.val) i)).Nonempty :=
          Finset.Nonempty.image ⟨0, Finset.mem_univ 0⟩ _
        exact (Finset.card_pos.mpr hne).ne'
      simp [xiBlockQ, hp, hempty]
  simp_rw [h0]
  simp

theorem xiBlockRateNat_two_two (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiBlockRateNat Ξ 2 2 = -Ξ.real Set.univ := by
  have h := xiBlockChain_pair_rate (Ξ := Ξ) (n := 2) ⟨2, by omega⟩ rfl
  change -xiBlockRate Ξ (n := 2) ⟨2, by omega⟩ ⟨2, by omega⟩ = Ξ.real Set.univ at h
  rw [xiBlockRateNat_of_le Ξ le_rfl]
  linarith

theorem xiBlockRateNat_two_one (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    xiBlockRateNat Ξ 2 1 = Ξ.real Set.univ := by
  have hsum := xiBlockRateNat_row_sum Ξ 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    xiBlockRateNat_two_zero, xiBlockRateNat_two_two] at hsum
  linarith

theorem xiBlockRateNat_dirac_zero {p₀ : RankedMass} (hp₀ : paintboxCollisionMass p₀ = 0)
    (n j : ℕ) :
    xiBlockRateNat (Measure.dirac p₀) n j =
      if 2 ≤ n then
        if j = n - 1 then (n.choose 2 : ℝ)
        else if j = n then -(n.choose 2 : ℝ)
        else 0
      else 0 := by
  by_cases hj : j ≤ n
  · rw [xiBlockRateNat_of_le _ hj, xiBlockRate,
      integral_dirac' _ _ (measurable_xiBlockQ _ _).stronglyMeasurable]
    classical
    rw [xiBlockQ, ite_eq_left hp₀]
    unfold blockQ
    by_cases hn2 : 2 ≤ n
    · have hcr : (coalRate n : ℝ) = (n.choose 2 : ℝ) := coalRate_cast_eq_choose n
      simp only [hn2, ↓reduceIte]
      by_cases h1 : j = n - 1
      · have hne : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hsucc : j + 1 = n := by omega
        rw [ite_eq_left hsucc, ite_eq_right hne, sub_zero, mul_one, ite_eq_left h1]
        exact hcr
      · by_cases h2 : j = n
        · have hnsucc : j + 1 ≠ n := by omega
          have heq : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext h2
          rw [ite_eq_right hnsucc, ite_eq_left heq, zero_sub, mul_neg, mul_one,
            ite_eq_right h1, ite_eq_left h2, hcr]
        · have hnsucc : j + 1 ≠ n := by omega
          have hne : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h; exact h2 (congrArg Fin.val h)
          rw [ite_eq_right hnsucc, ite_eq_right hne, sub_self, mul_zero,
            ite_eq_right h1, ite_eq_right h2]
    · have hle1 : n ≤ 1 := by omega
      have hcr0 : (coalRate n : ℝ) = 0 := by exact_mod_cast coalRate_eq_zero hle1
      simp only [hn2, ↓reduceIte]
      split_ifs <;> simp [hcr0]
  · rw [xiBlockRateNat_of_gt _ (lt_of_not_ge hj)]
    split_ifs <;> first | rfl | omega

theorem xiBlockRate_fin_eq_nat (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {N : ℕ} (k j : Fin (N + 1)) :
    xiBlockRate Ξ k j = xiBlockRateNat Ξ k.val j.val := by
  by_cases hjk : j.val ≤ k.val
  · rw [xiBlockRateNat_of_le Ξ hjk]
    unfold xiBlockRate
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    classical
    have hiff : j = k ↔ (⟨j.val, Nat.lt_succ_of_le hjk⟩ : Fin (k.val + 1)) =
        ⟨k.val, Nat.lt_succ_self k.val⟩ := by simp [Fin.ext_iff]
    by_cases hp : paintboxCollisionMass p = 0
    · simp only [xiBlockQ, ite_eq_left hp, blockQ, hiff]
    · simp only [xiBlockQ, ite_eq_right hp, hiff]
  · rw [xiBlockRateNat_of_gt Ξ (lt_of_not_ge hjk)]
    unfold xiBlockRate
    have h0 (p : RankedMass) : xiBlockQ p k j = 0 := by
      classical
      have hne : j ≠ k := fun h => hjk (le_of_eq (congrArg Fin.val h))
      by_cases hp : paintboxCollisionMass p = 0
      · simp only [xiBlockQ, ite_eq_left hp, blockQ]
        have h2 : j.val + 1 ≠ k.val := by omega
        simp [hne, h2]
      · have hempty : {z : ℕ → ℕ | xiColourCount k.val z = j.val} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := xiColourCount_le k.val z
          omega
        simp [xiBlockQ, hp, hne, hempty]
    simp_rw [h0]
    simp

end XiBlockRates

section SelectionGenerator

theorem summable_of_summable_mul_nat {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m) : Summable s := by
  refine Summable.of_nonneg_of_le hs_nn (fun m => ?_) hs_sum
  cases m with
  | zero => simp [hs0]
  | succ m =>
    have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (hs_nn (m + 1))

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def selectedXiFVDrift (s : ℕ → ℝ) (x : ℝ) : ℝ :=
  -∑' m : ℕ, s m * x * (1 - x ^ m)

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def selectedXiFVMonomialGen (Ξ : Measure RankedMass) (s : ℕ → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * x ^ j) +
    ∑' m : ℕ, (n : ℝ) * s m * (x ^ (n + m) - x ^ n)

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def selectedXiFVPolyGen (Ξ : Measure RankedMass) (s : ℕ → ℝ)
    (q : ℝ[X]) (x : ℝ) : ℝ :=
  q.sum fun n a => a * selectedXiFVMonomialGen Ξ s n x

theorem selectedXiFVPolyGen_monomial (Ξ : Measure RankedMass) (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    selectedXiFVPolyGen Ξ s (X ^ n) x = selectedXiFVMonomialGen Ξ s n x := by
  unfold selectedXiFVPolyGen
  rw [← monomial_one_right_eq_X_pow, sum_monomial_index]
  · simp
  · simp

theorem selectedXiFVMonomialGen_eq_drift (Ξ : Measure RankedMass) (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    selectedXiFVMonomialGen Ξ s n x =
      (∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * x ^ j) +
        if n = 0 then 0 else (n : ℝ) * x ^ (n - 1) * selectedXiFVDrift s x := by
  unfold selectedXiFVMonomialGen selectedXiFVDrift
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mul_neg, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun m => ?_
    rw [pow_add, pow_succ]
    ring

theorem selectedXiFVMonomialGen_zero (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (s : ℕ → ℝ) (x : ℝ) : selectedXiFVMonomialGen Ξ s 0 x = 0 := by
  simp [selectedXiFVMonomialGen, xiBlockRateNat_zero_zero]

theorem selectedXiFVMonomialGen_one (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (s : ℕ → ℝ) (x : ℝ) : selectedXiFVMonomialGen Ξ s 1 x = selectedXiFVDrift s x := by
  rw [selectedXiFVMonomialGen_eq_drift Ξ s 1 x]
  simp [xiBlockRateNat_one]

theorem selectedXiFVMonomialGen_two (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (s : ℕ → ℝ) (x : ℝ) :
    selectedXiFVMonomialGen Ξ s 2 x =
      Ξ.real Set.univ * x * (1 - x) + 2 * x * selectedXiFVDrift s x := by
  rw [selectedXiFVMonomialGen_eq_drift Ξ s 2 x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    xiBlockRateNat_two_zero, xiBlockRateNat_two_one, xiBlockRateNat_two_two,
    zero_mul, pow_one, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
  ring

theorem continuous_selectedXiFVMonomialGen_clampUnit (Ξ : Measure RankedMass)
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m) (n : ℕ) :
    Continuous (fun x : ℝ => selectedXiFVMonomialGen Ξ s n (clampUnit x)) := by
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  unfold selectedXiFVMonomialGen
  refine (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_clampUnit.pow j)).add ?_
  refine continuous_tsum
    (fun m => continuous_const.mul ((continuous_clampUnit.pow (n + m)).sub
      (continuous_clampUnit.pow n)))
    (hs.mul_left (2 * (n : ℝ))) fun m x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg (hs_nn m)]
  have h1 : |clampUnit x ^ (n + m) - clampUnit x ^ n| ≤ 2 := by
    have hm := clampUnit_mem x
    have ha : clampUnit x ^ (n + m) ∈ Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hm.1 _, pow_le_one₀ hm.1 hm.2⟩
    have hb : clampUnit x ^ n ∈ Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hm.1 _, pow_le_one₀ hm.1 hm.2⟩
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hns : 0 ≤ (n : ℝ) * s m := mul_nonneg (Nat.cast_nonneg n) (hs_nn m)
  nlinarith

theorem continuous_selectedXiFVPolyGen_clampUnit (Ξ : Measure RankedMass)
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m) (q : ℝ[X]) :
    Continuous (fun x : ℝ => selectedXiFVPolyGen Ξ s q (clampUnit x)) := by
  unfold selectedXiFVPolyGen Polynomial.sum
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_selectedXiFVMonomialGen_clampUnit Ξ hs0 hs_nn hs_sum n)

theorem abs_selectedXiFVMonomialGen_le (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |selectedXiFVMonomialGen Ξ s n x| ≤
      ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ + 2 * (n : ℝ) * (∑' m, s m) := by
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  unfold selectedXiFVMonomialGen
  have h1 : |∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * x ^ j| ≤
      ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ := by
    calc |∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * x ^ j|
        ≤ ∑ j ∈ Finset.range (n + 1), |xiBlockRateNat Ξ n j * x ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (n.choose 2 : ℝ) * Ξ.real Set.univ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 j)]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (abs_nonneg _)).trans
            (by rw [mul_one]; exact xiBlockRateNat_abs_bound Ξ n j)
      _ = ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  have h2 : |∑' m : ℕ, (n : ℝ) * s m * (x ^ (n + m) - x ^ n)| ≤ 2 * (n : ℝ) * (∑' m, s m) := by
    have hdom : ∀ m : ℕ, ‖(n : ℝ) * s m * (x ^ (n + m) - x ^ n)‖ ≤ 2 * (n : ℝ) * s m := by
      intro m
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonneg (hs_nn m)]
      have hdiff : |x ^ (n + m) - x ^ n| ≤ 2 := by
        have ha : x ^ (n + m) ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
        have hb : x ^ n ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have hns : 0 ≤ (n : ℝ) * s m := mul_nonneg (Nat.cast_nonneg n) (hs_nn m)
      nlinarith
    have hsumm : Summable fun m : ℕ => (n : ℝ) * s m * (x ^ (n + m) - x ^ n) :=
      Summable.of_norm_bounded (hs.mul_left (2 * (n : ℝ))) hdom
    calc |∑' m : ℕ, (n : ℝ) * s m * (x ^ (n + m) - x ^ n)|
        = ‖∑' m : ℕ, (n : ℝ) * s m * (x ^ (n + m) - x ^ n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖(n : ℝ) * s m * (x ^ (n + m) - x ^ n)‖ := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' m : ℕ, 2 * (n : ℝ) * s m :=
          Summable.tsum_le_tsum hdom hsumm.norm (hs.mul_left (2 * (n : ℝ)))
      _ = 2 * (n : ℝ) * (∑' m, s m) := tsum_mul_left
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end SelectionGenerator

section DualChain

private theorem tsum_split_shift_fin {g : ℕ → ℝ} (hg0 : g 0 = 0) (hg : Summable g)
    (K j : ℕ) (hj : j ≤ K) :
    (∑ k : Fin (K + 1), if j < k.val then g (k.val - j) else 0) +
      (∑' m : ℕ, if K < j + m then g m else 0) = ∑' m : ℕ, g m := by
  have hfin : (∑ k : Fin (K + 1), if j < k.val then g (k.val - j) else 0) =
      ∑ m ∈ Finset.range (K - j + 1), g m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if j < k then g (k - j) else 0),
      ← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ K + 1 by omega)]
    have hzero : (∑ k ∈ Finset.range (j + 1), if j < k then g (k - j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [ite_eq_right (by have := Finset.mem_range.mp hk; omega)]
    rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range]
    have h1 : ∀ d ∈ Finset.range (K + 1 - (j + 1)),
        (if j < j + 1 + d then g (j + 1 + d - j) else 0) = g (d + 1) := by
      intro d _
      rw [ite_eq_left (by omega), show j + 1 + d - j = d + 1 by omega]
    rw [Finset.sum_congr rfl h1, show K + 1 - (j + 1) = K - j by omega,
      Finset.sum_range_succ', hg0, add_zero]
  have htail : (∑' m : ℕ, if K < j + m then g m else 0) =
      ∑' m : ℕ, ((Finset.range (K - j + 1) : Set ℕ)ᶜ).indicator g m := by
    refine tsum_congr fun m => ?_
    have hiff : K < j + m ↔ m ∈ (Finset.range (K - j + 1) : Set ℕ)ᶜ := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]; omega
    by_cases hm : K < j + m
    · rw [ite_eq_left hm, Set.indicator_of_mem (hiff.mp hm)]
    · rw [ite_eq_right hm, Set.indicator_of_notMem (mt hiff.mpr hm)]
  rw [hfin, htail, ← tsum_subtype (Finset.range (K - j + 1) : Set ℕ)ᶜ g]
  exact hg.sum_add_tsum_compl (s := Finset.range (K - j + 1))

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
variable (s : ℕ → ℝ) (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
variable (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m)

/-- Source: gonzalez_casanova_spano2018, Proposition 2.9, Eq. 17, p. 15. -/
noncomputable def xiASGCappedQ (K : ℕ) :
    Matrix (Option (Fin (K + 1))) (Option (Fin (K + 1))) ℝ
  | none, _ => 0
  | some j, none => (j.val : ℝ) * ∑' m : ℕ, if K < j.val + m then s m else 0
  | some j, some k =>
    if k.val < j.val then xiBlockRateNat Ξ j.val k.val
    else if j.val < k.val then (j.val : ℝ) * s (k.val - j.val)
    else xiBlockRateNat Ξ j.val j.val - (j.val : ℝ) * ∑' m : ℕ, s m

/-- Source: gonzalez_casanova_spano2018, Proposition 2.9, Eq. 17, p. 15. -/
noncomputable def xiASGCappedChain (K : ℕ) : RateChain (Option (Fin (K + 1))) where
  Q := xiASGCappedQ Ξ s K
  off_diag_nonneg x y hxy := by
    cases x with
    | none => simp [xiASGCappedQ]
    | some j =>
      cases y with
      | none =>
        simp only [xiASGCappedQ]
        exact mul_nonneg (Nat.cast_nonneg _)
          (tsum_nonneg fun m => by split_ifs; exacts [hs_nn m, le_rfl])
      | some k =>
        have hjk : j.val ≠ k.val := fun h => hxy (congrArg some (Fin.ext h))
        simp only [xiASGCappedQ]
        split_ifs with h1 h2
        · exact xiBlockRateNat_nonneg_of_ne Ξ (by omega)
        · exact mul_nonneg (Nat.cast_nonneg _) (hs_nn _)
        · omega
  row_sum x := by
    cases x with
    | none => simp [xiASGCappedQ]
    | some j =>
      rw [Fintype.sum_option]
      simp only [xiASGCappedQ]
      have hsplit_sum : (∑ k : Fin (K + 1),
          if k.val < j.val then xiBlockRateNat Ξ j.val k.val
          else if j.val < k.val then (j.val : ℝ) * s (k.val - j.val)
          else xiBlockRateNat Ξ j.val j.val - (j.val : ℝ) * ∑' m : ℕ, s m) =
          (∑ k : Fin (K + 1), if k.val ≤ j.val then xiBlockRateNat Ξ j.val k.val else 0) +
          (j.val : ℝ) * (∑ k : Fin (K + 1), if j.val < k.val then s (k.val - j.val) else 0) -
          (j.val : ℝ) * ∑' m : ℕ, s m := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have hself : (j.val : ℝ) * ∑' m : ℕ, s m =
            ∑ k : Fin (K + 1), if k = j then (j.val : ℝ) * ∑' m : ℕ, s m else 0 := by
          simp
        rw [hself, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k.val < j.val
        · have h2 : k.val ≤ j.val := h1.le
          have h3 : ¬ (j.val < k.val) := by omega
          have h4 : k ≠ j := fun h => by subst h; omega
          simp [h1, h2, h3, h4]
        · by_cases h2 : j.val < k.val
          · have h3 : ¬ (k.val ≤ j.val) := by omega
            have h4 : k ≠ j := fun h => by subst h; omega
            simp [h1, h2, h3, h4]
          · have hkj : k = j := Fin.ext (by omega)
            subst hkj
            simp
      rw [hsplit_sum]
      have hcoal : (∑ k : Fin (K + 1),
          if k.val ≤ j.val then xiBlockRateNat Ξ j.val k.val else 0) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ j.val then xiBlockRateNat Ξ j.val k else 0),
          ← Finset.sum_range_add_sum_Ico _ (show j.val + 1 ≤ K + 1 by omega)]
        have h1 : ∀ k ∈ Finset.range (j.val + 1),
            (if k ≤ j.val then xiBlockRateNat Ξ j.val k else 0) = xiBlockRateNat Ξ j.val k := by
          intro k hk; rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        have h2 : ∑ k ∈ Finset.Ico (j.val + 1) (K + 1),
            (if k ≤ j.val then xiBlockRateNat Ξ j.val k else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
        rw [Finset.sum_congr rfl h1, h2, add_zero]
        exact xiBlockRateNat_row_sum Ξ j.val
      rw [hcoal, zero_add]
      have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
      have hbr := tsum_split_shift_fin hs0 hs K j.val (Nat.lt_succ_iff.mp j.isLt)
      linarith [congrArg ((j.val : ℝ) * ·) hbr]

/-- Linear Lyapunov function `V_K(some j) = j`, `V_K(none) = K + 1`. -/
def xiASGLyapunov (K : ℕ) : Option (Fin (K + 1)) → ℝ
  | none => (K + 1 : ℝ)
  | some j => (j.val : ℝ)

theorem xiASGLyapunov_nonneg (K : ℕ) (x : Option (Fin (K + 1))) : 0 ≤ xiASGLyapunov K x := by
  cases x with
  | none => simp only [xiASGLyapunov]; positivity
  | some j => simp only [xiASGLyapunov, Nat.cast_nonneg]

theorem xiASGCappedChain_lyapunov_drift (K : ℕ) (x : Option (Fin (K + 1))) :
    ∑ y, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).Q x y * xiASGLyapunov K y ≤
      (∑' m : ℕ, (m : ℝ) * s m) * xiASGLyapunov K x := by
  set S1 : ℝ := ∑' m : ℕ, (m : ℝ) * s m
  have hS1 : 0 ≤ S1 := tsum_nonneg fun m => mul_nonneg (Nat.cast_nonneg m) (hs_nn m)
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  cases x with
  | none =>
    simp only [xiASGCappedChain, xiASGCappedQ, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg hS1 (xiASGLyapunov_nonneg K none)
  | some j =>
    have hsub : (∑ y, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).Q (some j) y * xiASGLyapunov K y) =
        ∑ y, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).Q (some j) y *
          (xiASGLyapunov K y - xiASGLyapunov K (some j)) := by
      have h0 : ∑ y, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).Q (some j) y *
          xiASGLyapunov K (some j) = 0 := by
        rw [← Finset.sum_mul, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).row_sum, zero_mul]
      calc _ = (∑ y, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).Q (some j) y * xiASGLyapunov K y) -
            ∑ y, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).Q (some j) y *
              xiASGLyapunov K (some j) := by rw [h0, sub_zero]
        _ = _ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsub, Fintype.sum_option]
    simp only [xiASGCappedChain, xiASGCappedQ, xiASGLyapunov]
    have hfin_le : (∑ k : Fin (K + 1),
        (if k.val < j.val then xiBlockRateNat Ξ j.val k.val
         else if j.val < k.val then (j.val : ℝ) * s (k.val - j.val)
         else xiBlockRateNat Ξ j.val j.val - (j.val : ℝ) * ∑' m : ℕ, s m) *
        ((k.val : ℝ) - (j.val : ℝ))) ≤
        (j.val : ℝ) * ∑ k : Fin (K + 1),
          if j.val < k.val then ((k.val - j.val : ℕ) : ℝ) * s (k.val - j.val) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h1 : k.val < j.val
      · have h2 : ¬ (j.val < k.val) := by omega
        simp only [h1, h2, ↓reduceIte]
        have hq : 0 ≤ xiBlockRateNat Ξ j.val k.val := xiBlockRateNat_nonneg_of_ne Ξ (by omega)
        have hd : (k.val : ℝ) - (j.val : ℝ) ≤ 0 := by
          have : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h1.le
          linarith
        exact (mul_nonpos_of_nonneg_of_nonpos hq hd).trans_eq (by ring)
      · by_cases h2 : j.val < k.val
        · simp only [h1, h2, ↓reduceIte, Nat.cast_sub h2.le]
          ring_nf
          exact le_rfl
        · have hkj : k.val = j.val := by omega
          simp [hkj]
    have hover_le : ((j.val : ℝ) * ∑' m : ℕ, if K < j.val + m then s m else 0) *
        ((K + 1 : ℝ) - (j.val : ℝ)) ≤
        (j.val : ℝ) * ∑' m : ℕ, if K < j.val + m then (m : ℝ) * s m else 0 := by
      rw [mul_assoc, ← tsum_mul_right]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsumm1 : Summable (fun m : ℕ =>
          (if K < j.val + m then s m else 0) * ((K + 1 : ℝ) - j.val)) :=
        (Summable.of_nonneg_of_le (fun m => by split_ifs; exacts [hs_nn m, le_rfl])
          (fun m => by split_ifs; exacts [le_rfl, hs_nn m]) hs).mul_right _
      have hsumm2 : Summable (fun m : ℕ => if K < j.val + m then (m : ℝ) * s m else 0) :=
        Summable.of_nonneg_of_le
          (fun m => by split_ifs; exacts [mul_nonneg (Nat.cast_nonneg _) (hs_nn m), le_rfl])
          (fun m => by split_ifs; exacts [le_rfl, mul_nonneg (Nat.cast_nonneg _) (hs_nn m)]) hs_sum
      refine Summable.tsum_le_tsum (fun m => ?_) hsumm1 hsumm2
      split_ifs with hm
      · have hle : (K + 1 : ℝ) - (j.val : ℝ) ≤ (m : ℝ) := by
          have : K + 1 ≤ j.val + m := by omega
          have hcast : (K : ℝ) + 1 ≤ (j.val : ℝ) + (m : ℝ) := by exact_mod_cast this
          linarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (hs_nn m)
      · simp
    have hsplit_m := tsum_split_shift_fin (g := fun m : ℕ => (m : ℝ) * s m)
      (by simp) hs_sum K j.val (Nat.lt_succ_iff.mp j.isLt)
    calc _ ≤ (j.val : ℝ) * (∑' m : ℕ, if K < j.val + m then (m : ℝ) * s m else 0) +
          (j.val : ℝ) * (∑ k : Fin (K + 1),
            if j.val < k.val then ((k.val - j.val : ℕ) : ℝ) * s (k.val - j.val) else 0) :=
          add_le_add hover_le hfin_le
      _ = (j.val : ℝ) * ((∑ k : Fin (K + 1),
            if j.val < k.val then ((k.val - j.val : ℕ) : ℝ) * s (k.val - j.val) else 0) +
          (∑' m : ℕ, if K < j.val + m then (m : ℝ) * s m else 0)) := by ring
      _ = S1 * (j.val : ℝ) := by rw [hsplit_m, mul_comm]

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, pp. 17–18. -/
theorem xiASGCappedChain_overflow_le (K : ℕ) (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some n) none ≤
      (n.val : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t) / (K + 1 : ℝ) := by
  let R := xiASGCappedChain Ξ s hs0 hs_nn hs_sum K
  set S1 : ℝ := ∑' m : ℕ, (m : ℝ) * s m
  let H : ℝ → ℝ := fun u => Real.exp (-S1 * u) * ∑ y, R.semigroup u (some n) y * xiASGLyapunov K y
  have hH_deriv (u : ℝ) :
      HasDerivAt H (Real.exp (-S1 * u) * ∑ y, R.semigroup u (some n) y *
        ((∑ z, R.Q y z * xiASGLyapunov K z) - S1 * xiASGLyapunov K y)) u := by
    have hE : HasDerivAt (fun v => Real.exp (-S1 * v)) (Real.exp (-S1 * u) * (-S1)) u := by
      have h1 := ((hasDerivAt_id u).const_mul (-S1)).exp
      simpa only [id_eq, mul_one] using h1
    have hS : HasDerivAt (fun v => ∑ y, R.semigroup v (some n) y * xiASGLyapunov K y)
        (∑ y, (R.semigroup u * R.Q) (some n) y * xiASGLyapunov K y) u := by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
        (R.hasDerivAt_semigroup u (some n) y).mul_const (xiASGLyapunov K y)
      simpa only [Finset.sum_apply] using this
    have hprod := hE.mul hS
    convert hprod using 1
    have hswap : (∑ y, (R.semigroup u * R.Q) (some n) y * xiASGLyapunov K y) =
        ∑ y, R.semigroup u (some n) y * ∑ z, R.Q y z * xiASGLyapunov K z := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hS1 : (∑ y, R.semigroup u (some n) y * (S1 * xiASGLyapunov K y)) =
        S1 * ∑ y, R.semigroup u (some n) y * xiASGLyapunov K y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hS1]
    ring
  have hanti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun u _ => (hH_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hH_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hH_deriv u).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      refine Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos
        (R.semigroup_nonneg hu0 (some n) y) ?_
      linarith [xiASGCappedChain_lyapunov_drift Ξ s hs0 hs_nn hs_sum K y]
  have hHt_le : H t ≤ H 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hH0 : H 0 = (n.val : ℝ) := by
    simp [H, R.semigroup_zero, Matrix.one_apply, xiASGLyapunov]
  rw [hH0] at hHt_le
  have hsum_le : ∑ y, R.semigroup t (some n) y * xiASGLyapunov K y ≤
      (n.val : ℝ) * Real.exp (S1 * t) := by
    have h1 := mul_le_mul_of_nonneg_left hHt_le (Real.exp_pos (S1 * t)).le
    dsimp only [H] at h1
    rw [← mul_assoc, ← Real.exp_add, show S1 * t + -S1 * t = 0 by ring, Real.exp_zero, one_mul,
      mul_comm] at h1
    exact h1
  have hterm : R.semigroup t (some n) none * (K + 1 : ℝ) ≤
      ∑ y, R.semigroup t (some n) y * xiASGLyapunov K y := by
    change R.semigroup t (some n) none * xiASGLyapunov K none ≤ _
    exact Finset.single_le_sum
      (f := fun y => R.semigroup t (some n) y * xiASGLyapunov K y)
      (fun y _ => mul_nonneg (R.semigroup_nonneg ht _ _) (xiASGLyapunov_nonneg K y))
      (Finset.mem_univ none)
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).mpr (hterm.trans hsum_le)

/-- Capped Ξ-ASG dual expectation. -/
noncomputable def xiASGCapExpect (K : ℕ) (v : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if hn : n ≤ K then
    ∑ j : Fin (K + 1),
      (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some ⟨n, by omega⟩) (some j) * v j.val
  else 0

theorem xiASGCapExpect_of_le (K : ℕ) (v : ℕ → ℝ) (n : Fin (K + 1)) (t : ℝ) :
    xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n.val t =
      ∑ j : Fin (K + 1),
        (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some n) (some j) * v j.val :=
  dite_eq_left (Nat.lt_succ_iff.mp n.isLt)

theorem abs_xiASGCapExpect_le (K : ℕ) (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ m, |v m| ≤ B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t| ≤ B := by
  unfold xiASGCapExpect
  split_ifs with hn
  · let R := xiASGCappedChain Ξ s hs0 hs_nn hs_sum K
    let i : Option (Fin (K + 1)) := some ⟨n, by omega⟩
    calc |∑ j : Fin (K + 1), R.semigroup t i (some j) * v j.val|
        ≤ ∑ j : Fin (K + 1), |R.semigroup t i (some j) * v j.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (K + 1), R.semigroup t i (some j) * B := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (R.semigroup_nonneg ht i (some j))]
          exact mul_le_mul_of_nonneg_left (hv j.val) (R.semigroup_nonneg ht i (some j))
      _ = (∑ j : Fin (K + 1), R.semigroup t i (some j)) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          have hrow := R.semigroup_row_sum t i
          rw [Fintype.sum_option] at hrow
          linarith [R.semigroup_nonneg ht i none]
      _ = B := one_mul B
  · simpa using hB

theorem xiASGMomentSystem_cap_approx (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ n u, 0 ≤ u → |f n u| ≤ B) (K : ℕ)
    (hderiv : ∀ n ≤ K, ∀ u, 0 ≤ u →
      HasDerivWithinAt (f n)
        ((∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * f j u) +
          ∑' m : ℕ, (n : ℝ) * s m * (f (n + m) u - f n u)) (Ici u) u)
    (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |f n.val t - xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => f j 0) n.val t| ≤
      B * (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some n) none := by
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  let R := xiASGCappedChain Ξ s hs0 hs_nn hs_sum K
  let F : Option (Fin (K + 1)) → ℝ → ℝ
    | none, _ => 0
    | some j, u => f j.val u
  let G : Option (Fin (K + 1)) → ℝ → ℝ
    | none, _ => 0
    | some j, u => (j.val : ℝ) * ∑' m : ℕ, if K < j.val + m then s m * f (j.val + m) u else 0
  have hFc (x : Option (Fin (K + 1))) : Continuous (F x) := by
    cases x with
    | none => exact continuous_const
    | some j => exact hf j.val
  have hGc (x : Option (Fin (K + 1))) : ContinuousOn (G x) (Ici 0) := by
    cases x with
    | none => exact continuousOn_const
    | some j =>
      refine continuousOn_const.mul ?_
      refine continuousOn_tsum
        (fun m => by
          by_cases hm : K < j.val + m
          · simp only [hm, ↓reduceIte]; exact continuousOn_const.mul (hf (j.val + m)).continuousOn
          · simp only [hm, ↓reduceIte]; exact continuousOn_const)
        (hs.mul_right B) fun m u hu => ?_
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn m)]
        exact mul_le_mul_of_nonneg_left (hbound _ u hu) (hs_nn m)
      · rw [norm_zero]; exact mul_nonneg (hs_nn m) hB
  let F' : Option (Fin (K + 1)) → ℝ → ℝ := fun x u => F x (max 0 u)
  let G' : Option (Fin (K + 1)) → ℝ → ℝ := fun x u => G x (max 0 u)
  have hmax : Continuous (fun u : ℝ => max 0 u) := continuous_const.max continuous_id
  have hFc' (x : Option (Fin (K + 1))) : Continuous (F' x) := (hFc x).comp hmax
  have hGc' (x : Option (Fin (K + 1))) : Continuous (G' x) :=
    (hGc x).comp_continuous hmax fun u => le_max_left 0 u
  have hDF (x : Option (Fin (K + 1))) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (F' x) ((∑ y, R.Q x y * F' y u) + G' x u) (Ici u) u := by
    have hcongr : ∀ v ∈ Ici u, F' x v = F x v := fun v hv => by
      dsimp only [F']; rw [max_eq_right (hu.trans hv)]
    have hGeq : G' x u = G x u := by dsimp only [G']; rw [max_eq_right hu]
    have hFeq : ∀ y, F' y u = F y u := fun y => by dsimp only [F']; rw [max_eq_right hu]
    simp_rw [hFeq, hGeq]
    refine HasDerivWithinAt.congr_of_mem ?_ hcongr self_mem_Ici
    cases x with
    | none =>
      simpa only [F, G, R, xiASGCappedChain, xiASGCappedQ, zero_mul, Finset.sum_const_zero,
        add_zero] using hasDerivWithinAt_const u (Ici u) (0 : ℝ)
    | some j =>
      have hjK : j.val ≤ K := Nat.lt_succ_iff.mp j.isLt
      have hrhs : (∑ y, R.Q (some j) y * F y u) + G (some j) u =
          (∑ k ∈ Finset.range (j.val + 1), xiBlockRateNat Ξ j.val k * f k u) +
            ∑' m : ℕ, (j.val : ℝ) * s m * (f (j.val + m) u - f j.val u) := by
        rw [Fintype.sum_option]
        simp only [R, xiASGCappedChain, xiASGCappedQ, F, G, mul_zero, zero_add]
        have hsum_k : (∑ k : Fin (K + 1),
            (if k.val < j.val then xiBlockRateNat Ξ j.val k.val
             else if j.val < k.val then (j.val : ℝ) * s (k.val - j.val)
             else xiBlockRateNat Ξ j.val j.val - (j.val : ℝ) * ∑' m : ℕ, s m) * f k.val u) =
            (∑ k ∈ Finset.range (j.val + 1), xiBlockRateNat Ξ j.val k * f k u) +
            (j.val : ℝ) * (∑ k : Fin (K + 1),
              if j.val < k.val then s (k.val - j.val) * f k.val u else 0) -
            (j.val : ℝ) * (∑' m : ℕ, s m) * f j.val u := by
          have h1 : (∑ k : Fin (K + 1),
              (if k.val < j.val then xiBlockRateNat Ξ j.val k.val
               else if j.val < k.val then (j.val : ℝ) * s (k.val - j.val)
               else xiBlockRateNat Ξ j.val j.val - (j.val : ℝ) * ∑' m : ℕ, s m) * f k.val u) =
              (∑ k : Fin (K + 1),
                if k.val ≤ j.val then xiBlockRateNat Ξ j.val k.val * f k.val u else 0) +
              (j.val : ℝ) * (∑ k : Fin (K + 1),
                if j.val < k.val then s (k.val - j.val) * f k.val u else 0) -
              (∑ k : Fin (K + 1),
                if k = j then (j.val : ℝ) * (∑' m : ℕ, s m) * f j.val u else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hlt : k.val < j.val
            · have hne : k ≠ j := fun h => by subst h; omega
              simp [hlt, hlt.le, show ¬ (j.val < k.val) by omega, hne]
            · by_cases hgt : j.val < k.val
              · have hne : k ≠ j := fun h => by subst h; omega
                simp [hlt, hgt, show ¬ (k.val ≤ j.val) by omega, hne, mul_assoc]
              · have hkj : k = j := Fin.ext (by omega)
                subst hkj
                simp only [lt_self_iff_false, le_rfl, ↓reduceIte, mul_zero, add_zero]
                ring
          rw [h1]
          have hself : (∑ k : Fin (K + 1),
              if k = j then (j.val : ℝ) * (∑' m : ℕ, s m) * f j.val u else 0) =
              (j.val : ℝ) * (∑' m : ℕ, s m) * f j.val u := by simp
          have hcoal : (∑ k : Fin (K + 1),
              if k.val ≤ j.val then xiBlockRateNat Ξ j.val k.val * f k.val u else 0) =
              ∑ k ∈ Finset.range (j.val + 1), xiBlockRateNat Ξ j.val k * f k u := by
            rw [Fin.sum_univ_eq_sum_range
              (fun k => if k ≤ j.val then xiBlockRateNat Ξ j.val k * f k u else 0),
              ← Finset.sum_range_add_sum_Ico _ (show j.val + 1 ≤ K + 1 by omega)]
            have hA : ∀ k ∈ Finset.range (j.val + 1),
                (if k ≤ j.val then xiBlockRateNat Ξ j.val k * f k u else 0) =
                  xiBlockRateNat Ξ j.val k * f k u := by
              intro k hk; rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
            have hB' : ∑ k ∈ Finset.Ico (j.val + 1) (K + 1),
                (if k ≤ j.val then xiBlockRateNat Ξ j.val k * f k u else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              rw [ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
            rw [Finset.sum_congr rfl hA, hB', add_zero]
          rw [hself, hcoal]
        rw [hsum_k]
        have hbr_summ : Summable (fun m : ℕ => s m * f (j.val + m) u) :=
          Summable.of_norm_bounded (hs.mul_right B) fun m => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn m)]
            exact mul_le_mul_of_nonneg_left (hbound _ u hu) (hs_nn m)
        have hbr_eq : (∑ k : Fin (K + 1),
            if j.val < k.val then s (k.val - j.val) * f k.val u else 0) +
            (∑' m : ℕ, if K < j.val + m then s m * f (j.val + m) u else 0) =
            ∑' m : ℕ, s m * f (j.val + m) u := by
          have hsh := tsum_split_shift_fin (g := fun m : ℕ => s m * f (j.val + m) u)
            (by simp [hs0]) hbr_summ K j.val hjK
          rw [← hsh]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hgt : j.val < k.val
          · rw [ite_eq_left hgt, ite_eq_left hgt, show j.val + (k.val - j.val) = k.val by omega]
          · rw [ite_eq_right hgt, ite_eq_right hgt]
        have hdiff_tsum : (∑' m : ℕ, (j.val : ℝ) * s m * (f (j.val + m) u - f j.val u)) =
            (j.val : ℝ) * (∑' m : ℕ, s m * f (j.val + m) u) -
              (j.val : ℝ) * (∑' m : ℕ, s m) * f j.val u := by
          have hsub_eq : (fun m : ℕ => (j.val : ℝ) * s m * (f (j.val + m) u - f j.val u)) =
              fun m => (j.val : ℝ) * (s m * f (j.val + m) u) -
                (j.val : ℝ) * (s m * f j.val u) := by
            funext m; ring
          rw [hsub_eq, Summable.tsum_sub (hbr_summ.mul_left _) ((hs.mul_right _).mul_left _),
            tsum_mul_left, tsum_mul_left, tsum_mul_right]
          ring
        rw [hdiff_tsum, ← hbr_eq]
        ring
      rw [hrhs]
      exact hderiv j.val hjK u hu
  have hv := rateChain_variation_of_constants R F' G' hFc' hGc' hDF ht (some n)
  have heq : f n.val t - xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => f j 0) n.val t =
      ∫ u in (0 : ℝ)..t, ∑ x, R.semigroup (t - u) (some n) x * G' x u := by
    have h1 : F' (some n) t = f n.val t := by simp [F', F, max_eq_right ht]
    have h2 : (∑ y, R.semigroup t (some n) y * F' y 0) =
        xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => f j 0) n.val t := by
      rw [Fintype.sum_option, xiASGCapExpect_of_le]
      simp [F', F, R]
    rw [← h1, ← h2, hv, add_sub_cancel_left]
  rw [heq]
  have hG_bound (x : Option (Fin (K + 1))) (u : ℝ) (hu : 0 ≤ u) :
      |G' x u| ≤ B * R.Q x none := by
    cases x with
    | none => simp [G', G, R, xiASGCappedChain, xiASGCappedQ]
    | some j =>
      simp only [G', G, R, xiASGCappedChain, xiASGCappedQ, max_eq_right hu]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsumm_g : Summable (fun m : ℕ =>
          if K < j.val + m then s m * f (j.val + m) u else 0) :=
        Summable.of_norm_bounded (hs.mul_right B) fun m => by
          split_ifs
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn m)]
            exact mul_le_mul_of_nonneg_left (hbound _ u hu) (hs_nn m)
          · rw [norm_zero]; exact mul_nonneg (hs_nn m) hB
      have hsumm_tail : Summable (fun m : ℕ => if K < j.val + m then s m else 0) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs; exacts [hs_nn m, le_rfl])
          (fun m => by split_ifs; exacts [le_rfl, hs_nn m]) hs
      calc |∑' m : ℕ, if K < j.val + m then s m * f (j.val + m) u else 0|
          = ‖∑' m : ℕ, if K < j.val + m then s m * f (j.val + m) u else 0‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖if K < j.val + m then s m * f (j.val + m) u else 0‖ :=
            norm_tsum_le_tsum_norm hsumm_g.norm
        _ ≤ ∑' m : ℕ, B * (if K < j.val + m then s m else 0) := by
            refine Summable.tsum_le_tsum (fun m => ?_) hsumm_g.norm (hsumm_tail.mul_left B)
            split_ifs
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn m), mul_comm B]
              exact mul_le_mul_of_nonneg_left (hbound _ u hu) (hs_nn m)
            · simp
        _ = B * ∑' m : ℕ, if K < j.val + m then s m else 0 := tsum_mul_left
  let φ : ℝ → ℝ := fun u => ∑ x, R.semigroup (t - u) (some n) x * G' x u
  let ψ : ℝ → ℝ := fun u => B * ∑ x, R.semigroup (t - u) (some n) x * R.Q x none
  have hφc : Continuous φ := continuous_finsetSum _ fun x _ =>
    ((continuous_iff_continuousAt.mpr fun v => (R.hasDerivAt_semigroup v _ _).continuousAt).comp
      (continuous_const.sub continuous_id)).mul (hGc' x)
  have hψc : Continuous ψ := continuous_const.mul (continuous_finsetSum _ fun x _ =>
    ((continuous_iff_continuousAt.mpr fun v => (R.hasDerivAt_semigroup v _ _).continuousAt).comp
      (continuous_const.sub continuous_id)).mul continuous_const)
  have hle_pt : ∀ u ∈ Icc (0 : ℝ) t, |φ u| ≤ ψ u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    calc |φ u| ≤ ∑ x, |R.semigroup (t - u) (some n) x * G' x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, R.semigroup (t - u) (some n) x * (B * R.Q x none) :=
          Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg (R.semigroup_nonneg htu _ _)]
            exact mul_le_mul_of_nonneg_left (hG_bound x u hu0) (R.semigroup_nonneg htu _ _)
      _ = ψ u := by
          dsimp only [ψ]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hint_ψ : ∫ u in (0 : ℝ)..t, ψ u = B * R.semigroup t (some n) none := by
    have hderiv_p : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun v => -B * R.semigroup (t - v) (some n) none) (ψ u) u := by
      intro u _
      have hd := (R.hasDerivAt_semigroup (t - u) (some n) none).comp u
        ((hasDerivAt_const u t).sub (hasDerivAt_id u))
      have hd' : HasDerivAt (fun v => -B * R.semigroup (t - v) (some n) none)
          (-B * ((R.semigroup (t - u) * R.Q) (some n) none * (0 - 1))) u := hd.const_mul (-B)
      refine hd'.congr_deriv ?_
      dsimp only [ψ]
      rw [Matrix.mul_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_p (hψc.intervalIntegrable 0 t)]
    have h0 : R.semigroup 0 (some n) none = 0 := by
      rw [R.semigroup_zero, Matrix.one_apply_ne (by simp)]
    rw [sub_self, h0, sub_zero, mul_zero, zero_sub, neg_mul, neg_neg]
  calc |∫ u in (0 : ℝ)..t, φ u|
      ≤ ∫ u in (0 : ℝ)..t, |φ u| := intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ u in (0 : ℝ)..t, ψ u :=
        intervalIntegral.integral_mono_on ht (hφc.abs.intervalIntegrable 0 t)
          (hψc.intervalIntegrable 0 t) hle_pt
    _ = B * R.semigroup t (some n) none := hint_ψ

include hs0 hs_nn hs_sum in
theorem xiASGMomentSystem_eq_zero (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ n u, 0 ≤ u → |f n u| ≤ B) (hzero : ∀ n, f n 0 = 0)
    (hderiv : ∀ n u, 0 ≤ u →
      HasDerivWithinAt (f n)
        ((∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * f j u) +
          ∑' m : ℕ, (n : ℝ) * s m * (f (n + m) u - f n u)) (Ici u) u) :
    ∀ n t, 0 ≤ t → f n t = 0 := by
  intro n t ht
  set C : ℝ := B * ((n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t))
  have hlim : Tendsto (fun K : ℕ => C / ((K : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1) |> fun h => by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hle : ∀ᶠ K : ℕ in atTop, |f n t| ≤ C / ((K : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop n] with K hK
    have h1 := xiASGMomentSystem_cap_approx Ξ s hs0 hs_nn hs_sum f hf hB hbound K
      (fun m _ u hu => hderiv m u hu) ⟨n, by omega⟩ ht
    have hcap0 : xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => f j 0) n t = 0 := by
      rw [xiASGCapExpect, dite_eq_left hK]
      simp [hzero]
    rw [hcap0, sub_zero] at h1
    have h2 := xiASGCappedChain_overflow_le Ξ s hs0 hs_nn hs_sum K ⟨n, by omega⟩ ht
    calc |f n t|
        ≤ B * (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some ⟨n, by omega⟩) none := h1
      _ ≤ B * ((n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t) / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 hB
      _ = C / ((K : ℝ) + 1) := by dsimp only [C]; ring
  exact abs_nonpos_iff.mp (ge_of_tendsto hlim hle)

theorem abs_xiASGCapExpect_sub_le {K L : ℕ} (hKL : K ≤ L) (v : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ m, |v m| ≤ B) (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |xiASGCapExpect Ξ s hs0 hs_nn hs_sum L v n.val t -
      xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n.val t| ≤
      B * (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some n) none := by
  let f : ℕ → ℝ → ℝ := fun j u => xiASGCapExpect Ξ s hs0 hs_nn hs_sum L v j u
  have hf (j : ℕ) : Continuous (f j) := by
    dsimp only [f, xiASGCapExpect]
    split_ifs with hj
    · exact continuous_finsetSum _ fun m _ =>
        (continuous_iff_continuousAt.mpr fun u =>
          ((xiASGCappedChain Ξ s hs0 hs_nn hs_sum L).hasDerivAt_semigroup u _ _).continuousAt).mul
          continuous_const
    · exact continuous_const
  have hbnd (j : ℕ) (u : ℝ) (hu : 0 ≤ u) : |f j u| ≤ B :=
    abs_xiASGCapExpect_le Ξ s hs0 hs_nn hs_sum L v hB hv j hu
  have hderiv : ∀ j ≤ K, ∀ u, 0 ≤ u →
      HasDerivWithinAt (f j)
        ((∑ k ∈ Finset.range (j + 1), xiBlockRateNat Ξ j k * f k u) +
          ∑' m : ℕ, (j : ℝ) * s m * (f (j + m) u - f j u)) (Ici u) u := by
    intro j hjK u hu
    have hjL : j ≤ L := hjK.trans hKL
    have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
    let RL := xiASGCappedChain Ξ s hs0 hs_nn hs_sum L
    let jf : Fin (L + 1) := ⟨j, by omega⟩
    have hfun : f j = fun w => ∑ m : Fin (L + 1), RL.semigroup w (some jf) (some m) * v m.val := by
      funext w
      exact xiASGCapExpect_of_le Ξ s hs0 hs_nn hs_sum L v jf w
    rw [hfun]
    have hsum_d : HasDerivAt
        (fun w => ∑ m : Fin (L + 1), RL.semigroup w (some jf) (some m) * v m.val)
        (∑ m : Fin (L + 1), (RL.Q * RL.semigroup u) (some jf) (some m) * v m.val) u := by
      simpa only [Finset.sum_apply] using
        HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
          (RL.hasDerivAt_semigroup' u (some jf) (some m)).mul_const (v m.val)
    refine hsum_d.hasDerivWithinAt.congr_deriv ?_
    have hswap : (∑ m : Fin (L + 1), (RL.Q * RL.semigroup u) (some jf) (some m) * v m.val) =
        ∑ y : Option (Fin (L + 1)), RL.Q (some jf) y *
          ∑ m : Fin (L + 1), RL.semigroup u y (some m) * v m.val := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Fintype.sum_option]
    have hnone_zero : ∑ m : Fin (L + 1), RL.semigroup u none (some m) * v m.val = 0 := by
      have habsorb (m : Fin (L + 1)) : RL.semigroup u none (some m) = 0 := by
        have hconst : ∀ w, HasDerivAt (fun w => RL.semigroup w none (some m)) 0 w := by
          intro w
          have hd := RL.hasDerivAt_semigroup' w none (some m)
          convert hd using 1
          simp [Matrix.mul_apply, RL, xiASGCappedChain, xiASGCappedQ]
        have h0 : RL.semigroup 0 none (some m) = 0 := by
          rw [RL.semigroup_zero, Matrix.one_apply_ne (by simp)]
        have heq := is_const_of_deriv_eq_zero (fun w => (hconst w).differentiableAt)
          (fun w => (hconst w).deriv) u 0
        exact heq.trans h0
      simp [habsorb]
    rw [hnone_zero, mul_zero, zero_add]
    have hfeq (k : Fin (L + 1)) :
        (∑ m : Fin (L + 1), RL.semigroup u (some k) (some m) * v m.val) = f k.val u :=
      (xiASGCapExpect_of_le Ξ s hs0 hs_nn hs_sum L v k u).symm
    simp_rw [hfeq]
    simp only [RL, xiASGCappedChain, xiASGCappedQ, jf]
    have hsplit : (∑ k : Fin (L + 1),
        (if k.val < j then xiBlockRateNat Ξ j k.val
         else if j < k.val then (j : ℝ) * s (k.val - j)
         else xiBlockRateNat Ξ j j - (j : ℝ) * ∑' m : ℕ, s m) * f k.val u) =
        (∑ k ∈ Finset.range (j + 1), xiBlockRateNat Ξ j k * f k u) +
        (j : ℝ) * (∑ k : Fin (L + 1), if j < k.val then s (k.val - j) * f k.val u else 0) -
        (j : ℝ) * (∑' m : ℕ, s m) * f j u := by
      have h1 : (∑ k : Fin (L + 1),
          (if k.val < j then xiBlockRateNat Ξ j k.val
           else if j < k.val then (j : ℝ) * s (k.val - j)
           else xiBlockRateNat Ξ j j - (j : ℝ) * ∑' m : ℕ, s m) * f k.val u) =
          (∑ k : Fin (L + 1), if k.val ≤ j then xiBlockRateNat Ξ j k.val * f k.val u else 0) +
          (j : ℝ) * (∑ k : Fin (L + 1), if j < k.val then s (k.val - j) * f k.val u else 0) -
          (∑ k : Fin (L + 1), if k = jf then (j : ℝ) * (∑' m : ℕ, s m) * f j u else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hlt : k.val < j
        · have hne : k ≠ jf := fun h => by subst h; simp [jf] at hlt
          simp [hlt, hlt.le, show ¬ (j < k.val) by omega, hne]
        · by_cases hgt : j < k.val
          · have hne : k ≠ jf := fun h => by subst h; simp [jf] at hgt
            simp [hlt, hgt, show ¬ (k.val ≤ j) by omega, hne, mul_assoc]
          · have hkj : k = jf := Fin.ext (by simp only [jf]; omega)
            subst hkj
            simp only [jf, lt_self_iff_false, le_rfl, ↓reduceIte, mul_zero, add_zero]
            ring
      rw [h1]
      have hself : (∑ k : Fin (L + 1), if k = jf then (j : ℝ) * (∑' m : ℕ, s m) * f j u else 0) =
          (j : ℝ) * (∑' m : ℕ, s m) * f j u := by simp
      have hcoal : (∑ k : Fin (L + 1),
          if k.val ≤ j then xiBlockRateNat Ξ j k.val * f k.val u else 0) =
          ∑ k ∈ Finset.range (j + 1), xiBlockRateNat Ξ j k * f k u := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ j then xiBlockRateNat Ξ j k * f k u else 0),
          ← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ L + 1 by omega)]
        have hA : ∀ k ∈ Finset.range (j + 1),
            (if k ≤ j then xiBlockRateNat Ξ j k * f k u else 0) = xiBlockRateNat Ξ j k * f k u := by
          intro k hk; rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        have hB' : ∑ k ∈ Finset.Ico (j + 1) (L + 1),
            (if k ≤ j then xiBlockRateNat Ξ j k * f k u else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)]
        rw [Finset.sum_congr rfl hA, hB', add_zero]
      rw [hself, hcoal]
    rw [hsplit]
    have hf_zero_gt : ∀ m : ℕ, L < j + m → f (j + m) u = 0 := fun m hm => by
      simp [f, xiASGCapExpect, show ¬ (j + m ≤ L) by omega]
    have hbr_summ : Summable (fun m : ℕ => s m * f (j + m) u) :=
      Summable.of_norm_bounded (hs.mul_right B) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nn m)]
        exact mul_le_mul_of_nonneg_left (hbnd _ u hu) (hs_nn m)
    have hbr_eq : (∑ k : Fin (L + 1), if j < k.val then s (k.val - j) * f k.val u else 0) =
        ∑' m : ℕ, s m * f (j + m) u := by
      have hsh := tsum_split_shift_fin (g := fun m : ℕ => s m * f (j + m) u)
        (by simp [hs0]) hbr_summ L j hjL
      have htail0 : (∑' m : ℕ, if L < j + m then s m * f (j + m) u else 0) = 0 := by
        have hfun0 : (fun m : ℕ => if L < j + m then s m * f (j + m) u else 0) = fun _ => 0 := by
          funext m
          split_ifs with hm
          · rw [hf_zero_gt m hm, mul_zero]
          · rfl
        rw [hfun0, tsum_zero]
      rw [htail0, add_zero] at hsh
      rw [← hsh]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hgt : j < k.val
      · rw [ite_eq_left hgt, ite_eq_left hgt, show j + (k.val - j) = k.val by omega]
      · rw [ite_eq_right hgt, ite_eq_right hgt]
    have hdiff_tsum : (∑' m : ℕ, (j : ℝ) * s m * (f (j + m) u - f j u)) =
        (j : ℝ) * (∑' m : ℕ, s m * f (j + m) u) - (j : ℝ) * (∑' m : ℕ, s m) * f j u := by
      have hsub_eq : (fun m : ℕ => (j : ℝ) * s m * (f (j + m) u - f j u)) =
          fun m => (j : ℝ) * (s m * f (j + m) u) - (j : ℝ) * (s m * f j u) := by
        funext m; ring
      rw [hsub_eq, Summable.tsum_sub (hbr_summ.mul_left _) ((hs.mul_right _).mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_right]
      ring
    rw [hbr_eq, hdiff_tsum]
    ring
  have h0 : ∀ j : ℕ, j ≤ K → f j 0 = v j := by
    intro j hj
    have hjL : j ≤ L := hj.trans hKL
    simp [f, xiASGCapExpect, hjL, (xiASGCappedChain Ξ s hs0 hs_nn hs_sum L).semigroup_zero,
      Matrix.one_apply]
  have hcap0 : xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => f j 0) n.val t =
      xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n.val t := by
    rw [xiASGCapExpect_of_le, xiASGCapExpect_of_le]
    exact Finset.sum_congr rfl fun j _ => by rw [h0 j.val (Nat.lt_succ_iff.mp j.isLt)]
  rw [← hcap0]
  exact xiASGMomentSystem_cap_approx Ξ s hs0 hs_nn hs_sum f hf hB hbnd K hderiv n ht

/-- Unbounded non-explosive Ξ-ASG dual expectation. -/
noncomputable def xiASGExpect (v : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  limUnder atTop fun K => xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t

/-- Unbounded non-explosive Ξ-ASG transition probabilities. -/
noncomputable def xiASGTransition (t : ℝ) (n m : ℕ) : ℝ :=
  xiASGExpect Ξ s hs0 hs_nn hs_sum (fun j => if j = m then 1 else 0) n t

theorem tendsto_xiASGCapExpect (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ m, |v m| ≤ B)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t) atTop
      (𝓝 (xiASGExpect Ξ s hs0 hs_nn hs_sum v n t)) := by
  have hcauchy : CauchySeq fun K => xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := B * ((n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t))
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max (n : ℝ) (2 * C / ε))
    refine ⟨N0, fun K hK L hL => ?_⟩
    have hbound_le : ∀ a b, N0 ≤ a → a ≤ b →
        |xiASGCapExpect Ξ s hs0 hs_nn hs_sum b v n t -
          xiASGCapExpect Ξ s hs0 hs_nn hs_sum a v n t| < ε := by
      intro a b ha hab
      have hna : n ≤ a := by
        have : (n : ℝ) < N0 := (le_max_left _ _).trans_lt hN0
        have : n ≤ N0 := by exact_mod_cast this.le
        omega
      have h1 := abs_xiASGCapExpect_sub_le Ξ s hs0 hs_nn hs_sum hab v hB hv ⟨n, by omega⟩ ht
      have h2 := xiASGCappedChain_overflow_le Ξ s hs0 hs_nn hs_sum a ⟨n, by omega⟩ ht
      have h3 : B * ((n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t) / ((a : ℝ) + 1)) =
          C / ((a : ℝ) + 1) := by dsimp only [C]; ring
      have hC_lt : C / ((a : ℝ) + 1) < ε := by
        have ha_gt : 2 * C / ε < (a : ℝ) + 1 := by
          have : 2 * C / ε < N0 := (le_max_right _ _).trans_lt hN0
          have : (N0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          linarith
        have hC0 : 0 ≤ C := by dsimp only [C]; positivity
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < a + 1)]
        have hmul := (div_lt_iff₀ hε).mp ha_gt
        nlinarith
      exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2 hB).trans_lt (h3 ▸ hC_lt))
    rw [Real.dist_eq]
    rcases le_total K L with hKL | hLK
    · rw [abs_sub_comm]; exact hbound_le K L hK hKL
    · exact hbound_le L K hL hLK
  exact hcauchy.tendsto_limUnder

theorem xiASGTransition_nonneg {t : ℝ} (ht : 0 ≤ t) (n m : ℕ) :
    0 ≤ xiASGTransition Ξ s hs0 hs_nn hs_sum t n m := by
  refine ge_of_tendsto' (tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum
    (fun j => if j = m then 1 else 0) zero_le_one (fun j => by split_ifs <;> norm_num) n ht)
    fun K => ?_
  unfold xiASGCapExpect
  split_ifs
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg ((xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup_nonneg ht _ _)
        (by dsimp only; split_ifs <;> norm_num)
  · exact le_rfl

theorem hasSum_xiASGTransition_mul (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ m, |v m| ≤ B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m => xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m)
      (xiASGExpect Ξ s hs0 hs_nn hs_sum v n t) := by
  have hcap_single (K m : ℕ) (hnK : n ≤ K) (hmK : m ≤ K) :
      xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t =
        (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t
          (some ⟨n, by omega⟩) (some ⟨m, by omega⟩) := by
    rw [xiASGCapExpect, dite_eq_left hnK, Finset.sum_eq_single ⟨m, by omega⟩]
    · simp
    · intro j _ hj
      have : j.val ≠ m := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_le_one : ∀ F : Finset ℕ, ∑ m ∈ F, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m ≤ 1 := by
    intro F
    have htend : Tendsto (fun K => ∑ m ∈ F,
        xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t) atTop
        (𝓝 (∑ m ∈ F, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m)) :=
      tendsto_finsetSum F fun m _ => tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum
        (fun j => if j = m then 1 else 0) zero_le_one (fun j => by split_ifs <;> norm_num) n ht
    refine le_of_tendsto htend ?_
    obtain ⟨M, hM⟩ : ∃ M, ∀ m ∈ F, m ≤ M := ⟨F.sup id, fun m hm => Finset.le_sup (f := id) hm⟩
    filter_upwards [eventually_ge_atTop (max n M)] with K hK
    have hnK : n ≤ K := (le_max_left n M).trans hK
    have hFM : ∀ m ∈ F, m ≤ K := fun m hm => (hM m hm).trans ((le_max_right n M).trans hK)
    let R := xiASGCappedChain Ξ s hs0 hs_nn hs_sum K
    have hsum_eq : (∑ m ∈ F,
        xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t) =
        ∑ m ∈ F,
          if hm : m ≤ K then R.semigroup t (some ⟨n, by omega⟩) (some ⟨m, by omega⟩)
          else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [dite_eq_left (hFM m hm), hcap_single K m hnK (hFM m hm)]
    rw [hsum_eq]
    have hsub : (∑ m ∈ F,
        if hm : m ≤ K then R.semigroup t (some ⟨n, by omega⟩) (some ⟨m, by omega⟩) else 0) ≤
        ∑ j : Fin (K + 1), R.semigroup t (some ⟨n, by omega⟩) (some j) := by
      have hrew_fin : (∑ j : Fin (K + 1), R.semigroup t (some ⟨n, by omega⟩) (some j)) =
          ∑ m ∈ Finset.range (K + 1),
            if hm : m < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨m, hm⟩) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun m =>
          if hm : m < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨m, hm⟩) else 0)]
        exact Finset.sum_congr rfl fun j _ => by simp only [dite_eq_left j.isLt, Fin.eta]
      rw [hrew_fin]
      have hFsub : F ⊆ Finset.range (K + 1) :=
        fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (hFM m hm))
      refine (Finset.sum_congr rfl fun m hm => ?_).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun m _ _ => by
          split_ifs
          · exact R.semigroup_nonneg ht _ _
          · exact le_rfl)
      rw [dite_eq_left (hFM m hm), dite_eq_left (Nat.lt_succ_of_le (hFM m hm))]
    have hrow := R.semigroup_row_sum t (some ⟨n, by omega⟩)
    rw [Fintype.sum_option] at hrow
    linarith [R.semigroup_nonneg ht (some ⟨n, by omega⟩) none]
  have hsummP : Summable (fun m => xiASGTransition Ξ s hs0 hs_nn hs_sum t n m) :=
    summable_of_sum_le (fun m => xiASGTransition_nonneg Ξ s hs0 hs_nn hs_sum ht n m) hsum_le_one
  have hsummPv : Summable (fun m => xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m) :=
    Summable.of_norm_bounded (hsummP.mul_right B) fun m => by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (xiASGTransition_nonneg Ξ s hs0 hs_nn hs_sum ht n m)]
      exact mul_le_mul_of_nonneg_left (hv m)
        (xiASGTransition_nonneg Ξ s hs0 hs_nn hs_sum ht n m)
  suffices heq : xiASGExpect Ξ s hs0 hs_nn hs_sum v n t =
      ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m by
    rw [heq]; exact hsummPv.hasSum
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  set C : ℝ := (n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t)
  have hcap_w_low (M K : ℕ) (hnM : n ≤ M) (hMK : M ≤ K) :
      1 - 2 * C / ((M : ℝ) + 1) ≤
        ∑ m ∈ Finset.range (M + 1),
          xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t := by
    have hnK : n ≤ K := hnM.trans hMK
    let w : ℕ → ℝ := fun j => if j ≤ M then 1 else 0
    have hw : ∀ j, |w j| ≤ 1 := fun j => by dsimp only [w]; split_ifs <;> norm_num
    have hdiff := abs_xiASGCapExpect_sub_le Ξ s hs0 hs_nn hs_sum hMK w zero_le_one hw
      ⟨n, by omega⟩ ht
    have hMval : xiASGCapExpect Ξ s hs0 hs_nn hs_sum M w n t =
        1 - (xiASGCappedChain Ξ s hs0 hs_nn hs_sum M).semigroup t (some ⟨n, by omega⟩) none := by
      rw [xiASGCapExpect, dite_eq_left hnM]
      have hsum1 : (∑ j : Fin (M + 1),
          (xiASGCappedChain Ξ s hs0 hs_nn hs_sum M).semigroup t (some ⟨n, by omega⟩) (some j) *
            w j.val) =
          ∑ j : Fin (M + 1),
            (xiASGCappedChain Ξ s hs0 hs_nn hs_sum M).semigroup t (some ⟨n, by omega⟩) (some j) :=
        Finset.sum_congr rfl fun j _ => by simp [w, Nat.lt_succ_iff.mp j.isLt]
      rw [hsum1]
      have hrow :=
        (xiASGCappedChain Ξ s hs0 hs_nn hs_sum M).semigroup_row_sum t (some ⟨n, by omega⟩)
      rw [Fintype.sum_option] at hrow
      linarith
    have hKval : xiASGCapExpect Ξ s hs0 hs_nn hs_sum K w n t =
        ∑ m ∈ Finset.range (M + 1),
          xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t := by
      rw [xiASGCapExpect, dite_eq_left hnK]
      have hrewK : (∑ j : Fin (K + 1),
          (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t (some ⟨n, by omega⟩) (some j) *
            w j.val) =
          ∑ j ∈ Finset.range (K + 1),
            if hj : j < K + 1 then
              (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t
                (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * w j
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j =>
          if hj : j < K + 1 then
            (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t
              (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * w j
          else 0)]
        exact Finset.sum_congr rfl fun j _ => by simp only [dite_eq_left j.isLt, Fin.eta]
      rw [hrewK, ← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ K + 1 by omega)]
      have h0 : ∑ j ∈ Finset.Ico (M + 1) (K + 1),
          (if hj : j < K + 1 then
            (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t
              (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * w j
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        split_ifs
        · have : ¬ (j ≤ M) := by have := (Finset.mem_Ico.mp hj).1; omega
          simp [w, this]
        · rfl
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmK : m ≤ K := hmM.trans hMK
      rw [dite_eq_left (Nat.lt_succ_of_le hmK), hcap_single K m hnK hmK]
      simp [w, hmM]
    have hov := xiASGCappedChain_overflow_le Ξ s hs0 hs_nn hs_sum M ⟨n, by omega⟩ ht
    rw [hMval, hKval, one_mul, abs_le] at hdiff
    have hovC : (xiASGCappedChain Ξ s hs0 hs_nn hs_sum M).semigroup t (some ⟨n, by omega⟩) none ≤
        C / ((M : ℝ) + 1) := hov
    have h2C : 2 * (C / ((M : ℝ) + 1)) = 2 * C / ((M : ℝ) + 1) := by ring
    linarith [hdiff.1, hovC, h2C]
  have htailP (M : ℕ) (hnM : n ≤ M) :
      1 - ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m ≤
        2 * C / ((M : ℝ) + 1) := by
    have h1 : Tendsto (fun K => ∑ m ∈ Finset.range (M + 1),
        xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t) atTop
        (𝓝 (∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m)) :=
      tendsto_finsetSum _ fun m _ => tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum
        (fun j => if j = m then 1 else 0) zero_le_one (fun j => by split_ifs <;> norm_num) n ht
    have hge : 1 - 2 * C / ((M : ℝ) + 1) ≤
        ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m :=
      ge_of_tendsto h1 ((eventually_ge_atTop M).mono fun K hK => hcap_w_low M K hnM hK)
    linarith
  have hsumP_le : ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m ≤ 1 :=
    hsummP.tsum_le_of_sum_le hsum_le_one
  have hdiff_M (M : ℕ) (hnM : n ≤ M) :
      |xiASGExpect Ξ s hs0 hs_nn hs_sum v n t -
        ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m| ≤
        4 * B * C / ((M : ℝ) + 1) := by
    have hK_trunc : ∀ᶠ K in atTop,
        |xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t -
          ∑ m ∈ Finset.range (M + 1),
            xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t * v m| ≤
          B * (2 * C / ((M : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop M] with K hK
      have hnK : n ≤ K := hnM.trans hK
      let R := xiASGCappedChain Ξ s hs0 hs_nn hs_sum K
      have hcap_eq : xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t -
          ∑ m ∈ Finset.range (M + 1),
            xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t * v m =
          ∑ j ∈ Finset.Ico (M + 1) (K + 1),
            if hj : j < K + 1 then
              R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * v j
            else 0 := by
        rw [xiASGCapExpect, dite_eq_left hnK]
        have hrewK : (∑ j : Fin (K + 1),
            (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup t
              (some ⟨n, by omega⟩) (some j) * v j.val) =
            ∑ j ∈ Finset.range (K + 1),
              if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * v j
              else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun j =>
            if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * v j else 0)]
          exact Finset.sum_congr rfl fun j _ => by simp only [R, dite_eq_left j.isLt, Fin.eta]
        rw [hrewK, ← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ K + 1 by omega)]
        have hhead : (∑ j ∈ Finset.range (M + 1),
            if hj : j < K + 1 then
              R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * v j
            else 0) =
            ∑ m ∈ Finset.range (M + 1),
              xiASGCapExpect Ξ s hs0 hs_nn hs_sum K
                (fun j => if j = m then 1 else 0) n t * v m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmK : m ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hK
          rw [dite_eq_left (Nat.lt_succ_of_le hmK), hcap_single K m hnK hmK]
        rw [hhead, add_sub_cancel_left]
      rw [hcap_eq]
      have htail_sum : (∑ j ∈ Finset.Ico (M + 1) (K + 1),
          if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) else 0) ≤
          2 * C / ((M : ℝ) + 1) := by
        have htot : (∑ j ∈ Finset.range (K + 1),
            if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩)
            else 0) ≤ 1 := by
          rw [← Fin.sum_univ_eq_sum_range (fun j =>
            if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) else 0)]
          have hrow := R.semigroup_row_sum t (some ⟨n, by omega⟩)
          rw [Fintype.sum_option] at hrow
          have hfin : (∑ j : Fin (K + 1),
              if hj : j.val < K + 1 then
                R.semigroup t (some ⟨n, by omega⟩) (some ⟨j.val, hj⟩)
              else 0) =
              ∑ j : Fin (K + 1), R.semigroup t (some ⟨n, by omega⟩) (some j) :=
            Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
          rw [hfin]
          linarith [R.semigroup_nonneg ht (some ⟨n, by omega⟩) none]
        rw [← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ K + 1 by omega)] at htot
        have hhead' : (∑ j ∈ Finset.range (M + 1),
            if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) else 0) =
            ∑ m ∈ Finset.range (M + 1),
              xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmK : m ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hK
          rw [dite_eq_left (Nat.lt_succ_of_le hmK), hcap_single K m hnK hmK]
        rw [hhead'] at htot
        linarith [hcap_w_low M K hnM hK]
      calc |∑ j ∈ Finset.Ico (M + 1) (K + 1),
            if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * v j else 0|
          ≤ ∑ j ∈ Finset.Ico (M + 1) (K + 1),
              |if hj : j < K + 1 then
                R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) * v j
              else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico (M + 1) (K + 1),
              B * (if hj : j < K + 1 then
                R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩)
              else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · rw [abs_mul, abs_of_nonneg (R.semigroup_nonneg ht _ _), mul_comm B]
              exact mul_le_mul_of_nonneg_left (hv j) (R.semigroup_nonneg ht _ _)
            · simp
        _ = B * ∑ j ∈ Finset.Ico (M + 1) (K + 1),
              if hj : j < K + 1 then R.semigroup t (some ⟨n, by omega⟩) (some ⟨j, hj⟩) else 0 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B * (2 * C / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left htail_sum hB
    have hlim_diff : Tendsto (fun K => |xiASGCapExpect Ξ s hs0 hs_nn hs_sum K v n t -
        ∑ m ∈ Finset.range (M + 1),
          xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => if j = m then 1 else 0) n t * v m|) atTop
        (𝓝 |xiASGExpect Ξ s hs0 hs_nn hs_sum v n t -
          ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m|) :=
      ((tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum v hB hv n ht).sub
        (tendsto_finsetSum _ fun m _ => (tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum
          (fun j => if j = m then 1 else 0) zero_le_one
          (fun j => by split_ifs <;> norm_num) n ht).mul_const (v m))).abs
    have hpart1 : |xiASGExpect Ξ s hs0 hs_nn hs_sum v n t -
        ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m| ≤
        B * (2 * C / ((M : ℝ) + 1)) :=
      le_of_tendsto hlim_diff hK_trunc
    have hpart2 : |∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m -
        ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m| ≤
        B * (2 * C / ((M : ℝ) + 1)) := by
      rw [← hsummPv.sum_add_tsum_compl (s := Finset.range (M + 1)), add_sub_cancel_left]
      let Rc : Set ℕ := (↑(Finset.range (M + 1)) : Set ℕ)ᶜ
      have htsum_c : Summable (fun m : Rc =>
          xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val * v m.val) :=
        hsummPv.subtype Rc
      have htsum_Pc : Summable (fun m : Rc =>
          xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val) :=
        hsummP.subtype Rc
      have hPc_le : ∑' m : Rc,
          xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val ≤ 2 * C / ((M : ℝ) + 1) := by
        have hsp := hsummP.sum_add_tsum_compl (s := Finset.range (M + 1))
        linarith [htailP M hnM, hsumP_le]
      calc |∑' m : Rc,
            xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val * v m.val|
          = ‖∑' m : Rc,
              xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val * v m.val‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : Rc,
              ‖xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val * v m.val‖ :=
            norm_tsum_le_tsum_norm htsum_c.norm
        _ ≤ ∑' m : Rc,
              B * xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val := by
            refine Summable.tsum_le_tsum (fun m => ?_) htsum_c.norm (htsum_Pc.mul_left B)
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (xiASGTransition_nonneg Ξ s hs0 hs_nn hs_sum ht n m.val), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hv m.val)
              (xiASGTransition_nonneg Ξ s hs0 hs_nn hs_sum ht n m.val)
        _ = B * ∑' m : Rc,
              xiASGTransition Ξ s hs0 hs_nn hs_sum t n m.val := tsum_mul_left
        _ ≤ B * (2 * C / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hPc_le hB
    calc |xiASGExpect Ξ s hs0 hs_nn hs_sum v n t -
          ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m|
        = |(xiASGExpect Ξ s hs0 hs_nn hs_sum v n t -
            ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m) -
          (∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m -
            ∑ m ∈ Finset.range (M + 1), xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * v m)| := by
          ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ B * (2 * C / ((M : ℝ) + 1)) + B * (2 * C / ((M : ℝ) + 1)) := add_le_add hpart1 hpart2
      _ = 4 * B * C / ((M : ℝ) + 1) := by ring
  obtain ⟨M, hM⟩ := exists_nat_gt (max (n : ℝ) (4 * B * C / ε))
  have hnM : n ≤ M := by
    have : (n : ℝ) < M := (le_max_left _ _).trans_lt hM
    exact_mod_cast this.le
  have h1 := hdiff_M M hnM
  have h2 : 4 * B * C / ((M : ℝ) + 1) ≤ ε := by
    have hBC : 0 ≤ 4 * B * C := by dsimp only [C]; positivity
    have hgt : 4 * B * C / ε < (M : ℝ) + 1 := by
      have : 4 * B * C / ε < M := (le_max_right _ _).trans_lt hM
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < M + 1)]
    have hmul := (div_lt_iff₀ hε).mp hgt
    nlinarith
  exact h1.trans h2

/-- Non-explosivity of the Ξ-ASG dual. -/
theorem hasSum_xiASGTransition_one (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m => xiASGTransition Ξ s hs0 hs_nn hs_sum t n m) 1 := by
  have h1 := hasSum_xiASGTransition_mul Ξ s hs0 hs_nn hs_sum (fun _ => 1) zero_le_one
    (fun _ => by norm_num) n ht
  simp only [mul_one] at h1
  have hcap1 : Tendsto (fun K => xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun _ => 1) n t) atTop
      (𝓝 1) := by
    set C : ℝ := (n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t)
    have hlim : Tendsto (fun K : ℕ => 1 - C / ((K : ℝ) + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℕ => C / ((K : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1) |> fun h => by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop n] with K hK
      rw [xiASGCapExpect, dite_eq_left hK]
      simp only [mul_one]
      have hrow :=
        (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup_row_sum t (some ⟨n, by omega⟩)
      rw [Fintype.sum_option] at hrow
      have hov := xiASGCappedChain_overflow_le Ξ s hs0 hs_nn hs_sum K ⟨n, by omega⟩ ht
      linarith
    · filter_upwards [eventually_ge_atTop n] with K hK
      rw [xiASGCapExpect, dite_eq_left hK]
      simp only [mul_one]
      have hrow :=
        (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup_row_sum t (some ⟨n, by omega⟩)
      rw [Fintype.sum_option] at hrow
      have hnn :=
        (xiASGCappedChain Ξ s hs0 hs_nn hs_sum K).semigroup_nonneg ht (some ⟨n, by omega⟩) none
      linarith
  have heq : xiASGExpect Ξ s hs0 hs_nn hs_sum (fun _ => 1) n t = 1 :=
    tendsto_nhds_unique (tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum (fun _ => 1) zero_le_one
      (fun _ => by norm_num) n ht) hcap1
  rwa [heq] at h1

theorem xiASGMomentSystem_eq_tsum (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ n u, 0 ≤ u → |f n u| ≤ B)
    (hderiv : ∀ n u, 0 ≤ u →
      HasDerivWithinAt (f n)
        ((∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * f j u) +
          ∑' m : ℕ, (n : ℝ) * s m * (f (n + m) u - f n u)) (Ici u) u)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    f n t = ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * f m 0 := by
  have htend : Tendsto (fun K => xiASGCapExpect Ξ s hs0 hs_nn hs_sum K (fun j => f j 0) n t) atTop
      (𝓝 (f n t)) := by
    set C : ℝ := B * ((n : ℝ) * Real.exp ((∑' m : ℕ, (m : ℝ) * s m) * t))
    have h0 : Tendsto (fun K : ℕ => C / ((K : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1) |> fun h => by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [eventually_ge_atTop n] with K hK
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := xiASGMomentSystem_cap_approx Ξ s hs0 hs_nn hs_sum f hf hB hbound K
      (fun m _ u hu => hderiv m u hu) ⟨n, by omega⟩ ht
    have h2 := xiASGCappedChain_overflow_le Ξ s hs0 hs_nn hs_sum K ⟨n, by omega⟩ ht
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hB).trans_eq (by dsimp only [C]; ring))
  have hlim := tendsto_xiASGCapExpect Ξ s hs0 hs_nn hs_sum (fun j => f j 0) hB
    (fun m => hbound m 0 le_rfl) n ht
  rw [tendsto_nhds_unique htend hlim]
  exact (hasSum_xiASGTransition_mul Ξ s hs0 hs_nn hs_sum (fun j => f j 0) hB
    (fun m => hbound m 0 le_rfl) n ht).tsum_eq.symm

end DualChain

section MartingaleProblemAndUniqueness

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
structure IsSelectedXiFVMartingaleLaw (Ξ : Measure RankedMass) (s : ℕ → ℝ) (x : ℝ)
    (P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  mem : ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.val t ∈ Icc (0 : ℝ) 1
  start : ∀ᵐ p ∂P, p.val 0 = x
  martingale : ∀ (q : ℝ[X]) (s0 t0 : ℝ≥0), s0 ≤ t0 →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s0) → ∀ (h : (Fin k → ℝ) →ᵇ ℝ),
      ∫ p, (q.eval (clampUnit (p.val t0)) - q.eval (clampUnit (p.val s0)) -
        ∫ u in (s0 : ℝ)..(t0 : ℝ), selectedXiFVPolyGen Ξ s q (clampUnit (p.val u.toNNReal))) *
        h (fun j => p.val (r j)) ∂P = 0

/-- History-weighted polynomial moment on `HalfLineCadlag ℝ`. -/
noncomputable def cadlagHistMoment
    (P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)))
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ p, clampUnit (p.val u.toNNReal) ^ n * ∏ t ∈ S, clampUnit (p.val t) ^ e t ∂P

/-- Joint polynomial moment at finitely many times on `HalfLineCadlag ℝ`. -/
noncomputable def cadlagPathMoment
    (P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)))
    (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ) : ℝ :=
  ∫ p, ∏ t ∈ I, clampUnit (p.val t) ^ e t ∂P

private theorem abs_clampUnit_pow_le_one (y : ℝ) (n : ℕ) : |clampUnit y ^ n| ≤ 1 := by
  have hm := clampUnit_mem y
  rw [abs_of_nonneg (pow_nonneg hm.1 n)]
  exact pow_le_one₀ hm.1 hm.2

private theorem prod_nonneg_le_one {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih
      (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem abs_prod_clampUnit_le_one (S : Finset ℝ≥0) (p : HalfLineCadlag ℝ) (e : ℝ≥0 → ℕ) :
    |∏ t ∈ S, clampUnit (p.val t) ^ e t| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_nonneg_le_one S _ (fun _ _ => abs_nonneg _) (fun t _ => abs_clampUnit_pow_le_one _ _)

theorem abs_cadlagHistMoment_le_one
    (P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)))
    [IsProbabilityMeasure P] (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (n : ℕ) (u : ℝ) :
    |cadlagHistMoment P S e n u| ≤ 1 := by
  rw [cadlagHistMoment, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
    (f := fun p : HalfLineCadlag ℝ => clampUnit (p.val u.toNNReal) ^ n *
      ∏ t ∈ S, clampUnit (p.val t) ^ e t)
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_clampUnit_pow_le_one _ n) (abs_prod_clampUnit_le_one S p e)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  simpa only [probReal_univ, mul_one] using h

private theorem measurable_cadlag_eval_clamp (t : ℝ≥0) :
    Measurable (fun p : HalfLineCadlag ℝ => clampUnit (p.val t)) :=
  continuous_clampUnit.measurable.comp (measurable_eval_from_averagedHalfLineBorel t)

private theorem measurable_cadlag_joint_clamp :
    Measurable (fun z : HalfLineCadlag ℝ × ℝ => clampUnit (z.1.val z.2.toNNReal)) := by
  let approx : ℕ → HalfLineCadlag ℝ × ℝ → ℝ := fun k z =>
    let m : ℕ := ⌊max 0 z.2 * ((k : ℝ) + 1)⌋₊ + 1
    let q : ℝ≥0 := ⟨(m : ℝ) / ((k : ℝ) + 1), by positivity⟩
    clampUnit (z.1.val q)
  have hmeas_approx (k : ℕ) : Measurable (approx k) := by
    let idx : ℝ → ℕ := fun u => ⌊max 0 u * ((k : ℝ) + 1)⌋₊ + 1
    have hidx : Measurable idx :=
      (Nat.measurable_floor.comp ((continuous_const.max continuous_id).measurable.mul
        measurable_const)).add measurable_const
    refine measurable_of_tendsto_metrizable (f := fun N z => ∑ m ∈ Finset.range N,
        if idx z.2 = m then
          clampUnit (z.1.val ⟨(m : ℝ) / ((k : ℝ) + 1), by positivity⟩)
        else 0)
      (fun N => Finset.measurable_sum _ fun m _ => Measurable.ite
        (show MeasurableSet {z : HalfLineCadlag ℝ × ℝ | idx z.2 = m} from
          (hidx.comp measurable_snd) (measurableSet_singleton m))
        ((measurable_cadlag_eval_clamp _).comp measurable_fst) measurable_const) ?_
    refine tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (idx z.2)] with N hN
    rw [Finset.sum_eq_single (idx z.2) (fun m _ hm => by simp [Ne.symm hm])
      (fun hnot => absurd (Finset.mem_range.mpr hN) hnot)]
    simp [approx, idx]
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun z => ?_)
  let qSeq : ℕ → ℝ≥0 := fun k =>
    ⟨((⌊max 0 z.2 * ((k : ℝ) + 1)⌋₊ + 1 : ℕ) : ℝ) / ((k : ℝ) + 1), by positivity⟩
  have ht_pos (k : ℕ) : z.2.toNNReal < qSeq k := by
    change (z.2.toNNReal : ℝ) < ((⌊max 0 z.2 * ((k : ℝ) + 1)⌋₊ + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)
    have h1 : (z.2.toNNReal : ℝ) = max 0 z.2 := by
      rcases le_or_gt 0 z.2 with h | h
      · rw [Real.coe_toNNReal _ h, max_eq_right h]
      · rw [Real.toNNReal_of_nonpos h.le, NNReal.coe_zero, max_eq_left h.le]
    rw [h1, lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max 0 z.2 * ((k : ℝ) + 1))
  have ht_tend : Tendsto qSeq atTop (𝓝[>] z.2.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht_pos⟩
    refine NNReal.tendsto_coe.mp ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    change |((⌊max 0 z.2 * ((k : ℝ) + 1)⌋₊ + 1 : ℕ) : ℝ) / ((k : ℝ) + 1) - (z.2.toNNReal : ℝ)| ≤ _
    have h1 : (z.2.toNNReal : ℝ) = max 0 z.2 := by
      rcases le_or_gt 0 z.2 with h | h
      · rw [Real.coe_toNNReal _ h, max_eq_right h]
      · rw [Real.toNNReal_of_nonpos h.le, NNReal.coe_zero, max_eq_left h.le]
    have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgt := ht_pos k
    change (z.2.toNNReal : ℝ) < _ at hgt
    rw [abs_of_nonneg (sub_nonneg.mpr hgt.le), h1]
    have hfl : (⌊max 0 z.2 * ((k : ℝ) + 1)⌋₊ : ℝ) ≤ max 0 z.2 * ((k : ℝ) + 1) :=
      Nat.floor_le (by positivity)
    rw [sub_le_iff_le_add, div_le_iff₀ hpos_k]
    push_cast
    field_simp
    linarith
  exact continuous_clampUnit.continuousAt.tendsto.comp
    ((z.1.property.isRightContinuous z.2.toNNReal).tendsto.comp ht_tend)

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem cadlagHistMoment_integral_eq
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m)
    {x : ℝ} {P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    (hP : IsSelectedXiFVMartingaleLaw Ξ s x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {u0 : ℝ≥0} (hS : ∀ u ∈ S, u ≤ u0)
    (n : ℕ) {t : ℝ} (ht : (u0 : ℝ) ≤ t) :
    cadlagHistMoment P S e n t = cadlagHistMoment P S e n u0 +
      ∫ u in (u0 : ℝ)..t,
        ((∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * cadlagHistMoment P S e j u) +
          ∑' m : ℕ, (n : ℝ) * s m *
            (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)) := by
  have := hP.isProbabilityMeasure
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  have ht0 : 0 ≤ t := u0.2.trans ht
  set t' : ℝ≥0 := t.toNNReal with ht'
  have ht't : (t' : ℝ) = t := Real.coe_toNNReal _ ht0
  have hst' : u0 ≤ t' := by rw [← NNReal.coe_le_coe, ht't]; exact ht
  set k := S.card
  let r : Fin k → ℝ≥0 := fun j => (S.equivFin.symm j : ℝ≥0)
  have hr : ∀ j, r j ≤ u0 := fun j => hS _ (S.equivFin.symm j).2
  let hBCF : (Fin k → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun v => ∏ j : Fin k, clampUnit (v j) ^ e (r j),
        continuous_finsetProd _ fun j _ =>
          (continuous_clampUnit.comp (continuous_apply j)).pow _⟩
      2 (fun v₁ v₂ => by
        rw [Real.dist_eq]
        change |∏ j : Fin k, clampUnit (v₁ j) ^ e (r j) -
          ∏ j : Fin k, clampUnit (v₂ j) ^ e (r j)| ≤ 2
        have h1 : |∏ j : Fin k, clampUnit (v₁ j) ^ e (r j)| ≤ 1 := by
          rw [Finset.abs_prod]
          exact prod_nonneg_le_one Finset.univ _ (fun _ _ => abs_nonneg _)
            (fun j _ => abs_clampUnit_pow_le_one _ _)
        have h2 : |∏ j : Fin k, clampUnit (v₂ j) ^ e (r j)| ≤ 1 := by
          rw [Finset.abs_prod]
          exact prod_nonneg_le_one Finset.univ _ (fun _ _ => abs_nonneg _)
            (fun j _ => abs_clampUnit_pow_le_one _ _)
        have htri := abs_sub (∏ j : Fin k, clampUnit (v₁ j) ^ e (r j))
          (∏ j : Fin k, clampUnit (v₂ j) ^ e (r j))
        linarith)
  let H : HalfLineCadlag ℝ → ℝ := fun p => ∏ v ∈ S, clampUnit (p.val v) ^ e v
  have hH_eq (p : HalfLineCadlag ℝ) : hBCF (fun j => p.val (r j)) = H p := by
    simp only [hBCF, BoundedContinuousFunction.mkOfBound, BoundedContinuousFunction.coe_mk, H, r]
    rw [← Finset.prod_coe_sort S]
    exact Equiv.prod_comp S.equivFin.symm (fun i : S => clampUnit (p.val i) ^ e i)
  have hH_meas : Measurable H := Finset.measurable_prod _ fun v _ =>
    (measurable_cadlag_eval_clamp v).pow_const _
  have hH_bnd (p : HalfLineCadlag ℝ) : |H p| ≤ 1 := abs_prod_clampUnit_le_one S p e
  have hm := hP.martingale (X ^ n) u0 t' hst' k r hr hBCF
  simp_rw [hH_eq, selectedXiFVPolyGen_monomial, eval_pow, eval_X, ht't] at hm
  let g : ℝ → ℝ := fun y => selectedXiFVMonomialGen Ξ s n (clampUnit y)
  have hg_cont : Continuous g := continuous_selectedXiFVMonomialGen_clampUnit Ξ hs0 hs_nn hs_sum n
  let L : ℝ := ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ + 2 * (n : ℝ) * (∑' m, s m)
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      measureReal_nonneg) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (tsum_nonneg hs_nn))
  have hg_bnd (y : ℝ) : |g y| ≤ L :=
    abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum n (clampUnit_mem y)
  have hjoint_meas : Measurable (fun z : HalfLineCadlag ℝ × ℝ =>
      selectedXiFVMonomialGen Ξ s n (clampUnit (z.1.val z.2.toNNReal))) := by
    have hcomp : (fun z : HalfLineCadlag ℝ × ℝ =>
        selectedXiFVMonomialGen Ξ s n (clampUnit (z.1.val z.2.toNNReal))) =
        g ∘ (fun z : HalfLineCadlag ℝ × ℝ => clampUnit (z.1.val z.2.toNNReal)) := by
      funext z
      simp only [Function.comp_def, g, clampUnit_of_mem (clampUnit_mem _)]
    rw [hcomp]
    exact hg_cont.measurable.comp measurable_cadlag_joint_clamp
  have hint_pow (m : ℕ) (v : ℝ≥0) : Integrable (fun p : HalfLineCadlag ℝ =>
      clampUnit (p.val v) ^ m * H p) P := by
    refine Integrable.of_bound
      (((measurable_cadlag_eval_clamp v).pow_const m).mul hH_meas).aestronglyMeasurable
      1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_clampUnit_pow_le_one _ m) (hH_bnd p)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hint_prod : Integrable (fun z : HalfLineCadlag ℝ × ℝ =>
      selectedXiFVMonomialGen Ξ s n (clampUnit (z.1.val z.2.toNNReal)) * H z.1)
      (P.prod (volume.restrict (Ioc (u0 : ℝ) t))) := by
    refine Integrable.of_bound (hjoint_meas.mul (hH_meas.comp measurable_fst)).aestronglyMeasurable
      L (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hg_bnd _) (hH_bnd z.1) (abs_nonneg _) hL).trans_eq (mul_one L))
  have hint_drift : Integrable (fun p : HalfLineCadlag ℝ =>
      (∫ u in (u0 : ℝ)..t,
        selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal))) * H p) P := by
    have hrew : (fun p : HalfLineCadlag ℝ =>
        (∫ u in (u0 : ℝ)..t, selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal))) * H p) =
        fun p => ∫ u in Ioc (u0 : ℝ) t,
          selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal)) * H p := by
      funext p
      rw [intervalIntegral.integral_of_le ht, ← integral_mul_const]
    rw [hrew]
    exact hint_prod.integral_prod_left
  have hsplit_m : ∀ p : HalfLineCadlag ℝ,
      (clampUnit (p.val t') ^ n - clampUnit (p.val u0) ^ n -
        ∫ u in (u0 : ℝ)..t, selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal))) * H p =
      (clampUnit (p.val t') ^ n * H p - clampUnit (p.val u0) ^ n * H p) -
        (∫ u in (u0 : ℝ)..t,
          selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal))) * H p := by
    intro p; ring
  simp_rw [hsplit_m] at hm
  have hm_split : (∫ p, clampUnit (p.val t') ^ n * H p ∂P -
      ∫ p, clampUnit (p.val u0) ^ n * H p ∂P) -
      ∫ p, (∫ u in (u0 : ℝ)..t,
        selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal))) * H p ∂P = 0 := by
    have s1 := integral_sub ((hint_pow n t').sub (hint_pow n u0)) hint_drift
    simp only [Pi.sub_apply] at s1
    have s2 := integral_sub (hint_pow n t') (hint_pow n u0)
    linarith
  have hswap : ∫ p, (∫ u in (u0 : ℝ)..t,
      selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal))) * H p ∂P =
      ∫ u in (u0 : ℝ)..t,
        ((∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * cadlagHistMoment P S e j u) +
          ∑' m : ℕ, (n : ℝ) * s m *
            (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)) := by
    simp_rw [intervalIntegral.integral_of_le ht, ← integral_mul_const]
    rw [integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    let U : ℕ → HalfLineCadlag ℝ → ℝ := fun m p => clampUnit (p.val u.toNNReal) ^ m * H p
    have hU (m : ℕ) : Integrable (U m) P := hint_pow m u.toNNReal
    have hsum_int : Integrable (fun p => (∑ j ∈ Finset.range (n + 1),
        xiBlockRateNat Ξ n j * clampUnit (p.val u.toNNReal) ^ j) * H p) P := by
      have he : (fun p => (∑ j ∈ Finset.range (n + 1),
          xiBlockRateNat Ξ n j * clampUnit (p.val u.toNNReal) ^ j) * H p) =
          fun p => ∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * U j p := by
        funext p; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [U]; ring
      rw [he]
      exact integrable_finsetSum _ fun j _ => (hU j).const_mul _
    let V : ℕ → HalfLineCadlag ℝ → ℝ := fun m p => (n : ℝ) * s m * (U (n + m) p - U n p)
    have hV_meas (m : ℕ) : Measurable (V m) :=
      measurable_const.mul
        ((((measurable_cadlag_eval_clamp u.toNNReal).pow_const (n + m)).mul hH_meas).sub
          (((measurable_cadlag_eval_clamp u.toNNReal).pow_const n).mul hH_meas))
    have hV_pt (m : ℕ) (p : HalfLineCadlag ℝ) : |V m p| ≤ 2 * (n : ℝ) * s m := by
      dsimp only [V]
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (hs_nn m)]
      have h1 : |U (n + m) p| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_clampUnit_pow_le_one _ _) (hH_bnd p)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h2 : |U n p| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_clampUnit_pow_le_one _ _) (hH_bnd p)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h3 : |U (n + m) p - U n p| ≤ 2 := by
        have := abs_sub (U (n + m) p) (U n p); linarith
      have hns : 0 ≤ (n : ℝ) * s m := mul_nonneg (Nat.cast_nonneg n) (hs_nn m)
      nlinarith
    have htsum_bd (m : ℕ) : ∫⁻ p, ‖V m p‖ₑ ∂P ≤ ENNReal.ofReal (2 * (n : ℝ) * s m) := by
      have hpt : ∀ p, ‖V m p‖ₑ ≤ ENNReal.ofReal (2 * (n : ℝ) * s m) := fun p => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hV_pt m p)
      exact (lintegral_mono hpt).trans (by simp)
    have htsum_ne_top : ∑' m : ℕ, ∫⁻ p, ‖V m p‖ₑ ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htsum_bd)
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (hs_nn m))
        (hs.mul_left (2 * (n : ℝ)))]
      exact ENNReal.ofReal_ne_top
    have htsum_int : Integrable (fun p => (∑' m : ℕ, (n : ℝ) * s m *
        (clampUnit (p.val u.toNNReal) ^ (n + m) - clampUnit (p.val u.toNNReal) ^ n)) * H p) P := by
      have hrew : (fun p => (∑' m : ℕ, (n : ℝ) * s m *
          (clampUnit (p.val u.toNNReal) ^ (n + m) - clampUnit (p.val u.toNNReal) ^ n)) * H p) =
          fun p => ∑' m : ℕ, V m p := by
        funext p; rw [← tsum_mul_right]; exact tsum_congr fun m => by dsimp only [V, U]; ring
      rw [hrew]
      have hmeas_tsum : Measurable (fun p : HalfLineCadlag ℝ => ∑' m : ℕ, V m p) :=
        measurable_of_tendsto_metrizable
          (f := fun N p => ∑ m ∈ Finset.range N, V m p)
          (fun N => Finset.measurable_sum _ fun m _ => hV_meas m)
          (tendsto_pi_nhds.mpr fun p => (Summable.of_norm_bounded (hs.mul_left (2 * (n : ℝ)))
            (fun m => by rw [Real.norm_eq_abs]; exact hV_pt m p)).hasSum.tendsto_sum_nat)
      refine Integrable.of_bound hmeas_tsum.aestronglyMeasurable
        (2 * (n : ℝ) * ∑' m, s m) (Eventually.of_forall fun p => ?_)
      have hsm : Summable fun m => V m p :=
        Summable.of_norm_bounded (hs.mul_left (2 * (n : ℝ)))
          (fun m => by rw [Real.norm_eq_abs]; exact hV_pt m p)
      calc ‖∑' m, V m p‖ ≤ ∑' m, ‖V m p‖ := norm_tsum_le_tsum_norm hsm.norm
        _ ≤ ∑' m, 2 * (n : ℝ) * s m :=
            Summable.tsum_le_tsum (fun m => by rw [Real.norm_eq_abs]; exact hV_pt m p)
              hsm.norm (hs.mul_left (2 * (n : ℝ)))
        _ = 2 * (n : ℝ) * ∑' m, s m := tsum_mul_left
    have heq_p : (fun p => selectedXiFVMonomialGen Ξ s n (clampUnit (p.val u.toNNReal)) * H p) =
        fun p => (∑ j ∈ Finset.range (n + 1),
            xiBlockRateNat Ξ n j * clampUnit (p.val u.toNNReal) ^ j) * H p +
          (∑' m : ℕ, (n : ℝ) * s m *
            (clampUnit (p.val u.toNNReal) ^ (n + m) - clampUnit (p.val u.toNNReal) ^ n)) * H p := by
      funext p; unfold selectedXiFVMonomialGen; ring
    rw [heq_p, integral_add hsum_int htsum_int]
    congr 1
    · have hrew1 : (fun p => (∑ j ∈ Finset.range (n + 1),
          xiBlockRateNat Ξ n j * clampUnit (p.val u.toNNReal) ^ j) * H p) =
          fun p => ∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * U j p := by
        funext p; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [U]; ring
      rw [hrew1, integral_finsetSum _ fun j _ => (hU j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; rfl
    · have hrew2 : (fun p => (∑' m : ℕ, (n : ℝ) * s m *
          (clampUnit (p.val u.toNNReal) ^ (n + m) - clampUnit (p.val u.toNNReal) ^ n)) * H p) =
          fun p => ∑' m : ℕ, V m p := by
        funext p; rw [← tsum_mul_right]; exact tsum_congr fun m => by dsimp only [V, U]; ring
      rw [hrew2, integral_tsum (fun m => (hV_meas m).aestronglyMeasurable) htsum_ne_top]
      refine tsum_congr fun m => ?_
      dsimp only [V]
      rw [integral_const_mul, integral_sub (hU (n + m)) (hU n)]; rfl
  rw [hswap] at hm_split
  have e1 : cadlagHistMoment P S e n t = ∫ p, clampUnit (p.val t') ^ n * H p ∂P := rfl
  have e2 : cadlagHistMoment P S e n u0 = ∫ p, clampUnit (p.val u0) ^ n * H p ∂P := by
    simp only [cadlagHistMoment, Real.toNNReal_coe, H]
  rw [e1, e2]
  linarith

theorem continuous_cadlagHistMoment_shifted
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m)
    {x : ℝ} {P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    (hP : IsSelectedXiFVMartingaleLaw Ξ s x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {u0 : ℝ≥0} (hS : ∀ u ∈ S, u ≤ u0) (n : ℕ) :
    Continuous (fun u : ℝ => cadlagHistMoment P S e n ((u0 : ℝ) + max 0 u)) := by
  have := hP.isProbabilityMeasure
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  let L : ℝ := ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ + 2 * (n : ℝ) * (∑' m, s m)
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    measureReal_nonneg) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (tsum_nonneg hs_nn))
  have hlip : ∀ a b : ℝ, (u0 : ℝ) ≤ a → a ≤ b →
      |cadlagHistMoment P S e n b - cadlagHistMoment P S e n a| ≤ L * (b - a) := by
    intro a b ha hab
    let Φ : ℝ → ℝ := fun u =>
      (∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * cadlagHistMoment P S e j u) +
        ∑' m : ℕ, (n : ℝ) * s m *
          (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)
    have hΦ_bnd : ∀ u, |Φ u| ≤ L := fun u => by
      have h1 : |∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * cadlagHistMoment P S e j u| ≤
          ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ := by
        calc |∑ j ∈ Finset.range (n + 1), xiBlockRateNat Ξ n j * cadlagHistMoment P S e j u|
            ≤ ∑ j ∈ Finset.range (n + 1), |xiBlockRateNat Ξ n j * cadlagHistMoment P S e j u| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (n + 1), (n.choose 2 : ℝ) * Ξ.real Set.univ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact (mul_le_mul (xiBlockRateNat_abs_bound Ξ n j)
                (abs_cadlagHistMoment_le_one P S e j u) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)).trans_eq (mul_one _)
          _ = ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      have h2 : |∑' m : ℕ, (n : ℝ) * s m *
          (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)| ≤
          2 * (n : ℝ) * (∑' m, s m) := by
        have hdom : ∀ m : ℕ, ‖(n : ℝ) * s m *
            (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)‖ ≤
            2 * (n : ℝ) * s m := by
          intro m
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonneg (hs_nn m)]
          have hd : |cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u| ≤ 2 := by
            have := abs_sub (cadlagHistMoment P S e (n + m) u) (cadlagHistMoment P S e n u)
            linarith [abs_cadlagHistMoment_le_one P S e (n + m) u,
              abs_cadlagHistMoment_le_one P S e n u]
          have hns : 0 ≤ (n : ℝ) * s m := mul_nonneg (Nat.cast_nonneg n) (hs_nn m)
          nlinarith
        have hsm : Summable fun m : ℕ => (n : ℝ) * s m *
            (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u) :=
          Summable.of_norm_bounded (hs.mul_left (2 * (n : ℝ))) hdom
        calc _ = ‖∑' m : ℕ, (n : ℝ) * s m *
                (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∑' m : ℕ, ‖(n : ℝ) * s m *
                (cadlagHistMoment P S e (n + m) u - cadlagHistMoment P S e n u)‖ :=
              norm_tsum_le_tsum_norm hsm.norm
          _ ≤ ∑' m : ℕ, 2 * (n : ℝ) * s m :=
              Summable.tsum_le_tsum hdom hsm.norm (hs.mul_left (2 * (n : ℝ)))
          _ = 2 * (n : ℝ) * (∑' m, s m) := tsum_mul_left
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    let aNN : ℝ≥0 := ⟨a, u0.2.trans ha⟩
    have hSa : ∀ u ∈ S, u ≤ aNN := fun u hu => (hS u hu).trans (show u0 ≤ aNN from ha)
    have hEab := cadlagHistMoment_integral_eq hs0 hs_nn hs_sum hP S e hSa n
      (show (aNN : ℝ) ≤ b from hab)
    change cadlagHistMoment P S e n b = cadlagHistMoment P S e n a + ∫ u in a..b, Φ u at hEab
    rw [hEab, add_sub_cancel_left]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := L)
      (f := Φ) (fun u _ => by rw [Real.norm_eq_abs]; exact hΦ_bnd u)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hI
    exact hI
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (L + 1), by positivity, fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hmax_dist : |(max (0 : ℝ) v) - (max (0 : ℝ) u)| ≤ |v - u| := by
    rcases le_total 0 v with hv0 | hv0 <;> rcases le_total 0 u with hu0 | hu0
    · rw [max_eq_right hv0, max_eq_right hu0]
    · rw [max_eq_right hv0, max_eq_left hu0, sub_zero, abs_of_nonneg hv0,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hv0, max_eq_right hu0, zero_sub, abs_neg, abs_of_nonneg hu0,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hv0, max_eq_left hu0, sub_self, abs_zero]; exact abs_nonneg _
  have hstep : |cadlagHistMoment P S e n ((u0 : ℝ) + max 0 v) -
      cadlagHistMoment P S e n ((u0 : ℝ) + max 0 u)| ≤ L * |v - u| := by
    rcases le_total (max (0 : ℝ) u) (max (0 : ℝ) v) with hle | hle
    · have h1 := hlip ((u0 : ℝ) + max 0 u) ((u0 : ℝ) + max 0 v)
        (by linarith [le_max_left (0 : ℝ) u]) (by linarith)
      rw [show (u0 : ℝ) + max 0 v - ((u0 : ℝ) + max 0 u) = max 0 v - max 0 u by ring] at h1
      have habs : max (0 : ℝ) v - max 0 u = |max 0 v - max 0 u| :=
        (abs_of_nonneg (sub_nonneg.mpr hle)).symm
      rw [habs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hmax_dist hL)
    · rw [abs_sub_comm]
      have h1 := hlip ((u0 : ℝ) + max 0 v) ((u0 : ℝ) + max 0 u)
        (by linarith [le_max_left (0 : ℝ) v]) (by linarith)
      rw [show (u0 : ℝ) + max 0 u - ((u0 : ℝ) + max 0 v) = max 0 u - max 0 v by ring] at h1
      have habs : max (0 : ℝ) u - max 0 v = |max 0 v - max 0 u| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [habs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hmax_dist hL)
  have hLlt : L * (ε / (L + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  exact hstep.trans_lt ((mul_le_mul_of_nonneg_left hv.le hL).trans_lt hLlt)

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem selectedXiFV_histMoment_duality
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m)
    {x : ℝ} {P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    (hP : IsSelectedXiFVMartingaleLaw Ξ s x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (u0 : ℝ≥0) (hS : ∀ u ∈ S, u ≤ u0)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cadlagHistMoment P S e n ((u0 : ℝ) + t) =
      ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * cadlagHistMoment P S e m u0 := by
  have := hP.isProbabilityMeasure
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  let f : ℕ → ℝ → ℝ := fun m u => cadlagHistMoment P S e m ((u0 : ℝ) + max 0 u)
  have hf (m : ℕ) : Continuous (f m) :=
    continuous_cadlagHistMoment_shifted hs0 hs_nn hs_sum hP S e hS m
  have hbnd (m : ℕ) (u : ℝ) (_ : 0 ≤ u) : |f m u| ≤ 1 := abs_cadlagHistMoment_le_one P S e m _
  have hderiv (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (f m)
        ((∑ j ∈ Finset.range (m + 1), xiBlockRateNat Ξ m j * f j u) +
          ∑' k : ℕ, (m : ℝ) * s k * (f (m + k) u - f m u)) (Ici u) u := by
    let G : ℝ → ℝ := fun v =>
      (∑ j ∈ Finset.range (m + 1), xiBlockRateNat Ξ m j * f j v) +
        ∑' k : ℕ, (m : ℝ) * s k * (f (m + k) v - f m v)
    have hGc : Continuous G := by
      refine (continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)).add ?_
      refine continuous_tsum
        (fun k => continuous_const.mul ((hf (m + k)).sub (hf m)))
        (hs.mul_left (2 * (m : ℝ))) fun k v => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
        abs_of_nonneg (hs_nn k)]
      have hd : |f (m + k) v - f m v| ≤ 2 := by
        have := abs_sub (f (m + k) v) (f m v)
        linarith [abs_cadlagHistMoment_le_one P S e (m + k) ((u0 : ℝ) + max 0 v),
          abs_cadlagHistMoment_le_one P S e m ((u0 : ℝ) + max 0 v)]
      have hms : 0 ≤ (m : ℝ) * s k := mul_nonneg (Nat.cast_nonneg m) (hs_nn k)
      nlinarith
    have hG_deriv : HasDerivWithinAt (fun v => f m 0 + ∫ q in (0 : ℝ)..v, G q) (G u) (Ici u) u :=
      (((hGc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add (f m 0)).hasDerivWithinAt
    refine hG_deriv.congr_of_mem (fun v hv => ?_) self_mem_Ici
    have hv0 : 0 ≤ v := hu.trans hv
    have hEq := cadlagHistMoment_integral_eq hs0 hs_nn hs_sum hP S e hS m
      (show (u0 : ℝ) ≤ (u0 : ℝ) + v by linarith)
    let Φ : ℝ → ℝ := fun q =>
      (∑ j ∈ Finset.range (m + 1), xiBlockRateNat Ξ m j * cadlagHistMoment P S e j q) +
        ∑' k : ℕ, (m : ℝ) * s k *
          (cadlagHistMoment P S e (m + k) q - cadlagHistMoment P S e m q)
    have hcongr_int : ∫ q in (u0 : ℝ)..((u0 : ℝ) + v), Φ q = ∫ q in (0 : ℝ)..v, G q := by
      have hshift := (intervalIntegral.integral_comp_add_left Φ (a := (0 : ℝ)) (b := v) (u0 : ℝ))
      rw [add_zero] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [uIcc_of_le hv0] at hq
      simp only [Φ, G, f, max_eq_right hq.1]
    simp only [f, max_eq_right hv0, max_eq_left le_rfl, add_zero]
    rw [hEq, hcongr_int]
  have hmain := xiASGMomentSystem_eq_tsum Ξ s hs0 hs_nn hs_sum f hf zero_le_one hbnd hderiv n ht
  simpa only [f, max_eq_right ht, max_eq_left le_rfl, add_zero] using hmain

/-- Source: gonzalez_casanova_spano2018, Prop. 2.9, Eq. 17, p. 15 and Prop. 3.4, Eqs. 23–24. -/
theorem selectedXiFV_moment_duality
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {P : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    (hP : IsSelectedXiFVMartingaleLaw Ξ s x P) (n : ℕ) (t : ℝ≥0) :
    ∫ p, (p.val t) ^ n ∂P = ∑' m, xiASGTransition Ξ s hs0 hs_nn hs_sum t n m * x ^ m := by
  have := hP.isProbabilityMeasure
  have h := selectedXiFV_histMoment_duality hs0 hs_nn hs_sum hP ∅ (fun _ => 0) 0 (by simp) n t.2
  have hEnd : cadlagHistMoment P ∅ (fun _ => 0) n (((0 : ℝ≥0) : ℝ) + (t : ℝ)) =
      ∫ p, (p.val t) ^ n ∂P := by
    simp only [NNReal.coe_zero, zero_add, cadlagHistMoment, Real.toNNReal_coe,
      Finset.prod_empty, mul_one]
    refine integral_congr_ae (hP.mem.mono fun p hp => ?_)
    dsimp only
    rw [clampUnit_of_mem (hp t)]
  have hStart (m : ℕ) : cadlagHistMoment P ∅ (fun _ => 0) m 0 = x ^ m := by
    simp only [cadlagHistMoment, Real.toNNReal_zero, Finset.prod_empty, mul_one]
    have hae : (fun p : HalfLineCadlag ℝ => clampUnit (p.val 0) ^ m) =ᵐ[P] fun _ => x ^ m :=
      hP.start.mono fun p hp => by dsimp only; rw [hp, clampUnit_of_mem hx]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact hEnd.symm.trans (h.trans (tsum_congr fun m => by rw [NNReal.coe_zero, hStart m]; rfl))

/-- Source: hausdorff1921, Thm III, pp. 98–102. -/
theorem halfLineCadlag_eq_of_pathMoment_eq
    {P Q : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.val t ∈ Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ p ∂Q, ∀ t : ℝ≥0, p.val t ∈ Icc (0 : ℝ) 1)
    (h : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ), cadlagPathMoment P I e = cadlagPathMoment Q I e) :
    P = Q := by
  let pProb : ProbabilityMeasure (HalfLineCadlag ℝ) := ⟨P, inferInstance⟩
  let qProb : ProbabilityMeasure (HalfLineCadlag ℝ) := ⟨Q, inferInstance⟩
  suffices hpq : pProb = qProb from Subtype.ext_iff.mp hpq
  refine halfLineJ1_probabilityMeasure_ext_of_rational_fdd fun A => ?_
  let I : Finset ℝ≥0 := A.image HalfLineCadlag.rationalTime
  let toCube : HalfLineCadlag ℝ → (I → Icc (0 : ℝ) 1) :=
    fun p i => Set.projIcc (0 : ℝ) 1 zero_le_one (p.val i.val)
  have htoCube : Measurable toCube :=
    Measurable.of_eval fun i => continuous_projIcc.measurable.comp
      (measurable_eval_from_averagedHalfLineBorel i.val)
  have hcube_eq : P.map toCube = Q.map toCube := by
    refine cube_ext_of_monomial I fun eI => ?_
    let e : ℝ≥0 → ℕ := fun t => if ht : t ∈ I then eI ⟨t, ht⟩ else 0
    have hEval (M : Measure (HalfLineCadlag ℝ)) [IsProbabilityMeasure M] :
        ∫ z, ∏ i : I, (z i : ℝ) ^ eI i ∂(M.map toCube) = cadlagPathMoment M I e := by
      have hcont : Continuous (fun z : I → Icc (0 : ℝ) 1 => ∏ i : I, (z i : ℝ) ^ eI i) :=
        continuous_finsetProd _ fun i _ =>
          (continuous_subtype_val.comp (continuous_apply i)).pow _
      rw [integral_map htoCube.aemeasurable hcont.aestronglyMeasurable]
      unfold cadlagPathMoment
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [toCube, e, i.2, ↓reduceDIte, clampUnit]
    rw [hEval P, hEval Q, h I e]
  let fromCube : (I → Icc (0 : ℝ) 1) → (A → ℝ) :=
    fun z a => (z ⟨HalfLineCadlag.rationalTime a.val, Finset.mem_image_of_mem _ a.2⟩ : ℝ)
  have hfromCube : Measurable fromCube :=
    Measurable.of_eval fun a => measurable_subtype_coe.comp (measurable_pi_apply _)
  have hmap_eq (M : Measure (HalfLineCadlag ℝ)) [IsProbabilityMeasure M]
      (hM : ∀ᵐ p ∂M, ∀ t : ℝ≥0, p.val t ∈ Icc (0 : ℝ) 1) :
      (M.map toCube).map fromCube = M.map (fun p (a : A) => p.rationalCoordinates a.val) := by
    rw [Measure.map_map hfromCube htoCube]
    refine Measure.map_congr ?_
    filter_upwards [hM] with p hp
    funext a
    simp only [Function.comp_def, fromCube, toCube, HalfLineCadlag.rationalCoordinates,
      HalfLineCadlag.eval]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hp _))
  apply ProbabilityMeasure.toMeasure_injective
  change (pProb.map (fun p (a : A) => p.rationalCoordinates a.val) : Measure (A → ℝ)) =
    (qProb.map (fun p (a : A) => p.rationalCoordinates a.val) : Measure (A → ℝ))
  rw [ProbabilityMeasure.toMeasure_map pProb, ProbabilityMeasure.toMeasure_map qProb]
  change P.map (fun p (a : A) => p.rationalCoordinates a.val) =
    Q.map (fun p (a : A) => p.rationalCoordinates a.val)
  rw [← hmap_eq P hP, ← hmap_eq Q hQ, hcube_eq]

/-- Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem IsSelectedXiFVMartingaleLaw.unique
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ m, 0 ≤ s m)
    (hs_sum : Summable fun m : ℕ => (m : ℝ) * s m)
    {x : ℝ}
    {P Q : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    (hP : IsSelectedXiFVMartingaleLaw Ξ s x P)
    (hQ : IsSelectedXiFVMartingaleLaw Ξ s x Q) : P = Q := by
  have := hP.isProbabilityMeasure
  have := hQ.isProbabilityMeasure
  have hpath : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ℕ),
      cadlagPathMoment P I e = cadlagPathMoment Q I e := by
    intro I e
    classical
    induction I using Finset.induction_on_max generalizing e with
    | empty => simp [cadlagPathMoment]
    | insert a S hlt ih =>
      have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
      let s0 : ℝ≥0 := if hS : S.Nonempty then S.max' hS else 0
      have hS0 : ∀ t ∈ S, t ≤ s0 := by
        intro t ht
        have hne : S.Nonempty := ⟨t, ht⟩
        simp only [s0, hne, ↓reduceDIte]
        exact S.le_max' t ht
      have hs0a : s0 ≤ a := by
        by_cases hne : S.Nonempty
        · simp only [s0, hne, ↓reduceDIte]; exact (hlt _ (S.max'_mem hne)).le
        · simp only [s0, hne, ↓reduceDIte]; exact zero_le
      have hbase : ∀ m : ℕ, cadlagHistMoment P S e m s0 = cadlagHistMoment Q S e m s0 := by
        intro m
        by_cases hne : S.Nonempty
        · have hs0S : s0 ∈ S := by simp only [s0, hne, ↓reduceDIte]; exact S.max'_mem hne
          have hrw : ∀ (M : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))),
              cadlagHistMoment M S e m s0 = cadlagPathMoment M S (e + Pi.single s0 m) := by
            intro M
            simp only [cadlagHistMoment, cadlagPathMoment, Real.toNNReal_coe]
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            have hsingle : ∏ t ∈ S, clampUnit (p.val t) ^ (Pi.single s0 m : ℝ≥0 → ℕ) t =
                clampUnit (p.val s0) ^ m := by
              rw [Finset.prod_eq_single_of_mem s0 hs0S]
              · simp
              · intro b _ hb; simp [hb]
            simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hsingle]
            ring
          rw [hrw P, hrw Q, ih]
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hs00 : s0 = 0 := by simp only [s0, hne, ↓reduceDIte]
          have hrw : ∀ (M : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))),
              IsSelectedXiFVMartingaleLaw Ξ s x M →
              cadlagHistMoment M S e m s0 = clampUnit x ^ m := by
            intro M hM
            have := hM.isProbabilityMeasure
            simp only [cadlagHistMoment, hSe, Finset.prod_empty, mul_one, hs00, NNReal.coe_zero,
              Real.toNNReal_zero]
            rw [integral_congr_ae (g := fun _ => clampUnit x ^ m)
              (hM.start.mono fun p hp => by rw [hp])]
            simp
          rw [hrw P hP, hrw Q hQ]
      have hd_eq : cadlagHistMoment P S e (e a) a = cadlagHistMoment Q S e (e a) a := by
        have ht : 0 ≤ (a : ℝ) - (s0 : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs0a)
        have hP_d := selectedXiFV_histMoment_duality hs0 hs_nn hs_sum hP S e s0 hS0 (e a) ht
        have hQ_d := selectedXiFV_histMoment_duality hs0 hs_nn hs_sum hQ S e s0 hS0 (e a) ht
        have hadd : (s0 : ℝ) + ((a : ℝ) - (s0 : ℝ)) = (a : ℝ) := by ring
        rw [hadd] at hP_d hQ_d
        rw [hP_d, hQ_d]
        exact tsum_congr fun m => by rw [hbase m]
      have hrw (M : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))) :
          cadlagPathMoment M (insert a S) e = cadlagHistMoment M S e (e a) a := by
        simp only [cadlagPathMoment, cadlagHistMoment, Finset.prod_insert haS, Real.toNNReal_coe]
      rw [hrw P, hrw Q, hd_eq]
  exact halfLineCadlag_eq_of_pathMoment_eq hP.mem hQ.mem hpath

end MartingaleProblemAndUniqueness

end Rhone.Coalescent
