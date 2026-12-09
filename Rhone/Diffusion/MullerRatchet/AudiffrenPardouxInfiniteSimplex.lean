/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Sequences
public import Rhone.Diffusion.TwoLocusMoran
public import Rhone.Diffusion.VectorChainLimit
public import Rhone.MarkovChain.PathProduct

/-!
# Infinite-simplex Audiffren-Pardoux diffusion and Theorem 2 clicking bounds

Source: audiffren_pardoux2013, eq. (1.1), Theorems 1 and 2, arXiv:1303.2037v1. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Finset Filter Topology Set MarkovChain Probability Analysis
open scoped NNReal ENNReal BoundedContinuousFunction Polynomial

section InfiniteSimplexAndMoments

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
def infiniteSimplex : Set (ℕ → ℝ) :=
  {x | (∀ k : ℕ, 0 ≤ x k) ∧ HasSum x 1}

theorem infiniteSimplex_nonneg {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (k : ℕ) : 0 ≤ x k :=
  hx.1 k

theorem infiniteSimplex_hasSum {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) : HasSum x 1 :=
  hx.2

theorem infiniteSimplex_summable {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) : Summable x :=
  hx.2.summable

theorem infiniteSimplex_tsum {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) : ∑' k : ℕ, x k = 1 :=
  hx.2.tsum_eq

theorem infiniteSimplex_sum_range_le_one {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (L : ℕ) :
    ∑ k ∈ range L, x k ≤ 1 := by
  rw [← infiniteSimplex_tsum hx]
  exact hx.2.summable.sum_le_tsum (range L) fun k _ => hx.1 k

theorem infiniteSimplex_le_one {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (k : ℕ) : x k ≤ 1 := by
  rw [← infiniteSimplex_tsum hx]
  exact hx.2.summable.le_tsum k fun j _ => hx.1 j

theorem infiniteSimplex_subset_cube : infiniteSimplex ⊆ cube ℕ := by
  intro x hx k _
  exact ⟨hx.1 k, infiniteSimplex_le_one hx k⟩

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def meanLoad (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * x k

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def secondLoad (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ 2 * x k

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def loadVariance (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) - meanLoad x) ^ 2 * x k

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
def FiniteFirstLoad (x : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ => (k : ℝ) * x k

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
def FiniteSecondLoad (x : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ => (k : ℝ) ^ 2 * x k

theorem FiniteSecondLoad.finiteFirstLoad {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) : FiniteFirstLoad x := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg k) (hx.1 k)) (fun k => ?_) h2
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  exact mul_le_mul_of_nonneg_right hk (hx.1 k)

theorem meanLoad_nonneg {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) : 0 ≤ meanLoad x :=
  tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) (hx k)

theorem secondLoad_nonneg {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) : 0 ≤ secondLoad x :=
  tsum_nonneg fun k => mul_nonneg (sq_nonneg (k : ℝ)) (hx k)

theorem loadVariance_nonneg {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) : 0 ≤ loadVariance x :=
  tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (hx k)

theorem loadVariance_hasSum {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    HasSum (fun k : ℕ => ((k : ℝ) - meanLoad x) ^ 2 * x k) (secondLoad x - (meanLoad x) ^ 2) := by
  have h1 : FiniteFirstLoad x := h2.finiteFirstLoad hx
  have hterm : (fun k : ℕ => ((k : ℝ) - meanLoad x) ^ 2 * x k) =
      fun (k : ℕ) => (k : ℝ) ^ 2 * x k + (-(2 * meanLoad x) * ((k : ℝ) * x k) +
        (meanLoad x) ^ 2 * x k) := by
    ext k; ring
  rw [hterm]
  have ha : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * x k) (secondLoad x) := h2.hasSum
  have hb : HasSum (fun k : ℕ => -(2 * meanLoad x) * ((k : ℝ) * x k))
      (-(2 * meanLoad x) * meanLoad x) := h1.hasSum.mul_left _
  have hc := hx.2.mul_left ((meanLoad x) ^ 2)
  have hsum := ha.add (hb.add hc)
  have heq : secondLoad x + (-(2 * meanLoad x) * meanLoad x + (meanLoad x) ^ 2 * 1) =
      secondLoad x - (meanLoad x) ^ 2 := by ring
  simpa only [heq] using hsum

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem loadVariance_eq_secondLoad_sub_sq {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) :
    loadVariance x = secondLoad x - (meanLoad x) ^ 2 :=
  (loadVariance_hasSum hx h2).tsum_eq

theorem meanLoad_sq_le_secondLoad {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) :
    (meanLoad x) ^ 2 ≤ secondLoad x := by
  have hv := loadVariance_nonneg hx.1
  rw [loadVariance_eq_secondLoad_sub_sq hx h2] at hv
  linarith

theorem meanLoad_sq_le_one_sub_zero_mul_secondLoad {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) :
    (meanLoad x) ^ 2 ≤ (1 - x 0) * secondLoad x := by
  have h1 : FiniteFirstLoad x := h2.finiteFirstLoad hx
  have htail0 : HasSum (fun k : ℕ => x (k + 1)) (1 - x 0) := by
    have h := (hasSum_nat_add_iff' (f := x) 1).mpr hx.2
    simpa only [Finset.sum_range_one] using h
  have htail1 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * x (k + 1)) (meanLoad x) := by
    have h := (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) * x k) 1).mpr h1.hasSum
    simpa only [meanLoad, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using h
  have htail2 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * x (k + 1)) (secondLoad x) := by
    have h := (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) ^ 2 * x k) 1).mpr h2.hasSum
    simpa only [secondLoad, Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] using h
  by_cases h1x0 : 1 - x 0 = 0
  · have hzero : ∀ k : ℕ, x (k + 1) = 0 := by
      intro k
      have hle : x (k + 1) ≤ 1 - x 0 := by
        rw [← htail0.tsum_eq]
        exact htail0.summable.le_tsum k fun j _ => hx.1 (j + 1)
      linarith [hx.1 (k + 1)]
    have hm0 : meanLoad x = 0 := by
      have : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * x (k + 1)) 0 := by
        simpa only [hzero, mul_zero] using hasSum_zero
      exact htail1.unique this
    rw [hm0, h1x0]
    norm_num
  · have hpos : 0 < 1 - x 0 := lt_of_le_of_ne (sub_nonneg.mpr (infiniteSimplex_le_one hx 0))
      (Ne.symm h1x0)
    have hquad : HasSum
        (fun k : ℕ => ((1 - x 0) * ((k + 1 : ℕ) : ℝ) - meanLoad x) ^ 2 * x (k + 1))
        ((1 - x 0) * ((1 - x 0) * secondLoad x - (meanLoad x) ^ 2)) := by
      have hterm : (fun k : ℕ => ((1 - x 0) * ((k + 1 : ℕ) : ℝ) - meanLoad x) ^ 2 * x (k + 1)) =
          fun k => (1 - x 0) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * x (k + 1)) +
            (-(2 * (1 - x 0) * meanLoad x) * (((k + 1 : ℕ) : ℝ) * x (k + 1)) +
              (meanLoad x) ^ 2 * x (k + 1)) := by
        ext k; ring
      rw [hterm]
      have hsum := (htail2.mul_left ((1 - x 0) ^ 2)).add
        ((htail1.mul_left (-(2 * (1 - x 0) * meanLoad x))).add
          (htail0.mul_left ((meanLoad x) ^ 2)))
      have heq : (1 - x 0) ^ 2 * secondLoad x +
          (-(2 * (1 - x 0) * meanLoad x) * meanLoad x + (meanLoad x) ^ 2 * (1 - x 0)) =
          (1 - x 0) * ((1 - x 0) * secondLoad x - (meanLoad x) ^ 2) := by ring
      simpa only [heq] using hsum
    have hnn : 0 ≤ (1 - x 0) * ((1 - x 0) * secondLoad x - (meanLoad x) ^ 2) := by
      rw [← hquad.tsum_eq]
      exact tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (hx.1 (k + 1))
    nlinarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem variance_dissipation_mul {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) :
    x 0 * (meanLoad x) ^ 2 ≤ (1 - x 0) * loadVariance x := by
  rw [loadVariance_eq_secondLoad_sub_sq hx h2]
  have hcs := meanLoad_sq_le_one_sub_zero_mul_secondLoad hx h2
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem variance_dissipation_ge {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) (hx0 : x 0 < 1) :
    (x 0 / (1 - x 0)) * (meanLoad x) ^ 2 ≤ loadVariance x := by
  have hpos : 0 < 1 - x 0 := sub_pos.mpr hx0
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h := variance_dissipation_mul hx h2
  linarith

theorem meanLoad_le_sqrt_one_sub_mul_sqrt_secondLoad {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) :
    meanLoad x ≤ Real.sqrt (1 - x 0) * Real.sqrt (secondLoad x) := by
  have hm0 : 0 ≤ meanLoad x := meanLoad_nonneg hx.1
  have h10 : 0 ≤ 1 - x 0 := sub_nonneg.mpr (infiniteSimplex_le_one hx 0)
  have hs0 : 0 ≤ secondLoad x := secondLoad_nonneg hx.1
  rw [← Real.sqrt_mul h10]
  exact Real.le_sqrt_of_sq_le (meanLoad_sq_le_one_sub_zero_mul_secondLoad hx h2)

theorem meanLoad_tail_le_div {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x)
    {L : ℕ} (hL : 1 ≤ L) :
    0 ≤ meanLoad x - ∑ k ∈ range L, (k : ℝ) * x k ∧
      meanLoad x - ∑ k ∈ range L, (k : ℝ) * x k ≤ secondLoad x / (L : ℝ) := by
  have h1 := h2.finiteFirstLoad hx
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsub1 : HasSum (fun k : ℕ => ((k + L : ℕ) : ℝ) * x (k + L))
      (meanLoad x - ∑ k ∈ range L, (k : ℝ) * x k) :=
    (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) * x k) L).mpr h1.hasSum
  have hsub2 : HasSum (fun k : ℕ => ((k + L : ℕ) : ℝ) ^ 2 * x (k + L))
      (secondLoad x - ∑ k ∈ range L, (k : ℝ) ^ 2 * x k) :=
    (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) ^ 2 * x k) L).mpr h2.hasSum
  constructor
  · rw [← hsub1.tsum_eq]
    exact tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (hx.1 _)
  · rw [le_div_iff₀ hLpos]
    have hmul : HasSum (fun k : ℕ => (L : ℝ) * (((k + L : ℕ) : ℝ) * x (k + L)))
        ((meanLoad x - ∑ k ∈ range L, (k : ℝ) * x k) * (L : ℝ)) := by
      simpa only [mul_comm (L : ℝ)] using hsub1.mul_left (L : ℝ)
    rw [← hmul.tsum_eq]
    have hle : (∑' k : ℕ, (L : ℝ) * (((k + L : ℕ) : ℝ) * x (k + L))) ≤
        ∑' k : ℕ, ((k + L : ℕ) : ℝ) ^ 2 * x (k + L) := by
      refine hmul.summable.tsum_le_tsum (fun k => ?_) hsub2.summable
      have hLk : (L : ℝ) ≤ ((k + L : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left L k
      have hterm : (L : ℝ) * (((k + L : ℕ) : ℝ) * x (k + L)) =
          (L : ℝ) * ((k + L : ℕ) : ℝ) * x (k + L) := by ring
      rw [hterm, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLk (Nat.cast_nonneg _)) (hx.1 _)
    have hhead : 0 ≤ ∑ k ∈ range L, (k : ℝ) ^ 2 * x k :=
      sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hx.1 k)
    linarith [hsub2.tsum_eq]

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def meanLoadTrunc (R : ℝ) (L : ℕ) (x : ℕ → ℝ) : ℝ :=
  min R (∑ k ∈ range L, (k : ℝ) * clampUnit (x k))

theorem continuous_meanLoadTrunc (R : ℝ) (L : ℕ) : Continuous (meanLoadTrunc R L) :=
  continuous_const.min (continuous_finsetSum (range L) fun k _ =>
    continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))

theorem abs_meanLoad_sub_trunc_le {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) {R : ℝ} (hR : 0 < R) {L : ℕ} (hL : 1 ≤ L) :
    |meanLoad x - meanLoadTrunc R L x| ≤ secondLoad x * (1 / (L : ℝ) + 1 / R) := by
  have hclamp : ∀ k : ℕ, clampUnit (x k) = x k :=
    fun k => clampUnit_of_mem ⟨hx.1 k, infiniteSimplex_le_one hx k⟩
  let S : ℝ := ∑ k ∈ range L, (k : ℝ) * x k
  have htrunc : meanLoadTrunc R L x = min R S := by
    simp only [meanLoadTrunc, S, hclamp]
  have htail := meanLoad_tail_le_div hx h2 hL
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (hx.1 k)
  have hSleM : S ≤ meanLoad x := by linarith [htail.1]
  have hM2 : (meanLoad x) ^ 2 ≤ secondLoad x := meanLoad_sq_le_secondLoad hx h2
  have hminle : min R S ≤ meanLoad x := (min_le_right R S).trans hSleM
  rw [htrunc, abs_of_nonneg (sub_nonneg.mpr hminle)]
  have hcut : S - min R S ≤ secondLoad x / R := by
    rcases le_total R S with hRS | hSR
    · rw [min_eq_left hRS]
      have hRM : R ≤ meanLoad x := hRS.trans hSleM
      have h1 : S - R ≤ meanLoad x := by linarith
      have h2' : R * (S - R) ≤ (meanLoad x) ^ 2 := by nlinarith
      rw [le_div_iff₀ hR]
      linarith
    · rw [min_eq_right hSR, sub_self]
      exact div_nonneg (secondLoad_nonneg hx.1) hR.le
  have hsum : meanLoad x - min R S = (meanLoad x - S) + (S - min R S) := by ring
  rw [hsum]
  have hrhs : secondLoad x * (1 / (L : ℝ) + 1 / R) =
      secondLoad x / (L : ℝ) + secondLoad x / R := by ring
  linarith [htail.2, hcut]

theorem fin_mean_mul_second_le_third {K : ℕ} {x : Fin (K + 1) → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) :
    (∑ k : Fin (K + 1), (k.val : ℝ) * x k) * (∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * x k) ≤
      ∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k := by
  have hnn : 0 ≤ ∑ j : Fin (K + 1), ∑ k : Fin (K + 1),
      x j * x k * ((j.val : ℝ) - (k.val : ℝ)) * ((j.val : ℝ) ^ 2 - (k.val : ℝ) ^ 2) := by
    refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
    have hfac : ((j.val : ℝ) - (k.val : ℝ)) * ((j.val : ℝ) ^ 2 - (k.val : ℝ) ^ 2) =
        ((j.val : ℝ) - (k.val : ℝ)) ^ 2 * ((j.val : ℝ) + (k.val : ℝ)) := by ring
    rw [mul_assoc, hfac]
    exact mul_nonneg (mul_nonneg (hx0 j) (hx0 k))
      (mul_nonneg (sq_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hexp : (∑ j : Fin (K + 1), ∑ k : Fin (K + 1),
      x j * x k * ((j.val : ℝ) - (k.val : ℝ)) * ((j.val : ℝ) ^ 2 - (k.val : ℝ) ^ 2)) =
      2 * (∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k) -
        2 * ((∑ k : Fin (K + 1), (k.val : ℝ) * x k) *
          (∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * x k)) := by
    have hterm : ∀ j k : Fin (K + 1),
        x j * x k * ((j.val : ℝ) - (k.val : ℝ)) * ((j.val : ℝ) ^ 2 - (k.val : ℝ) ^ 2) =
          ((j.val : ℝ) ^ 3 * x j) * x k + x j * ((k.val : ℝ) ^ 3 * x k) -
            ((j.val : ℝ) * x j) * ((k.val : ℝ) ^ 2 * x k) -
            ((j.val : ℝ) ^ 2 * x j) * ((k.val : ℝ) * x k) := fun j k => by ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hx1, mul_one, one_mul]
    ring
  linarith

end InfiniteSimplexAndMoments

section CylinderGeneratorAndIdentities

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def apInfDrift (α lam : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  α * (meanLoad x - (k : ℝ)) * x k + lam * ((if k = 0 then 0 else x (k - 1)) - x k)

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
def projFin (K : ℕ) (x : ℕ → ℝ) : Fin (K + 1) → ℝ :=
  fun k => x k.val

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def apInfGenerator (α lam : ℝ) {K : ℕ} (f : MvPolynomial (Fin (K + 1)) ℝ)
    (x : ℕ → ℝ) : ℝ :=
  (∑ g : Fin (K + 1), ∑ h : Fin (K + 1),
      x g.val * ((if g = h then (1 : ℝ) else 0) - x h.val) *
        MvPolynomial.eval (projFin K x) (pderiv g (pderiv h f))) +
    ∑ g : Fin (K + 1),
      apInfDrift α lam x g.val * MvPolynomial.eval (projFin K x) (pderiv g f)

theorem apInfDrift_hasSum_zero (α lam : ℝ) {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h1 : FiniteFirstLoad x) :
    HasSum (apInfDrift α lam x) 0 := by
  have hsel : HasSum (fun k : ℕ => α * (meanLoad x - (k : ℝ)) * x k) 0 := by
    have ht : (fun k : ℕ => α * (meanLoad x - (k : ℝ)) * x k) =
        fun k => (α * meanLoad x) * x k - α * ((k : ℝ) * x k) := by
      ext k; ring
    rw [ht]
    simpa only [meanLoad, mul_one, sub_self] using
      (hx.2.mul_left (α * meanLoad x)).sub (h1.hasSum.mul_left α)
  have hshift : HasSum (fun k : ℕ => if k = 0 then (0 : ℝ) else x (k - 1)) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.add_one_sub_one]
    exact hx.2
  have hmut : HasSum (fun k : ℕ => lam * ((if k = 0 then 0 else x (k - 1)) - x k)) 0 := by
    simpa only [sub_self, mul_zero] using (hshift.sub hx.2).mul_left lam
  have hsum := hsel.add hmut
  rw [add_zero] at hsum
  exact hsum

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem apInfMeanDrift_hasSum (α lam : ℝ) {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) :
    HasSum (fun k : ℕ => (k : ℝ) * apInfDrift α lam x k) (lam - α * loadVariance x) := by
  have h1 := h2.finiteFirstLoad hx
  have hsel : HasSum (fun k : ℕ => (k : ℝ) * (α * (meanLoad x - (k : ℝ)) * x k))
      (-α * loadVariance x) := by
    have ht : (fun k : ℕ => (k : ℝ) * (α * (meanLoad x - (k : ℝ)) * x k)) =
        fun (k : ℕ) => (α * meanLoad x) * ((k : ℝ) * x k) - α * ((k : ℝ) ^ 2 * x k) := by
      ext k; ring
    rw [ht, loadVariance_eq_secondLoad_sub_sq hx h2]
    have h1s : HasSum (fun k : ℕ => (k : ℝ) * x k) (meanLoad x) := h1.hasSum
    have h2s : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * x k) (secondLoad x) := h2.hasSum
    have h := (h1s.mul_left (α * meanLoad x)).sub (h2s.mul_left α)
    have heq : α * meanLoad x * meanLoad x - α * secondLoad x =
        -α * (secondLoad x - (meanLoad x) ^ 2) := by ring
    simpa only [heq] using h
  have hmut : HasSum (fun k : ℕ => (k : ℝ) * (lam * ((if k = 0 then 0 else x (k - 1)) - x k)))
      lam := by
    have hshift : HasSum (fun k : ℕ => (k : ℝ) * (if k = 0 then (0 : ℝ) else x (k - 1)))
        (meanLoad x + 1) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
      have ht : (fun n : ℕ => ((n : ℝ) + 1) * x n) = fun (n : ℕ) => (n : ℝ) * x n + x n := by
        ext n; ring
      rw [ht]
      exact h1.hasSum.add hx.2
    have ht : (fun k : ℕ => (k : ℝ) * (lam * ((if k = 0 then 0 else x (k - 1)) - x k))) =
        fun (k : ℕ) => lam * ((k : ℝ) * (if k = 0 then 0 else x (k - 1)) - (k : ℝ) * x k) := by
      ext k; ring
    rw [ht]
    have h1s : HasSum (fun k : ℕ => (k : ℝ) * x k) (meanLoad x) := h1.hasSum
    simpa only [add_sub_cancel_left, mul_one] using (hshift.sub h1s).mul_left lam
  have ht : (fun k : ℕ => (k : ℝ) * apInfDrift α lam x k) =
      fun (k : ℕ) => (k : ℝ) * (α * (meanLoad x - (k : ℝ)) * x k) +
        (k : ℝ) * (lam * ((if k = 0 then 0 else x (k - 1)) - x k)) := by
    ext k; simp only [apInfDrift]; ring
  rw [ht]
  have hsum := hsel.add hmut
  have heq : -α * loadVariance x + lam = lam - α * loadVariance x := by ring
  rwa [heq] at hsum

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem apInfMeanDrift_le_lyapunov {α : ℝ} (hα : 0 ≤ α) (lam : ℝ)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (hx0 : x 0 < 1) :
    lam - α * loadVariance x ≤ lam - α * (x 0 / (1 - x 0)) * (meanLoad x) ^ 2 := by
  have hv := variance_dissipation_ge hx h2 hx0
  have hmul := mul_le_mul_of_nonneg_left hv hα
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 1. -/
theorem apInf_dawsonGirsanov_cancellation (α lam φ0 φ1 φ2 : ℝ)
    {x : ℕ → ℝ} (_hx : x ∈ infiniteSimplex) (_h2 : FiniteSecondLoad x) :
    let θ := α / 2
    let E := Real.exp (θ * meanLoad x)
    E * (x 0 * (1 - x 0) * φ2 +
        (-2 * θ * x 0 * meanLoad x) * φ1 +
        θ ^ 2 * loadVariance x * φ0 +
        (α * meanLoad x * x 0 - lam * x 0) * φ1 +
        θ * (lam - α * loadVariance x) * φ0) =
      E * (x 0 * (1 - x 0) * φ2 - lam * x 0 * φ1 +
        (α * lam / 2 - α ^ 2 / 4 * loadVariance x) * φ0) := by
  dsimp only
  ring

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem apInf_expMean_lyapunov_drift {α lam δ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hδ : 0 < δ) {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x)
    (hx0 : δ ≤ x 0) :
    let R := Real.sqrt (4 * lam / (α * δ))
    let K := α * lam * Real.exp (α / 2 * R)
    Real.exp (α / 2 * meanLoad x) * (α * lam / 2 - α ^ 2 / 4 * loadVariance x) ≤
      K - (α * lam / 2) * Real.exp (α / 2 * meanLoad x) := by
  intro R K
  have hEpos : 0 < Real.exp (α / 2 * meanLoad x) := Real.exp_pos _
  have hvar : δ * (meanLoad x) ^ 2 ≤ loadVariance x := by
    by_cases hx1 : x 0 = 1
    · have hm0 : meanLoad x = 0 := by
        have hcs := meanLoad_sq_le_one_sub_zero_mul_secondLoad hx h2
        rw [hx1, sub_self, zero_mul] at hcs
        nlinarith [sq_nonneg (meanLoad x)]
      rw [hm0, zero_pow two_ne_zero, mul_zero]
      exact loadVariance_nonneg hx.1
    · have hlt : x 0 < 1 := lt_of_le_of_ne (infiniteSimplex_le_one hx 0) hx1
      have h1 : δ ≤ x 0 / (1 - x 0) := by
        rw [le_div_iff₀ (sub_pos.mpr hlt)]
        nlinarith [hx.1 0]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
        (variance_dissipation_ge hx h2 hlt)
  rcases le_total R (meanLoad x) with hge | hle
  · have hRsq : 4 * lam / (α * δ) ≤ (meanLoad x) ^ 2 := by
      have h0 : 0 ≤ 4 * lam / (α * δ) := by positivity
      calc 4 * lam / (α * δ) = R ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ (meanLoad x) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    have hαδ : 4 * lam ≤ α * δ * (meanLoad x) ^ 2 := by
      rw [div_le_iff₀ (mul_pos hα hδ)] at hRsq
      linarith
    have hαv : α ^ 2 / 4 * loadVariance x ≥ α * lam := by
      have h1 : α * (δ * (meanLoad x) ^ 2) ≤ α * loadVariance x :=
        mul_le_mul_of_nonneg_left hvar hα.le
      nlinarith
    have hK0 : 0 ≤ K := by positivity
    nlinarith
  · have hE : Real.exp (α / 2 * meanLoad x) ≤ Real.exp (α / 2 * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (by positivity))
    have hv0 : 0 ≤ α ^ 2 / 4 * loadVariance x :=
      mul_nonneg (by positivity) (loadVariance_nonneg hx.1)
    have h1 : Real.exp (α / 2 * meanLoad x) * (α * lam / 2 - α ^ 2 / 4 * loadVariance x) ≤
        Real.exp (α / 2 * meanLoad x) * (α * lam / 2) := by
      nlinarith
    have h2' : Real.exp (α / 2 * meanLoad x) * (α * lam) ≤ K := by
      dsimp only [K]
      exact (mul_le_mul_of_nonneg_right hE (mul_pos hα hlam).le).trans_eq (mul_comm _ _)
    linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 1. -/
structure IsAPInfiniteSimplexLaw (α lam : ℝ) (x0 : ℕ → ℝ)
    (P : Measure C(ℝ≥0, ℕ → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start_ae : ∀ᵐ w ∂P, w 0 = x0
  mem_ae : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ infiniteSimplex
  meanLoad_ennreal_bound : ∀ t : ℝ≥0,
    ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * w t k)) ∂P ≤
      ENNReal.ofReal (meanLoad x0 + lam * (t : ℝ))
  secondLoad_ennreal_bound : ∀ t : ℝ≥0,
    ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) ∂P ≤
      ENNReal.ofReal (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) +
        lam ^ 2 * (t : ℝ) ^ 2)
  martingale :
    ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
    ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
      (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
          MvPolynomial.eval (projFin K (w s)) f -
          ∫ u in (s : ℝ)..t, apInfGenerator α lam f (w u.toNNReal)) *
        h (fun j => w (r j)) ∂P) = 0

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem IsAPInfiniteSimplexLaw.finiteSecondLoad_ae {α lam : ℝ} {x0 : ℕ → ℝ}
    {P : Measure C(ℝ≥0, ℕ → ℝ)} (hP : IsAPInfiniteSimplexLaw α lam x0 P) (t : ℝ≥0) :
    ∀ᵐ w ∂P, FiniteSecondLoad (w t) := by
  have hlt : ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) ∂P < ⊤ :=
    (hP.secondLoad_ennreal_bound t).trans_lt ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ w ∂P, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k =>
      (ENNReal.continuous_ofReal.comp (continuous_const.mul
        ((continuous_apply k).comp (continuous_eval_const t)))).measurable.aemeasurable) hlt.ne
  filter_upwards [hP.mem_ae, hfin] with w hw hfw
  have hnn (k : ℕ) : 0 ≤ (k : ℝ) ^ 2 * w t k := mul_nonneg (sq_nonneg _) ((hw t).1 k)
  refine summable_of_sum_range_le hnn (c := (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)).toReal)
    fun L => ?_
  have h1 : ENNReal.ofReal (∑ k ∈ range L, (k : ℝ) ^ 2 * w t k) ≤
      ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
    exact ENNReal.sum_le_tsum (range L)
  exact (ENNReal.ofReal_le_iff_le_toReal hfw.ne).mp h1

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem IsAPInfiniteSimplexLaw.meanLoad_bound {α lam : ℝ} {x0 : ℕ → ℝ}
    {P : Measure C(ℝ≥0, ℕ → ℝ)} (hP : IsAPInfiniteSimplexLaw α lam x0 P) (t : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (meanLoad (w t)) ∂P ≤
      ENNReal.ofReal (meanLoad x0 + lam * (t : ℝ)) := by
  refine le_trans (lintegral_mono_ae ?_) (hP.meanLoad_ennreal_bound t)
  filter_upwards [hP.mem_ae, hP.finiteSecondLoad_ae t] with w hw h2
  have h1 := h2.finiteFirstLoad (hw t)
  rw [meanLoad, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (Nat.cast_nonneg k) ((hw t).1 k))
    h1]

end CylinderGeneratorAndIdentities

section DiscreteVilleAndCoupling

/-- Source: ethier_kurtz1986, ch. 2, sec. 2. -/
theorem finChain_measureReal_exists_gt_le {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (C : FinChain S) {V : S → ℝ} (hV0 : ∀ z, 0 ≤ V z)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hdrift : ∀ z, C.expect V z ≤ V z + δ)
    (m : ℕ) (x : S) :
    R * (C.pathLaw x).real {ω | ∃ k ≤ m, R < V (ω k)} ≤ V x + (m : ℝ) * δ := by
  induction m generalizing x with
  | zero =>
    by_cases hx : R < V x
    · have h1 : (C.pathLaw x).real {ω | ∃ k ≤ 0, R < V (ω k)} ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have h2 := mul_le_mul_of_nonneg_left h1 hR.le
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
    · have hae : ∀ᵐ ω ∂C.pathLaw x, ω ∉ {ω | ∃ k ≤ 0, R < V (ω k)} := by
        filter_upwards [C.ae_eval_zero x] with ω hω hmem
        obtain ⟨k, hk, hlt⟩ := hmem
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        rw [hω] at hlt
        exact hx hlt
      have h0 : (C.pathLaw x) {ω | ∃ k ≤ 0, R < V (ω k)} = 0 := by
        simpa only [ae_iff, Set.mem_ofPred_eq, not_not] using hae
      rw [Measure.real_def, h0, ENNReal.toReal_zero, mul_zero]
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hV0 x
  | succ m ih =>
    by_cases hx : R < V x
    · have h1 : (C.pathLaw x).real {ω | ∃ k ≤ m + 1, R < V (ω k)} ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have h2 := mul_le_mul_of_nonneg_left h1 hR.le
      have hmd : 0 ≤ ((m + 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
      linarith
    · let E : Set (ℕ → S) := {ω | ∃ k ≤ m, R < V (ω k)}
      have hEm : MeasurableSet E := by
        have hE : E = ⋃ k ∈ range (m + 1), {ω : ℕ → S | R < V (ω k)} := by
          ext ω
          simp only [E, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
            exists_prop]
        rw [hE]
        exact MeasurableSet.biUnion (countable_toSet _) fun k _ =>
          measurableSet_lt measurable_const ((Measurable.of_discrete (f := V)).comp
            (measurable_pi_apply k))
      have hae : ({ω | ∃ k ≤ m + 1, R < V (ω k)} : Set (ℕ → S)) =ᵐ[C.pathLaw x]
          (fun ω k => ω (1 + k)) ⁻¹' E := by
        filter_upwards [C.ae_eval_zero x] with ω hω
        change (∃ k ≤ m + 1, R < V (ω k)) = (∃ k ≤ m, R < V (ω (1 + k)))
        apply propext
        constructor
        · rintro ⟨k, hk, hlt⟩
          cases k with
          | zero => rw [hω] at hlt; exact absurd hlt hx
          | succ j => exact ⟨j, Nat.le_of_succ_le_succ hk, by simpa [Nat.add_comm] using hlt⟩
        · rintro ⟨j, hj, hlt⟩
          exact ⟨j + 1, Nat.succ_le_succ hj, by simpa [Nat.add_comm] using hlt⟩
      have hmeas : (C.pathLaw x) {ω | ∃ k ≤ m + 1, R < V (ω k)} =
          ((C.pathLaw x).map fun ω k => ω (1 + k)) E := by
        rw [measure_congr hae, Measure.map_apply (DiscreteProcess.measurable_shift 1) hEm]
      rw [Measure.real_def, hmeas, C.map_shift_one x, Measure.bind_apply hEm
        C.toProcess.traj.aemeasurable]
      have hlhs : (∫⁻ y, C.toProcess.traj y E ∂C.kernel x).toReal =
          ∑ y : S, C.P x y * (C.pathLaw y).real E := by
        have hker : C.kernel x = ∑ y : S, ENNReal.ofReal (C.P x y) • Measure.dirac y := by
          classical
          ext s hs
          rw [Measure.coe_finsetSum, Finset.sum_apply]
          have hsc : s = ⋃ y ∈ (univ.filter (· ∈ s)), ({y} : Set S) := by ext y; simp
          calc C.kernel x s
              = C.kernel x (⋃ y ∈ (univ.filter (· ∈ s)), ({y} : Set S)) := by rw [← hsc]
            _ = ∑ y ∈ univ.filter (· ∈ s), ENNReal.ofReal (C.P x y) := by
                rw [measure_biUnion_finset
                  (fun a _ b _ h => Set.disjoint_singleton.mpr h)
                  (fun y _ => measurableSet_singleton y)]
                exact Finset.sum_congr rfl fun y _ => C.kernel_apply_singleton x y
            _ = ∑ y : S, (ENNReal.ofReal (C.P x y) • Measure.dirac y) s := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun y _ => ?_
                simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
                  Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
        rw [hker, lintegral_finsetSum_measure]
        simp_rw [lintegral_smul_measure, lintegral_dirac' _ (C.toProcess.traj.measurable_coe hEm),
          smul_eq_mul]
        rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (C.nonneg x y), Measure.real_def]
        rfl
      rw [hlhs, Finset.mul_sum]
      calc ∑ y : S, R * (C.P x y * (C.pathLaw y).real E)
          = ∑ y : S, C.P x y * (R * (C.pathLaw y).real E) :=
            Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y : S, C.P x y * (V y + (m : ℝ) * δ) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.nonneg x y)
        _ = C.expect V x + (m : ℝ) * δ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, C.row_sum, one_mul,
              FinChain.expect_apply]
        _ ≤ (V x + δ) + (m : ℝ) * δ := by linarith [hdrift x]
        _ = V x + ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring

theorem finChain_pathProduct_eq_of_agree {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (C₁ C₂ : FinChain S) {A : Set S}
    (hA : ∀ z ∈ A, ∀ w, C₁.P z w = C₂.P z w) (M : ℕ) (γ : Fin (M + 1) → S)
    (hγ : ∀ k : Fin M, γ k.castSucc ∈ A) (x : S) :
    C₁.pathProduct (M + 1) (fun k y => if y = γ k then 1 else 0) x =
      C₂.pathProduct (M + 1) (fun k y => if y = γ k then 1 else 0) x := by
  induction M generalizing x with
  | zero =>
    simp only [FinChain.pathProduct_succ, FinChain.pathProduct_zero, mul_one,
      C₁.row_sum, C₂.row_sum]
  | succ M ih =>
    simp only [FinChain.pathProduct_succ]
    by_cases hx : x = γ 0
    · subst hx
      simp only [ite_true, one_mul]
      have h0 : γ 0 ∈ A := hγ ⟨0, Nat.succ_pos M⟩
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hA (γ 0) h0 y]
      congr 1
      exact ih (fun k => γ k.succ) (fun k => hγ k.succ) y
    · simp only [hx, ite_false, zero_mul]

/-- Source: ethier_kurtz1986, ch. 4, sec. 6. -/
theorem finChain_measure_inter_eq_of_agree {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (C₁ C₂ : FinChain S) {A : Set S}
    (hA : ∀ z ∈ A, ∀ w, C₁.P z w = C₂.P z w) (M : ℕ) (Q : (Fin (M + 1) → S) → Prop)
    (x : S) :
    C₁.pathLaw x {ω | Q (fun k : Fin (M + 1) => ω k.val) ∧ ∀ k : Fin M, ω k.val ∈ A} =
      C₂.pathLaw x {ω | Q (fun k : Fin (M + 1) => ω k.val) ∧ ∀ k : Fin M, ω k.val ∈ A} := by
  classical
  let E : Set (ℕ → S) := {ω | Q (fun k : Fin (M + 1) => ω k.val) ∧ ∀ k : Fin M, ω k.val ∈ A}
  let good : Finset (Fin (M + 1) → S) :=
    univ.filter fun γ => Q γ ∧ ∀ k : Fin M, γ k.castSucc ∈ A
  let cyl (γ : Fin (M + 1) → S) : Set (ℕ → S) :=
    {ω | ∀ k : Fin (M + 1), ω k.val = γ k}
  have hcyl_m (γ : Fin (M + 1) → S) : MeasurableSet (cyl γ) := by
    have : cyl γ = ⋂ k : Fin (M + 1), {ω : ℕ → S | ω k.val = γ k} := by ext ω; simp [cyl]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      (measurable_pi_apply (a := k.val) : Measurable fun ω : ℕ → S => ω k.val)
        (measurableSet_singleton (γ k))
  have hdisj : (good : Set (Fin (M + 1) → S)).PairwiseDisjoint cyl := by
    intro γ₁ _ γ₂ _ hne
    change Disjoint (cyl γ₁) (cyl γ₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext k
    exact (h1 k).symm.trans (h2 k)
  have hunion : E = ⋃ γ ∈ good, cyl γ := by
    ext ω
    simp only [E, mem_ofPred_eq, mem_iUnion, mem_filter, Finset.mem_univ, true_and, good, cyl]
    constructor
    · rintro ⟨hQ, hAω⟩
      exact ⟨fun k => ω k.val, ⟨hQ, fun k => hAω k⟩, fun _ => rfl⟩
    · rintro ⟨γ, ⟨hQ, hAγ⟩, hEq⟩
      have hfun : (fun k : Fin (M + 1) => ω k.val) = γ := funext hEq
      refine ⟨hfun ▸ hQ, fun k => ?_⟩
      have hk : ω k.val = γ k.castSucc := hEq k.castSucc
      rw [hk]
      exact hAγ k
  have hcyl_eq (γ : Fin (M + 1) → S) (hγ : ∀ k : Fin M, γ k.castSucc ∈ A) :
      C₁.pathLaw x (cyl γ) = C₂.pathLaw x (cyl γ) := by
    have hreal (C : FinChain S) :
        (C.pathLaw x).real (cyl γ) =
          C.pathProduct (M + 1) (fun k y => if y = γ k then 1 else 0) x := by
      rw [← C.integral_prod_eval (M + 1) (fun k y => if y = γ k then 1 else 0) x]
      have hind : (fun ω : ℕ → S => ∏ k : Fin (M + 1), if ω k.val = γ k then (1 : ℝ) else 0) =
          (cyl γ).indicator (1 : (ℕ → S) → ℝ) := by
        ext ω
        by_cases hω : ω ∈ cyl γ
        · rw [Set.indicator_of_mem hω]
          exact Finset.prod_eq_one fun k _ => by simp only [hω k, ↓reduceIte]
        · rw [Set.indicator_of_notMem hω]
          have hex : ∃ k : Fin (M + 1), ω k.val ≠ γ k := by
            by_contra h
            push Not at h
            exact hω h
          obtain ⟨k, hk⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp only [hk, ↓reduceIte])
      rw [hind, integral_indicator_one (hcyl_m γ)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (C₁.pathLaw x) (cyl γ)),
      ← ENNReal.ofReal_toReal (measure_ne_top (C₂.pathLaw x) (cyl γ)),
      ← Measure.real_def, ← Measure.real_def,
      hreal C₁, hreal C₂, finChain_pathProduct_eq_of_agree C₁ C₂ hA M γ hγ x]
  change C₁.pathLaw x E = C₂.pathLaw x E
  rw [hunion, measure_biUnion_finset hdisj fun γ _ => hcyl_m γ,
    measure_biUnion_finset hdisj fun γ _ => hcyl_m γ]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  exact hcyl_eq γ ((mem_filter.mp hγ).2.2)

end DiscreteVilleAndCoupling

section FiniteNInfiniteSimplexExistence

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def infMoranK (n : ℕ) : ℕ := n + 1

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def infMoranN (α lam : ℝ) (n : ℕ) : ℕ :=
  ⌈α * ((infMoranK n : ℕ) : ℝ) + lam⌉₊ + (infMoranK n + 1) ^ 3 + 2

theorem infMoranN_pos (α lam : ℝ) (n : ℕ) : 0 < infMoranN α lam n := by
  unfold infMoranN; omega

theorem two_le_infMoranN (α lam : ℝ) (n : ℕ) : 2 ≤ infMoranN α lam n := by
  unfold infMoranN; omega

theorem le_infMoranN (α lam : ℝ) (n : ℕ) :
    α * ((infMoranK n : ℕ) : ℝ) + lam ≤ (infMoranN α lam n : ℝ) := by
  unfold infMoranN
  have h1 : α * ((infMoranK n : ℕ) : ℝ) + lam ≤ (⌈α * ((infMoranK n : ℕ) : ℝ) + lam⌉₊ : ℝ) :=
    Nat.le_ceil _
  have h2 : (⌈α * ((infMoranK n : ℕ) : ℝ) + lam⌉₊ : ℝ) ≤
      ((⌈α * ((infMoranK n : ℕ) : ℝ) + lam⌉₊ + (infMoranK n + 1) ^ 3 + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega :
      ⌈α * ((infMoranK n : ℕ) : ℝ) + lam⌉₊ ≤
        ⌈α * ((infMoranK n : ℕ) : ℝ) + lam⌉₊ + (infMoranK n + 1) ^ 3 + 2)
  exact h1.trans h2

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def finLoadFreq (K N : ℕ) (v : Fin N → Fin (K + 1)) : Fin (K + 1) → ℝ :=
  fun k => ((univ.filter fun i => v i = k).card : ℝ) / N

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def embedFreq (K N : ℕ) (v : Fin N → Fin (K + 1)) : ℕ → ℝ :=
  fun k => if h : k < K + 1 then finLoadFreq K N v ⟨k, h⟩ else 0

theorem finLoadFreq_eq_sum (K N : ℕ) (v : Fin N → Fin (K + 1)) (k : Fin (K + 1)) :
    finLoadFreq K N v k = (N : ℝ)⁻¹ * ∑ i : Fin N, if v i = k then (1 : ℝ) else 0 := by
  simp only [finLoadFreq, natCast_card_filter, div_eq_inv_mul]

theorem finLoadFreq_nonneg (K N : ℕ) (v : Fin N → Fin (K + 1)) (k : Fin (K + 1)) :
    0 ≤ finLoadFreq K N v k := by
  simp only [finLoadFreq]; positivity

theorem sum_finLoadFreq {K N : ℕ} (hN : 0 < N) (v : Fin N → Fin (K + 1)) :
    ∑ k : Fin (K + 1), finLoadFreq K N v k = 1 := by
  simp only [finLoadFreq_eq_sum, ← mul_sum]
  rw [sum_comm]
  simp only [sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).2 hN.ne')

theorem finLoadFreq_update {K N : ℕ} (v : Fin N → Fin (K + 1)) (i : Fin N) (h : Fin (K + 1)) :
    finLoadFreq K N (Function.update v i h) =
      finLoadFreq K N v + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single (v i) 1) := by
  funext k
  have hpt : ∀ j : Fin N, (if Function.update v i h j = k then (1 : ℝ) else 0) =
      (if v j = k then 1 else 0) +
        if j = i then ((Pi.single h 1 : Fin (K + 1) → ℝ) k -
          (Pi.single (v i) 1 : Fin (K + 1) → ℝ) k) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Pi.single_apply, ite_true]
      by_cases h1 : h = k
      · subst h1
        by_cases h2 : v j = h
        · rw [h2]; simp
        · simp [h2, Ne.symm h2]
      · by_cases h2 : v j = k
        · rw [h2]; simp [h1, Ne.symm h1]
        · simp [h1, Ne.symm h1, h2, Ne.symm h2]
    · simp [hj]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, finLoadFreq_eq_sum]
  rw [sum_congr rfl fun j _ => hpt j, sum_add_distrib]
  simp only [sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem embedFreq_mem_infiniteSimplex {K N : ℕ} (hN : 0 < N) (v : Fin N → Fin (K + 1)) :
    embedFreq K N v ∈ infiniteSimplex := by
  refine ⟨fun k => ?_, ?_⟩
  · dsimp only [embedFreq]
    split_ifs
    · exact finLoadFreq_nonneg K N v _
    · exact le_rfl
  · have hsum : ∑ k ∈ range (K + 1), embedFreq K N v k = 1 := by
      rw [← sum_finLoadFreq hN v, ← Fin.sum_univ_eq_sum_range (embedFreq K N v) (K + 1)]
      exact sum_congr rfl fun k _ => by simp only [embedFreq, k.is_lt, ↓reduceDIte, Fin.eta]
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    simp only [embedFreq, not_lt.mpr hk, ↓reduceDIte]

theorem meanLoad_embedFreq (K N : ℕ) (v : Fin N → Fin (K + 1)) :
    meanLoad (embedFreq K N v) = ∑ k : Fin (K + 1), (k.val : ℝ) * finLoadFreq K N v k := by
  have hsupp : ∀ k ∉ range (K + 1), (k : ℝ) * embedFreq K N v k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [embedFreq, not_lt.mpr hk, ↓reduceDIte, mul_zero]
  rw [meanLoad, tsum_eq_sum hsupp,
    ← Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * embedFreq K N v k) (K + 1)]
  exact sum_congr rfl fun k _ => by simp only [embedFreq, k.is_lt, ↓reduceDIte, Fin.eta]

theorem secondLoad_embedFreq (K N : ℕ) (v : Fin N → Fin (K + 1)) :
    secondLoad (embedFreq K N v) = ∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * finLoadFreq K N v k := by
  have hsupp : ∀ k ∉ range (K + 1), (k : ℝ) ^ 2 * embedFreq K N v k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [embedFreq, not_lt.mpr hk, ↓reduceDIte, mul_zero]
  rw [secondLoad, tsum_eq_sum hsupp,
    ← Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) ^ 2 * embedFreq K N v k) (K + 1)]
  exact sum_congr rfl fun k _ => by simp only [embedFreq, k.is_lt, ↓reduceDIte, Fin.eta]

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def finDrift (K : ℕ) (α lam : ℝ) (x : Fin (K + 1) → ℝ) (k : Fin (K + 1)) : ℝ :=
  α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k +
    (if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0) -
    (if k.val < K then lam * x k else 0)

theorem sum_finDrift (K : ℕ) (α lam : ℝ) {x : Fin (K + 1) → ℝ} (hx : ∑ k, x k = 1) :
    ∑ k : Fin (K + 1), finDrift K α lam x k = 0 := by
  simp_rw [finDrift, sum_sub_distrib, sum_add_distrib]
  have hsel : (∑ k : Fin (K + 1),
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) = 0 := by
    have hsplit : ∀ k : Fin (K + 1),
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k =
          α * (∑ j : Fin (K + 1), (j.val : ℝ) * x j) * x k - α * ((k.val : ℝ) * x k) :=
      fun k => by ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum, hx, mul_one, sub_self]
  have hmut : (∑ k : Fin (K + 1), if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0) =
      ∑ k : Fin (K + 1), if k.val < K then lam * x k else 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, i.is_lt, ↓reduceIte]
    rfl
  linarith

theorem finDrift_eq_apInfDrift {K N : ℕ} {α lam : ℝ} (v : Fin N → Fin (K + 1))
    {k : Fin (K + 1)} (hk : k.val < K) :
    finDrift K α lam (finLoadFreq K N v) k = apInfDrift α lam (embedFreq K N v) k.val := by
  unfold finDrift apInfDrift
  rw [meanLoad_embedFreq]
  simp only [hk, ↓reduceIte]
  have hx : embedFreq K N v k.val = finLoadFreq K N v k := by
    simp only [embedFreq, k.is_lt, ↓reduceDIte, Fin.eta]
  rw [hx]
  by_cases hk0 : k.val = 0
  · simp only [hk0, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, zero_sub]
    ring
  · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hprev : embedFreq K N v (k.val - 1) = finLoadFreq K N v ⟨k.val - 1, by omega⟩ := by
      simp only [embedFreq, show k.val - 1 < K + 1 by omega, ↓reduceDIte]
    simp only [hpos, ↓reduceDIte, hprev, hk0, ↓reduceIte]
    ring

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def infMoranRate (K N : ℕ) (α lam : ℝ) (x : Fin (K + 1) → ℝ)
    (k : Fin (K + 1)) : ℝ :=
  x k + (N : ℝ)⁻¹ * finDrift K α lam x k

theorem sum_infMoranRate (K N : ℕ) (α lam : ℝ) {x : Fin (K + 1) → ℝ} (hx : ∑ k, x k = 1) :
    ∑ k : Fin (K + 1), infMoranRate K N α lam x k = 1 := by
  simp only [infMoranRate, sum_add_distrib, ← mul_sum, sum_finDrift K α lam hx, hx,
    mul_zero, add_zero]

theorem infMoranRate_nonneg {K N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (hKN : α * (K : ℝ) + lam ≤ (N : ℝ)) (hN : 0 < N)
    {x : Fin (K + 1) → ℝ} (hx0 : ∀ k, 0 ≤ x k) (k : Fin (K + 1)) :
    0 ≤ infMoranRate K N α lam x k := by
  unfold infMoranRate finDrift
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm0 : 0 ≤ ∑ j : Fin (K + 1), (j.val : ℝ) * x j :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx0 j)
  have hkK : (k.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k.val ≤ K by omega)
  have hsel : -(α * (K : ℝ)) * x k ≤
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k := by
    nlinarith [mul_nonneg hα (hx0 k)]
  have hin : 0 ≤ if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0 := by
    split_ifs
    · exact mul_nonneg hlam (hx0 _)
    · exact le_rfl
  have hout : (if k.val < K then lam * x k else 0) ≤ lam * x k := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hlam (hx0 k)
  have hlow : -(α * (K : ℝ) + lam) * x k ≤
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k +
        (if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0) -
        (if k.val < K then lam * x k else 0) := by linarith
  have h1 : -(N : ℝ) * x k ≤ -(α * (K : ℝ) + lam) * x k := by
    nlinarith [hx0 k]
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hlow) (inv_nonneg.mpr hNpos.le)
  have hcancel : (N : ℝ)⁻¹ * (-(N : ℝ) * x k) = -x k := by
    field_simp [hNpos.ne']
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def infMoranKernel (K N : ℕ) (α lam : ℝ)
    (v v' : Fin N → Fin (K + 1)) : ℝ :=
  ∑ i : Fin N, ∑ h : Fin (K + 1),
    if Function.update v i h = v' then
      (N : ℝ)⁻¹ * infMoranRate K N α lam (finLoadFreq K N v) h
    else 0

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def infMoranChain {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ) :
    FinChain (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) where
  P := infMoranKernel (infMoranK n) (infMoranN α lam n) α lam
  nonneg v v' := sum_nonneg fun i _ => sum_nonneg fun h _ => by
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (infMoranRate_nonneg hα hlam (le_infMoranN α lam n) (infMoranN_pos α lam n)
          (finLoadFreq_nonneg _ _ v) h)
    · exact le_rfl
  row_sum v := by
    unfold infMoranKernel
    rw [sum_comm]
    have h1 : ∀ i : Fin (infMoranN α lam n),
        (∑ v', ∑ h, if Function.update v i h = v' then
          (infMoranN α lam n : ℝ)⁻¹ *
            infMoranRate (infMoranK n) (infMoranN α lam n) α lam
              (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h else 0) =
        (infMoranN α lam n : ℝ)⁻¹ := by
      intro i
      rw [sum_comm]
      have h2 : ∀ h : Fin (infMoranK n + 1),
          (∑ v', if Function.update v i h = v' then
            (infMoranN α lam n : ℝ)⁻¹ *
              infMoranRate (infMoranK n) (infMoranN α lam n) α lam
                (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h else 0) =
          (infMoranN α lam n : ℝ)⁻¹ *
            infMoranRate (infMoranK n) (infMoranN α lam n) α lam
              (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h := fun h => by
        simp only [sum_ite_eq, Finset.mem_univ, ite_true]
      rw [sum_congr rfl fun h _ => h2 h, ← mul_sum,
        sum_infMoranRate _ _ _ _ (sum_finLoadFreq (infMoranN_pos α lam n) v), mul_one]
    rw [sum_congr rfl fun i _ => h1 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).2 (infMoranN_pos α lam n).ne')

theorem infMoranChain_P {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ) :
    (infMoranChain hα hlam n).P =
      infMoranKernel (infMoranK n) (infMoranN α lam n) α lam :=
  rfl

theorem sum_inv_mul_eq_sum_finLoadFreq {K N : ℕ} (v : Fin N → Fin (K + 1))
    (Φ : Fin (K + 1) → ℝ) :
    ∑ i : Fin N, (N : ℝ)⁻¹ * Φ (v i) = ∑ k : Fin (K + 1), finLoadFreq K N v k * Φ k := by
  have e : ∀ k, finLoadFreq K N v k * Φ k =
      ∑ i : Fin N, if v i = k then (N : ℝ)⁻¹ * Φ k else 0 := fun k => by
    rw [finLoadFreq_eq_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl fun k _ => e k, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_ite_eq, Finset.mem_univ, ite_true]

theorem infMoranChain_expect_comp {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (Φ : (Fin (infMoranK n + 1) → ℝ) → ℝ)
    (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :
    (infMoranChain hα hlam n).expect
        (Φ ∘ finLoadFreq (infMoranK n) (infMoranN α lam n)) v =
      ∑ g : Fin (infMoranK n + 1),
        finLoadFreq (infMoranK n) (infMoranN α lam n) v g *
          ∑ h : Fin (infMoranK n + 1),
            infMoranRate (infMoranK n) (infMoranN α lam n) α lam
              (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h *
              Φ (finLoadFreq (infMoranK n) (infMoranN α lam n) v +
                (infMoranN α lam n : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1)) := by
  rw [FinChain.expect_apply, infMoranChain_P]
  unfold infMoranKernel
  simp_rw [sum_mul]
  rw [sum_comm]
  have h1 : ∀ i : Fin (infMoranN α lam n),
      (∑ v', ∑ h, (if Function.update v i h = v' then
          (infMoranN α lam n : ℝ)⁻¹ *
            infMoranRate (infMoranK n) (infMoranN α lam n) α lam
              (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h else 0) *
          Φ (finLoadFreq (infMoranK n) (infMoranN α lam n) v')) =
      (infMoranN α lam n : ℝ)⁻¹ *
        ∑ h : Fin (infMoranK n + 1),
          infMoranRate (infMoranK n) (infMoranN α lam n) α lam
            (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h *
            Φ (finLoadFreq (infMoranK n) (infMoranN α lam n) v +
              (infMoranN α lam n : ℝ)⁻¹ • (Pi.single h 1 - Pi.single (v i) 1)) := by
    intro i
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true, finLoadFreq_update,
      mul_assoc]
  simp only [Function.comp_apply]
  let Ψ : Fin (infMoranK n + 1) → ℝ := fun g =>
    ∑ h : Fin (infMoranK n + 1),
      infMoranRate (infMoranK n) (infMoranN α lam n) α lam
        (finLoadFreq (infMoranK n) (infMoranN α lam n) v) h *
        Φ (finLoadFreq (infMoranK n) (infMoranN α lam n) v +
          (infMoranN α lam n : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1))
  rw [sum_congr rfl fun i _ => h1 i]
  exact sum_inv_mul_eq_sum_finLoadFreq v Ψ

theorem infMoranChain_step {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    {v v' : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)}
    (hP : (infMoranChain hα hlam n).P v v' ≠ 0) (k : ℕ) :
    |embedFreq (infMoranK n) (infMoranN α lam n) v' k -
        embedFreq (infMoranK n) (infMoranN α lam n) v k| ≤
      1 / (infMoranN α lam n : ℝ) := by
  have hex : ∃ i h, Function.update v i h = v' := by
    by_contra hc
    push Not at hc
    apply hP
    rw [infMoranChain_P]
    unfold infMoranKernel
    refine sum_eq_zero fun i _ => sum_eq_zero fun h _ => ?_
    simp [hc i h]
  obtain ⟨i, h, rfl⟩ := hex
  dsimp only [embedFreq]
  split_ifs with hk
  · rw [finLoadFreq_update]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
      abs_mul, abs_inv, Nat.abs_cast, one_div]
    have h1 : |(Pi.single h 1 : Fin (infMoranK n + 1) → ℝ) ⟨k, hk⟩ -
        (Pi.single (v i) 1 : Fin (infMoranK n + 1) → ℝ) ⟨k, hk⟩| ≤ 1 := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
  · simp only [sub_self, abs_zero]
    positivity

theorem infMoranChain_coord_expect {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) (k : Fin (infMoranK n + 1)) :
    (infMoranChain hα hlam n).expect
        (fun v' => finLoadFreq (infMoranK n) (infMoranN α lam n) v' k) v -
      finLoadFreq (infMoranK n) (infMoranN α lam n) v k =
      finDrift (infMoranK n) α lam (finLoadFreq (infMoranK n) (infMoranN α lam n) v) k /
        (infMoranN α lam n : ℝ) ^ 2 := by
  let K := infMoranK n
  let N := infMoranN α lam n
  let x : Fin (K + 1) → ℝ := finLoadFreq K N v
  have hx1 : ∑ j, x j = 1 := sum_finLoadFreq (infMoranN_pos α lam n) v
  have hr1 : ∑ h, infMoranRate K N α lam x h = 1 := sum_infMoranRate K N α lam hx1
  have hex := infMoranChain_expect_comp hα hlam n (fun y => y k) v
  change (infMoranChain hα hlam n).expect
      ((fun y : Fin (K + 1) → ℝ => y k) ∘ finLoadFreq K N) v - x k = _
  rw [hex]
  change (∑ g : Fin (K + 1), x g * ∑ h : Fin (K + 1), infMoranRate K N α lam x h *
    ((x + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1) : Fin (K + 1) → ℝ) k)) - x k = _
  have hterm : ∀ g h : Fin (K + 1),
      ((x + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1) : Fin (K + 1) → ℝ) k) =
        x k + (N : ℝ)⁻¹ * ((if h = k then 1 else 0) - (if g = k then 1 else 0)) := fun g h => by
    simp [Pi.single_apply, eq_comm]
  simp_rw [hterm]
  have hin : ∀ g : Fin (K + 1),
      ∑ h : Fin (K + 1), infMoranRate K N α lam x h *
        (x k + (N : ℝ)⁻¹ * ((if h = k then 1 else 0) - (if g = k then 1 else 0))) =
      x k + (N : ℝ)⁻¹ * (infMoranRate K N α lam x k - if g = k then 1 else 0) := fun g => by
    have e : ∀ h : Fin (K + 1),
        infMoranRate K N α lam x h *
          (x k + (N : ℝ)⁻¹ * ((if h = k then 1 else 0) - (if g = k then 1 else 0))) =
        infMoranRate K N α lam x h * x k +
          (N : ℝ)⁻¹ * (if h = k then infMoranRate K N α lam x h else 0) -
          (N : ℝ)⁻¹ * (if g = k then (1 : ℝ) else 0) * infMoranRate K N α lam x h := fun h => by
      split_ifs <;> ring
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hr1, one_mul, mul_one]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [hin]
  have hout : ∑ g : Fin (K + 1), x g *
      (x k + (N : ℝ)⁻¹ * (infMoranRate K N α lam x k - if g = k then 1 else 0)) =
      x k + (N : ℝ)⁻¹ * (infMoranRate K N α lam x k - x k) := by
    have e : ∀ g : Fin (K + 1),
        x g * (x k + (N : ℝ)⁻¹ * (infMoranRate K N α lam x k - if g = k then 1 else 0)) =
        x g * x k + (N : ℝ)⁻¹ * infMoranRate K N α lam x k * x g -
          (N : ℝ)⁻¹ * (if g = k then x g else 0) := fun g => by
      split_ifs <;> ring
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hx1, one_mul, mul_one]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hout]
  dsimp only [infMoranRate, K, N, x]
  have hN0 : (infMoranN α lam n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (infMoranN_pos α lam n).ne'
  field_simp [hN0]
  ring

theorem infMoranChain_meanLoad_drift_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :
    (infMoranChain hα hlam n).expect
        (fun v' => meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v')) v ≤
      meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) +
        lam / (infMoranN α lam n : ℝ) ^ 2 := by
  let K := infMoranK n
  let N := infMoranN α lam n
  let x := finLoadFreq K N v
  have hx0 : ∀ k, 0 ≤ x k := finLoadFreq_nonneg K N v
  have hx1 : ∑ k, x k = 1 := sum_finLoadFreq (infMoranN_pos α lam n) v
  have hlin : (infMoranChain hα hlam n).expect (fun v' => meanLoad (embedFreq K N v')) v -
      meanLoad (embedFreq K N v) =
      (∑ k : Fin (K + 1), (k.val : ℝ) * finDrift K α lam x k) / (N : ℝ) ^ 2 := by
    simp_rw [meanLoad_embedFreq, FinChain.expect_apply, Finset.mul_sum]
    rw [sum_comm]
    have hsub : (∑ k : Fin (K + 1), ∑ v', (infMoranChain hα hlam n).P v v' *
        ((k.val : ℝ) * finLoadFreq K N v' k)) - ∑ k : Fin (K + 1), (k.val : ℝ) * x k =
        ∑ k : Fin (K + 1), (k.val : ℝ) *
          ((infMoranChain hα hlam n).expect (fun v' => finLoadFreq K N v' k) v - x k) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [FinChain.expect_apply, mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun v' _ => by ring
    rw [hsub]
    dsimp only [x, K, N]
    simp_rw [infMoranChain_coord_expect hα hlam n v, ← mul_div_assoc, ← sum_div]
  have hdrift_le : ∑ k : Fin (K + 1), (k.val : ℝ) * finDrift K α lam x k ≤ lam := by
    have hsplit : ∀ k : Fin (K + 1), (k.val : ℝ) * finDrift K α lam x k =
        α * ((k.val : ℝ) * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) +
          ((if h : 0 < k.val then lam * (k.val : ℝ) * x ⟨k.val - 1, by omega⟩ else 0) -
            (if k.val < K then lam * (k.val : ℝ) * x k else 0)) := fun k => by
      unfold finDrift
      split_ifs <;> ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    have hvar : (∑ k : Fin (K + 1),
        (k.val : ℝ) * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) ≤ 0 := by
      have hnn : 0 ≤ ∑ k : Fin (K + 1),
          ((k.val : ℝ) - ∑ j, (j.val : ℝ) * x j) ^ 2 * x k :=
        sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hx0 k)
      have hexp : (∑ k : Fin (K + 1), ((k.val : ℝ) - ∑ j, (j.val : ℝ) * x j) ^ 2 * x k) =
          -(∑ k : Fin (K + 1), (k.val : ℝ) * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) := by
        have h1 : ∀ k : Fin (K + 1), ((k.val : ℝ) - ∑ j, (j.val : ℝ) * x j) ^ 2 * x k =
            (k.val : ℝ) ^ 2 * x k - 2 * (∑ j, (j.val : ℝ) * x j) * ((k.val : ℝ) * x k) +
              (∑ j, (j.val : ℝ) * x j) ^ 2 * x k := fun k => by ring
        have h2 : ∀ k : Fin (K + 1),
            (k.val : ℝ) * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k =
              (∑ j, (j.val : ℝ) * x j) * ((k.val : ℝ) * x k) - (k.val : ℝ) ^ 2 * x k :=
          fun k => by ring
        simp_rw [h1, h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx1, mul_one]
        ring
      linarith
    have hmut : (∑ k : Fin (K + 1),
        if h : 0 < k.val then lam * (k.val : ℝ) * x ⟨k.val - 1, by omega⟩ else 0) -
        (∑ k : Fin (K + 1), if k.val < K then lam * (k.val : ℝ) * x k else 0) ≤ lam := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, ↓reduceIte, add_zero]
      rw [← sum_sub_distrib]
      have hterm : ∀ i : Fin K,
          lam * ((i.val + 1 : ℕ) : ℝ) * x ⟨i.val, by omega⟩ -
            (if (Fin.castSucc i).val < K then lam * ((Fin.castSucc i).val : ℝ) * x (Fin.castSucc i)
              else 0) = lam * x (Fin.castSucc i) := fun i => by
        simp only [Fin.val_castSucc, i.is_lt, ↓reduceIte]
        have heq : (⟨i.val, by omega⟩ : Fin (K + 1)) = Fin.castSucc i := rfl
        rw [heq]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [sum_congr rfl fun i _ => hterm i, ← mul_sum]
      have hle1 : ∑ i : Fin K, x (Fin.castSucc i) ≤ 1 := by
        have := Fin.sum_univ_castSucc x
        linarith [hx0 (Fin.last K)]
      exact (mul_le_mul_of_nonneg_left hle1 hlam).trans_eq (mul_one lam)
    have hαv := mul_nonpos_of_nonneg_of_nonpos hα hvar
    linarith
  have hdiv := div_le_div_of_nonneg_right hdrift_le (sq_nonneg (N : ℝ))
  linarith

theorem infMoranChain_secondLoad_drift_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :
    (infMoranChain hα hlam n).expect
        (fun v' => secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) v')) v ≤
      secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) +
        (2 * lam * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) + lam) /
          (infMoranN α lam n : ℝ) ^ 2 := by
  let K := infMoranK n
  let N := infMoranN α lam n
  let x := finLoadFreq K N v
  have hx0 : ∀ k, 0 ≤ x k := finLoadFreq_nonneg K N v
  have hx1 : ∑ k, x k = 1 := sum_finLoadFreq (infMoranN_pos α lam n) v
  have hlin : (infMoranChain hα hlam n).expect (fun v' => secondLoad (embedFreq K N v')) v -
      secondLoad (embedFreq K N v) =
      (∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * finDrift K α lam x k) / (N : ℝ) ^ 2 := by
    simp_rw [secondLoad_embedFreq, FinChain.expect_apply, Finset.mul_sum]
    rw [sum_comm]
    have hsub : (∑ k : Fin (K + 1), ∑ v', (infMoranChain hα hlam n).P v v' *
        ((k.val : ℝ) ^ 2 * finLoadFreq K N v' k)) - ∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * x k =
        ∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 *
          ((infMoranChain hα hlam n).expect (fun v' => finLoadFreq K N v' k) v - x k) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [FinChain.expect_apply, mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun v' _ => by ring
    rw [hsub]
    dsimp only [x, K, N]
    simp_rw [infMoranChain_coord_expect hα hlam n v, ← mul_div_assoc, ← sum_div]
  have hdrift_le : ∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * finDrift K α lam x k ≤
      2 * lam * (∑ k : Fin (K + 1), (k.val : ℝ) * x k) + lam := by
    have hsplit : ∀ k : Fin (K + 1), (k.val : ℝ) ^ 2 * finDrift K α lam x k =
        α * ((k.val : ℝ) ^ 2 * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) +
          ((if h : 0 < k.val then lam * (k.val : ℝ) ^ 2 * x ⟨k.val - 1, by omega⟩ else 0) -
            (if k.val < K then lam * (k.val : ℝ) ^ 2 * x k else 0)) := fun k => by
      unfold finDrift
      split_ifs <;> ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    have hsel : (∑ k : Fin (K + 1),
        (k.val : ℝ) ^ 2 * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) ≤ 0 := by
      have h1 : ∀ k : Fin (K + 1),
          (k.val : ℝ) ^ 2 * ((∑ j, (j.val : ℝ) * x j) - (k.val : ℝ)) * x k =
            (∑ j, (j.val : ℝ) * x j) * ((k.val : ℝ) ^ 2 * x k) - (k.val : ℝ) ^ 3 * x k :=
        fun k => by ring
      simp_rw [h1, sum_sub_distrib, ← mul_sum]
      linarith [fin_mean_mul_second_le_third hx0 hx1]
    have hmut : (∑ k : Fin (K + 1),
        if h : 0 < k.val then lam * (k.val : ℝ) ^ 2 * x ⟨k.val - 1, by omega⟩ else 0) -
        (∑ k : Fin (K + 1), if k.val < K then lam * (k.val : ℝ) ^ 2 * x k else 0) ≤
        2 * lam * (∑ k : Fin (K + 1), (k.val : ℝ) * x k) + lam := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, ↓reduceIte, add_zero]
      rw [← sum_sub_distrib]
      have hterm : ∀ i : Fin K,
          lam * ((i.val + 1 : ℕ) : ℝ) ^ 2 * x ⟨i.val, by omega⟩ -
            (if (Fin.castSucc i).val < K then
              lam * ((Fin.castSucc i).val : ℝ) ^ 2 * x (Fin.castSucc i) else 0) =
            lam * (2 * ((Fin.castSucc i).val : ℝ) * x (Fin.castSucc i) + x (Fin.castSucc i)) := by
        intro i
        simp only [Fin.val_castSucc, i.is_lt, ↓reduceIte]
        have heq : (⟨i.val, by omega⟩ : Fin (K + 1)) = Fin.castSucc i := rfl
        rw [heq]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [sum_congr rfl fun i _ => hterm i, ← mul_sum, sum_add_distrib]
      have h2sum : (∑ i : Fin K, 2 * ((Fin.castSucc i).val : ℝ) * x (Fin.castSucc i)) =
          2 * ∑ i : Fin K, ((Fin.castSucc i).val : ℝ) * x (Fin.castSucc i) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [h2sum]
      have hleM : ∑ i : Fin K, ((Fin.castSucc i).val : ℝ) * x (Fin.castSucc i) ≤
          ∑ k : Fin (K + 1), (k.val : ℝ) * x k := by
        rw [Fin.sum_univ_castSucc (fun k : Fin (K + 1) => (k.val : ℝ) * x k)]
        linarith [mul_nonneg (Nat.cast_nonneg (Fin.last K).val) (hx0 (Fin.last K))]
      have hle1 : ∑ i : Fin K, x (Fin.castSucc i) ≤ 1 := by
        have := Fin.sum_univ_castSucc x
        linarith [hx0 (Fin.last K)]
      nlinarith
    have hαs := mul_nonpos_of_nonneg_of_nonpos hα hsel
    linarith
  rw [meanLoad_embedFreq]
  have hdiv := div_le_div_of_nonneg_right hdrift_le (sq_nonneg (N : ℝ))
  linarith

theorem infMoranChain_expectN_meanLoad_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (m : ℕ) (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :
    (infMoranChain hα hlam n).expectN m
        (fun v' => meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v')) v ≤
      meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) +
        lam * (m : ℝ) / (infMoranN α lam n : ℝ) ^ 2 := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [FinChain.expectN_succ]
    have h1 := (infMoranChain hα hlam n).expect_mono ih v
    have hadd : (infMoranChain hα hlam n).expect
        (fun v' => meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v') +
          lam * (m : ℝ) / (infMoranN α lam n : ℝ) ^ 2) v =
        (infMoranChain hα hlam n).expect
          (fun v' => meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v')) v +
          lam * (m : ℝ) / (infMoranN α lam n : ℝ) ^ 2 := by
      simp_rw [FinChain.expect_apply, mul_add, sum_add_distrib, ← sum_mul,
        (infMoranChain hα hlam n).row_sum, one_mul]
    rw [hadd] at h1
    have h2 := infMoranChain_meanLoad_drift_le hα hlam n v
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [show lam * ((m : ℝ) + 1) / (infMoranN α lam n : ℝ) ^ 2 =
      lam / (infMoranN α lam n : ℝ) ^ 2 + lam * (m : ℝ) / (infMoranN α lam n : ℝ) ^ 2 by ring]

theorem finChain_expectN_succ_right {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S) (k : ℕ)
    (f : S → ℝ) (w : S) :
    C.expectN (k + 1) f w = C.expectN k (C.expect f) w := by
  induction k generalizing w with
  | zero => simp only [FinChain.expectN_succ, FinChain.expectN_zero]
  | succ k ih =>
    rw [FinChain.expectN_succ]
    exact (congrArg (fun g => C.expect g w) (funext ih)).trans
      (congrFun (FinChain.expectN_succ C k (C.expect f)) w).symm

theorem finChain_expectN_mono {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S) (k : ℕ)
    {f g : S → ℝ} (hfg : ∀ z, f z ≤ g z) (w : S) :
    C.expectN k f w ≤ C.expectN k g w := by
  induction k generalizing w with
  | zero => simpa using hfg w
  | succ k ih =>
    rw [FinChain.expectN_succ, FinChain.expectN_succ]
    exact C.expect_mono ih w

theorem finChain_expectN_add_mul_add_const {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (k : ℕ)
    (f g : S → ℝ) (a b : ℝ) (w : S) :
    C.expectN k (fun z => f z + a * g z + b) w =
      C.expectN k f w + a * C.expectN k g w + b := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [FinChain.expectN_succ, FinChain.expectN_succ, FinChain.expectN_succ]
    have he : ∀ z, C.P w z * (C.expectN k f z + a * C.expectN k g z + b) =
        C.P w z * C.expectN k f z + a * (C.P w z * C.expectN k g z) + C.P w z * b := fun z => by
      ring
    simp_rw [FinChain.expect_apply, ih, he, sum_add_distrib, ← mul_sum, ← sum_mul, C.row_sum,
      one_mul]

theorem finChain_expectN_affine {S : Type*} [Fintype S] [DecidableEq S] (C : FinChain S) (k : ℕ)
    (a b : ℝ) (g : S → ℝ) (w : S) :
    C.expectN k (fun z => a * g z + b) w = a * C.expectN k g w + b := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [FinChain.expectN_succ, FinChain.expectN_succ]
    have he : ∀ z, C.P w z * (a * C.expectN k g z + b) =
        a * (C.P w z * C.expectN k g z) + C.P w z * b := fun z => by ring
    simp_rw [FinChain.expect_apply, ih, he, sum_add_distrib, ← mul_sum, ← sum_mul, C.row_sum,
      one_mul]

theorem infMoranChain_expectN_secondLoad_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (m : ℕ) (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :
    let τ : ℝ := (infMoranN α lam n : ℝ) ^ 2
    let M1 : ℝ := meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v)
    let M2 : ℝ := secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) v)
    (infMoranChain hα hlam n).expectN m
        (fun v' => secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) v')) v ≤
      M2 + (2 * lam * M1 + lam) * ((m : ℝ) / τ) + lam ^ 2 * ((m : ℝ) / τ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only at ih ⊢
    let τ : ℝ := (infMoranN α lam n : ℝ) ^ 2
    have hτ : 0 < τ := sq_pos_of_pos (Nat.cast_pos.mpr (infMoranN_pos α lam n))
    rw [finChain_expectN_succ_right]
    have h1 := finChain_expectN_mono (infMoranChain hα hlam n) m
      (f := (infMoranChain hα hlam n).expect
        (fun v' => secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) v')))
      (g := fun z => secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) z) +
        (2 * lam / τ) * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) z) + lam / τ)
      (fun z => by
        have h := infMoranChain_secondLoad_drift_le hα hlam n z
        have heq : (2 * lam * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) z) + lam) / τ =
            (2 * lam / τ) * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) z) + lam / τ := by
          ring
        linarith) v
    rw [finChain_expectN_add_mul_add_const] at h1
    have hM1 := infMoranChain_expectN_meanLoad_le hα hlam n m v
    have h2 : (2 * lam / τ) * (infMoranChain hα hlam n).expectN m
        (fun z => meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) z)) v ≤
        (2 * lam / τ) * (meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) +
          lam * (m : ℝ) / τ) :=
      mul_le_mul_of_nonneg_left hM1 (by positivity)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hsq : 0 ≤ lam ^ 2 / τ ^ 2 := by positivity
    rw [hcast]
    nlinarith [show lam ^ 2 * (((m : ℝ) + 1) / τ) ^ 2 =
      lam ^ 2 * ((m : ℝ) / τ) ^ 2 + 2 * lam ^ 2 * (m : ℝ) / τ ^ 2 + lam ^ 2 / τ ^ 2 by ring,
      show (2 * lam / τ) * (lam * (m : ℝ) / τ) = 2 * lam ^ 2 * (m : ℝ) / τ ^ 2 by ring,
      show (2 * lam * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) + lam) *
        (((m : ℝ) + 1) / τ) =
        (2 * lam * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) + lam) *
          ((m : ℝ) / τ) +
        (2 * lam / τ) * meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) +
        lam / τ by ring]

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem infiniteSimplex_exists_embedFreq_tendsto {α lam : ℝ} {x0 : ℕ → ℝ}
    (hx0 : x0 ∈ infiniteSimplex) (h2 : FiniteSecondLoad x0) :
    ∃ z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1),
      Tendsto (fun n => embedFreq (infMoranK n) (infMoranN α lam n) (z n)) atTop (𝓝 x0) ∧
      (∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0) ∧
      (∀ n, secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ secondLoad x0) := by
  classical
  have h1 := h2.finiteFirstLoad hx0
  let f (n : ℕ) (k : Fin (infMoranK n + 1)) : ℕ :=
    ⌊(infMoranN α lam n : ℝ) * x0 k.val⌋₊
  have hfloorSum (n : ℕ) : ∑ k, f n k ≤ infMoranN α lam n := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc ((∑ k, f n k : ℕ) : ℝ) = ∑ k, (f n k : ℝ) := by simp
      _ ≤ ∑ k, (infMoranN α lam n : ℝ) * x0 k.val :=
        sum_le_sum fun k _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx0.1 _))
      _ = (infMoranN α lam n : ℝ) * ∑ k ∈ range (infMoranK n + 1), x0 k := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range x0 (infMoranK n + 1)]
      _ ≤ (infMoranN α lam n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (infiniteSimplex_sum_range_le_one hx0 _) (Nat.cast_nonneg _)
      _ = (infMoranN α lam n : ℝ) := mul_one _
  let rest (n : ℕ) : ℕ := ∑ k ∈ univ.erase (0 : Fin (infMoranK n + 1)), f n k
  have hrest (n : ℕ) : rest n ≤ infMoranN α lam n := by
    have he := sum_erase_add (s := (univ : Finset (Fin (infMoranK n + 1))))
      (f := f n) (Finset.mem_univ 0)
    have hf := hfloorSum n
    dsimp [rest]
    omega
  let cnt (n : ℕ) (k : Fin (infMoranK n + 1)) : ℕ :=
    if k = 0 then infMoranN α lam n - rest n else f n k
  have hcnt (n : ℕ) : ∑ k, cnt n k = infMoranN α lam n := by
    rw [← sum_erase_add (s := (univ : Finset (Fin (infMoranK n + 1))))
      (f := cnt n) (Finset.mem_univ 0)]
    have he : ∑ k ∈ univ.erase (0 : Fin (infMoranK n + 1)), cnt n k = rest n :=
      sum_congr rfl fun k hk => by simp only [cnt, ne_of_mem_erase hk, ite_false]
    rw [he]
    simp only [cnt, ite_true]
    have := hrest n
    omega
  let e (n : ℕ) : Fin (infMoranN α lam n) ≃ (k : Fin (infMoranK n + 1)) × Fin (cnt n k) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sigma, hcnt])
  let z (n : ℕ) (i : Fin (infMoranN α lam n)) : Fin (infMoranK n + 1) := (e n i).1
  have hfreq (n : ℕ) (k : Fin (infMoranK n + 1)) :
      finLoadFreq (infMoranK n) (infMoranN α lam n) (z n) k =
        (cnt n k : ℝ) / (infMoranN α lam n : ℝ) := by
    rw [finLoadFreq_eq_sum]
    have hs : (∑ i : Fin (infMoranN α lam n), if z n i = k then (1 : ℝ) else 0) = cnt n k := by
      change (∑ i : Fin (infMoranN α lam n), if (e n i).1 = k then (1 : ℝ) else 0) = _
      rw [(e n).sum_comp (fun a => if a.1 = k then (1 : ℝ) else 0), Fintype.sum_sigma]
      have hinner : ∀ a : Fin (infMoranK n + 1),
          (∑ _b : Fin (cnt n a), if a = k then (1 : ℝ) else 0) =
            if a = k then (cnt n a : ℝ) else 0 := fun a => by
        by_cases ha : a = k <;> simp [ha]
      simp only [hinner, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hs]
    ring
  have hle_pos (n : ℕ) (k : ℕ) (hk : 1 ≤ k) :
      embedFreq (infMoranK n) (infMoranN α lam n) (z n) k ≤ x0 k := by
    dsimp only [embedFreq]
    split_ifs with hlt
    · rw [hfreq n ⟨k, hlt⟩]
      have hne : (⟨k, hlt⟩ : Fin (infMoranK n + 1)) ≠ 0 := by
        intro h0
        have := congrArg Fin.val h0
        dsimp only [Fin.val_zero] at this
        omega
      simp only [cnt, hne, ite_false]
      have hNpos : (0 : ℝ) < (infMoranN α lam n : ℝ) :=
        Nat.cast_pos.mpr (infMoranN_pos α lam n)
      rw [div_le_iff₀ hNpos, mul_comm]
      exact Nat.floor_le (mul_nonneg hNpos.le (hx0.1 k))
    · exact hx0.1 k
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro k
    have hNt : Tendsto (fun n => (infMoranN α lam n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      unfold infMoranN infMoranK
      have hc : n ≤ (n + 1 + 1) ^ 3 := by
        have h1 : n ≤ (n + 2) * ((n + 2) * (n + 2)) := by nlinarith
        simpa [pow_three, Nat.add_assoc] using h1
      exact_mod_cast (by omega : n ≤ ⌈α * ((n + 1 : ℕ) : ℝ) + lam⌉₊ + (n + 1 + 1) ^ 3 + 2)
    have hKdivN : Tendsto (fun n => ((infMoranK n : ℕ) : ℝ) / (infMoranN α lam n : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      have hNpos : (0 : ℝ) < (infMoranN α lam n : ℝ) :=
        Nat.cast_pos.mpr (infMoranN_pos α lam n)
      have hKpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hge : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (infMoranN α lam n : ℝ) := by
        unfold infMoranN infMoranK
        have h1 : (n + 1) ^ 2 ≤ (n + 1 + 1) ^ 3 := by
          have hsq : (n + 1) * (n + 1) ≤ (n + 2) * ((n + 2) * (n + 2)) := by nlinarith
          simpa [sq, pow_three, Nat.add_assoc] using hsq
        exact_mod_cast (by omega : (n + 1) ^ 2 ≤
          ⌈α * ((n + 1 : ℕ) : ℝ) + lam⌉₊ + (n + 1 + 1) ^ 3 + 2)
      dsimp only [Function.comp_apply, infMoranK]
      rw [div_le_div_iff₀ hNpos hKpos]
      nlinarith
    cases k with
    | zero =>
      have h0eq (n : ℕ) : embedFreq (infMoranK n) (infMoranN α lam n) (z n) 0 =
          1 - ∑ j ∈ range (infMoranK n),
            embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1) := by
        have hs := sum_finLoadFreq (infMoranN_pos α lam n) (z n)
        rw [Fin.sum_univ_succ] at hs
        have hhead : embedFreq (infMoranK n) (infMoranN α lam n) (z n) 0 =
            finLoadFreq (infMoranK n) (infMoranN α lam n) (z n) 0 := by
          simp only [embedFreq, Nat.zero_lt_succ, ↓reduceDIte]; rfl
        have htail : ∑ j ∈ range (infMoranK n),
            embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1) =
            ∑ j : Fin (infMoranK n),
              finLoadFreq (infMoranK n) (infMoranN α lam n) (z n) j.succ := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun j => embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1)) (infMoranK n)]
          refine sum_congr rfl fun j _ => ?_
          simp only [embedFreq, show j.val + 1 < infMoranK n + 1 by omega, ↓reduceDIte]
          rfl
        linarith
      have h0x : x0 0 = 1 - ∑' j : ℕ, x0 (j + 1) := by
        have h := (hasSum_nat_add_iff' (f := x0) 1).mpr hx0.2
        rw [Finset.sum_range_one] at h
        linarith [h.tsum_eq]
      have htail_x : Tendsto (fun n => ∑ j ∈ range (infMoranK n), x0 (j + 1)) atTop
          (𝓝 (∑' j : ℕ, x0 (j + 1))) := by
        have h := (hasSum_nat_add_iff' (f := x0) 1).mpr hx0.2
        have ht := h.tendsto_sum_nat
        rw [h.tsum_eq]
        exact ht.comp (tendsto_add_atTop_nat 1)
      have hdiff : Tendsto (fun n =>
          (∑ j ∈ range (infMoranK n), x0 (j + 1)) -
            ∑ j ∈ range (infMoranK n),
              embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => ?_) (fun n => ?_) hKdivN
        · rw [← sum_sub_distrib]
          exact sum_nonneg fun j _ => sub_nonneg.mpr (hle_pos n (j + 1) (Nat.succ_pos j))
        · rw [← sum_sub_distrib]
          have hterm : ∀ j ∈ range (infMoranK n),
              x0 (j + 1) - embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1) ≤
                1 / (infMoranN α lam n : ℝ) := by
            intro j hj
            have hlt : j + 1 < infMoranK n + 1 := by have := Finset.mem_range.mp hj; omega
            have hNpos : (0 : ℝ) < (infMoranN α lam n : ℝ) :=
              Nat.cast_pos.mpr (infMoranN_pos α lam n)
            have heq : embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1) =
                (f n ⟨j + 1, hlt⟩ : ℝ) / (infMoranN α lam n : ℝ) := by
              simp only [embedFreq, hlt, ↓reduceDIte, hfreq]
              have hne : (⟨j + 1, hlt⟩ : Fin (infMoranK n + 1)) ≠ 0 := by
                intro h0; have := congrArg Fin.val h0; simp at this
              simp only [cnt, hne, ite_false]
            rw [heq]
            have hhi := Nat.lt_floor_add_one ((infMoranN α lam n : ℝ) * x0 (j + 1))
            dsimp only [f]
            rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
            linarith
          calc ∑ j ∈ range (infMoranK n),
                (x0 (j + 1) - embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1))
              ≤ ∑ _j ∈ range (infMoranK n), (1 / (infMoranN α lam n : ℝ)) :=
                sum_le_sum hterm
            _ = ((infMoranK n : ℕ) : ℝ) / (infMoranN α lam n : ℝ) := by
                rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
      have htail_z : Tendsto (fun n => ∑ j ∈ range (infMoranK n),
          embedFreq (infMoranK n) (infMoranN α lam n) (z n) (j + 1)) atTop
          (𝓝 (∑' j : ℕ, x0 (j + 1))) := by
        simpa only [sub_sub_cancel, sub_zero] using htail_x.sub hdiff
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub htail_z
      simpa only [← h0eq, ← h0x] using this
    | succ m =>
      have hev : ∀ᶠ n : ℕ in atTop,
          |embedFreq (infMoranK n) (infMoranN α lam n) (z n) (m + 1) - x0 (m + 1)| ≤
            1 / (infMoranN α lam n : ℝ) := by
        filter_upwards [eventually_ge_atTop (m + 1)] with n hn
        have hlt : m + 1 < infMoranK n + 1 := by unfold infMoranK; omega
        have hNpos : (0 : ℝ) < (infMoranN α lam n : ℝ) :=
          Nat.cast_pos.mpr (infMoranN_pos α lam n)
        have hle := hle_pos n (m + 1) (Nat.succ_pos m)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have heq : embedFreq (infMoranK n) (infMoranN α lam n) (z n) (m + 1) =
            (f n ⟨m + 1, hlt⟩ : ℝ) / (infMoranN α lam n : ℝ) := by
          simp only [embedFreq, hlt, ↓reduceDIte, hfreq]
          have hne : (⟨m + 1, hlt⟩ : Fin (infMoranK n + 1)) ≠ 0 := by
            intro h0; have := congrArg Fin.val h0; simp at this
          simp only [cnt, hne, ite_false]
        rw [heq]
        have hhi := Nat.lt_floor_add_one ((infMoranN α lam n : ℝ) * x0 (m + 1))
        dsimp only [f]
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
        linarith
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun n => 1 / (infMoranN α lam n : ℝ))
        (Eventually.of_forall fun _ => norm_nonneg _)
        (hev.mono fun n hn => by rw [Real.norm_eq_abs]; exact hn) ?_
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hNt
  · intro n
    rw [meanLoad, meanLoad]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ h1
    · cases k with
      | zero => simp
      | succ m =>
        exact mul_le_mul_of_nonneg_left (hle_pos n (m + 1) (Nat.succ_pos m)) (Nat.cast_nonneg _)
    · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg k)
          ((embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (z n)).1 k))
        (fun k => ?_) h1
      cases k with
      | zero => simp
      | succ m =>
        exact mul_le_mul_of_nonneg_left (hle_pos n (m + 1) (Nat.succ_pos m)) (Nat.cast_nonneg _)
  · intro n
    rw [secondLoad, secondLoad]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ h2
    · cases k with
      | zero => simp
      | succ m =>
        exact mul_le_mul_of_nonneg_left (hle_pos n (m + 1) (Nat.succ_pos m)) (sq_nonneg _)
    · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg (k : ℝ))
          ((embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (z n)).1 k))
        (fun k => ?_) h2
      cases k with
      | zero => simp
      | succ m =>
        exact mul_le_mul_of_nonneg_left (hle_pos n (m + 1) (Nat.succ_pos m)) (sq_nonneg _)

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def frozenInfMoranChain {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (R : ℝ) (n : ℕ) :
    FinChain (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) where
  P v v' :=
    if meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) ≤ R then
      (infMoranChain hα hlam n).P v v'
    else if v' = v then 1 else 0
  nonneg v v' := by
    split_ifs
    · exact (infMoranChain hα hlam n).nonneg v v'
    · exact zero_le_one
    · exact le_rfl
  row_sum v := by
    by_cases h : meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) ≤ R
    · simp only [h, ↓reduceIte]
      exact (infMoranChain hα hlam n).row_sum v
    · simp only [h, ↓reduceIte, sum_ite_eq', Finset.mem_univ]

theorem measurable_infVecPath {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (Y : S → ℕ → ℝ) (τ : ℝ) :
    Measurable fun ω : ℕ → S => vecPath τ fun m => Y (ω m) := by
  let Φ : (ℕ → C(ℝ≥0, ℝ)) → C(ℝ≥0, ℕ → ℝ) := fun w => ContinuousMap.pi w
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun k => continuous_eval.comp
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)
  have hcomp : (fun ω : ℕ → S => vecPath τ fun m => Y (ω m)) =
      Φ ∘ fun ω k => rescaledPath τ fun m => Y (ω m) k := by
    ext ω t k
    rfl
  rw [hcomp]
  exact hΦ.measurable.comp (measurable_pi_iff.mpr fun k =>
    measurable_rescaledPath (fun s => Y s k) τ)

theorem infMoranChain_modulusAt_bound {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (_hx0 : x0 ∈ infiniteSimplex)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM : ∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0)
    (k j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d > 0, ∀ n : ℕ,
      (infMoranChain hα hlam n).pathLaw (z n)
        {ω | ¬ ModulusAt j d (rescaledPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
          embedFreq (infMoranK n) (infMoranN α lam n) (ω m) k)} ≤
        ENNReal.ofReal ρ := by
  classical
  let τ : ℕ → ℝ := fun n => (infMoranN α lam n : ℝ) ^ 2
  let Y : ∀ n, (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
    fun n v => embedFreq (infMoranK n) (infMoranN α lam n) v
  let R : ℝ := max 1 (2 * (meanLoad x0 + lam * ((j : ℝ) + 2)) / ρ)
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hRtail : (meanLoad x0 + lam * ((j : ℝ) + 2)) / R ≤ ρ / 2 := by
    have h1 : 2 * (meanLoad x0 + lam * ((j : ℝ) + 2)) / ρ ≤ R := le_max_right _ _
    have h2 : 2 * (meanLoad x0 + lam * ((j : ℝ) + 2)) ≤ R * ρ := (div_le_iff₀ hρ).mp h1
    rw [div_le_iff₀ hRpos]
    linarith
  let CF := fun n => frozenInfMoranChain hα hlam R n
  have hτ : Tendsto τ atTop atTop := by
    have hNt : Tendsto (fun n => (infMoranN α lam n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      unfold infMoranN infMoranK
      have hc : n ≤ (n + 1 + 1) ^ 3 := by
        have h1 : n ≤ (n + 2) * ((n + 2) * (n + 2)) := by nlinarith
        simpa [pow_three, Nat.add_assoc] using h1
      exact_mod_cast (by omega : n ≤ ⌈α * ((n + 1 : ℕ) : ℝ) + lam⌉₊ + (n + 1 + 1) ^ 3 + 2)
    exact (tendsto_pow_atTop two_ne_zero).comp hNt
  have hy01 : ∀ n v, Y n v k ∈ Icc (0 : ℝ) 1 := fun n v =>
    infiniteSimplex_subset_cube (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) v)
      k (Set.mem_univ k)
  let c : ℝ := max (α * (R + (k : ℝ)) + 2 * lam) 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hβ : ∀ᶠ n in atTop, ∀ v, |(CF n).expect (fun w => Y n w k) v - Y n v k| ≤ c / τ n := by
    refine Eventually.of_forall fun n v => ?_
    by_cases hR : meanLoad (Y n v) ≤ R
    · have hex : (CF n).expect (fun w => Y n w k) v =
          (infMoranChain hα hlam n).expect (fun w => Y n w k) v := by
        have hR' : meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) ≤ R := hR
        simp only [FinChain.expect_apply, CF, frozenInfMoranChain, hR', ↓reduceIte]
      rw [hex]
      by_cases hk : k < infMoranK n + 1
      · have heq : (fun w => Y n w k) =
            fun w => finLoadFreq (infMoranK n) (infMoranN α lam n) w ⟨k, hk⟩ := by
          ext w; simp only [Y, embedFreq, hk, ↓reduceDIte]
        have hv_eq : Y n v k = finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ := by
          simp only [Y, embedFreq, hk, ↓reduceDIte]
        rw [heq, hv_eq, infMoranChain_coord_expect hα hlam n v ⟨k, hk⟩,
          abs_div, abs_of_nonneg (sq_nonneg (infMoranN α lam n : ℝ))]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hdrift : |finDrift (infMoranK n) α lam
            (finLoadFreq (infMoranK n) (infMoranN α lam n) v) ⟨k, hk⟩| ≤
            α * (R + (k : ℝ)) + 2 * lam := by
          unfold finDrift
          have hx := embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) v
          have hxk0 : 0 ≤ finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ :=
            finLoadFreq_nonneg _ _ v _
          have hxk1 : finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ ≤ 1 := by
            have := infiniteSimplex_le_one hx k
            simpa only [embedFreq, hk, ↓reduceDIte] using this
          have hm0 : 0 ≤ ∑ j : Fin (infMoranK n + 1),
              (j.val : ℝ) * finLoadFreq (infMoranK n) (infMoranN α lam n) v j := by
            rw [← meanLoad_embedFreq]; exact meanLoad_nonneg hx.1
          have hmR : ∑ j : Fin (infMoranK n + 1),
              (j.val : ℝ) * finLoadFreq (infMoranK n) (infMoranN α lam n) v j ≤ R := by
            rw [← meanLoad_embedFreq]; exact hR
          have hsel : |α * ((∑ j, (j.val : ℝ) *
              finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)) *
              finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩| ≤ α * (R + (k : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hxk0]
            have hab : |(∑ j, (j.val : ℝ) *
                finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)| ≤ R + (k : ℝ) := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
            calc α * |(∑ j, (j.val : ℝ) *
                    finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)| *
                    finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩
                ≤ α * (R + (k : ℝ)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hab hα) hxk1 hxk0 (by positivity)
              _ = α * (R + (k : ℝ)) := mul_one _
          have hin : |if h : 0 < k then
              lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k - 1, by omega⟩ else 0| ≤
              lam := by
            split_ifs with h0
            · rw [abs_of_nonneg (mul_nonneg hlam (finLoadFreq_nonneg _ _ v _))]
              have hle1 :
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k - 1, by omega⟩ ≤ 1 := by
                have := infiniteSimplex_le_one hx (k - 1)
                simpa only [embedFreq, show k - 1 < infMoranK n + 1 by omega, ↓reduceDIte] using
                  this
              exact (mul_le_mul_of_nonneg_left hle1 hlam).trans_eq (mul_one lam)
            · simpa only [abs_zero] using hlam
          have hout : |if k < infMoranK n then
              lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ else 0| ≤ lam := by
            split_ifs
            · rw [abs_of_nonneg (mul_nonneg hlam hxk0)]
              exact (mul_le_mul_of_nonneg_left hxk1 hlam).trans_eq (mul_one lam)
            · simpa only [abs_zero] using hlam
          calc |α * ((∑ j, (j.val : ℝ) *
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)) *
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ +
                (if h : 0 < k then
                  lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k - 1, by omega⟩ else 0) -
                (if k < infMoranK n then
                  lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ else 0)|
              ≤ |α * ((∑ j, (j.val : ℝ) *
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)) *
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ +
                (if h : 0 < k then
                  lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k - 1, by omega⟩ else 0)| +
                |if k < infMoranK n then
                  lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ else 0| :=
                abs_sub _ _
            _ ≤ |α * ((∑ j, (j.val : ℝ) *
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)) *
                  finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩| +
                |if h : 0 < k then
                  lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k - 1, by omega⟩ else 0| +
                |if k < infMoranK n then
                  lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩ else 0| := by
                linarith [abs_add_le
                  (α * ((∑ j, (j.val : ℝ) *
                    finLoadFreq (infMoranK n) (infMoranN α lam n) v j) - (k : ℝ)) *
                    finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k, hk⟩)
                  (if h : 0 < k then
                    lam * finLoadFreq (infMoranK n) (infMoranN α lam n) v ⟨k - 1, by omega⟩ else 0)]
            _ ≤ α * (R + (k : ℝ)) + 2 * lam := by linarith
        exact hdrift.trans (le_max_left _ _)
      · have hzero : ∀ w, Y n w k = 0 := fun w => by simp only [Y, embedFreq, hk, ↓reduceDIte]
        simp only [FinChain.expect_apply, hzero, mul_zero, sum_const_zero, sub_zero, abs_zero]
        exact div_nonneg (by positivity) (sq_nonneg _)
    · have hex : (CF n).expect (fun w => Y n w k) v = Y n v k := by
        dsimp only [Y] at hR
        simp only [FinChain.expect_apply, CF, frozenInfMoranChain, hR, ↓reduceIte,
          ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ]
      rw [hex, sub_self, abs_zero]
      exact div_nonneg (by positivity) (sq_nonneg _)
  have hstepF : ∀ n v w, (CF n).P v w ≠ 0 → |Y n w k - Y n v k| ≤ 1 / (infMoranN α lam n : ℝ) := by
    intro n v w hP
    by_cases hR : meanLoad (Y n v) ≤ R
    · have hP' : (infMoranChain hα hlam n).P v w ≠ 0 := by
        dsimp only [Y] at hR
        simpa only [CF, frozenInfMoranChain, hR, ↓reduceIte] using hP
      exact infMoranChain_step hα hlam n hP' k
    · have hw : w = v := by
        by_contra hne
        dsimp only [Y] at hR
        exact hP (by simp only [CF, frozenInfMoranChain, hR, ↓reduceIte, hne])
      subst hw
      simp only [sub_self, abs_zero]
      positivity
  have hSecond : ∀ᶠ n in atTop, ∀ v,
      (CF n).expect (fun w => (Y n w k - Y n v k) ^ 2) v ≤ c / τ n := by
    refine Eventually.of_forall fun n v => ?_
    refine (expect_pow_le_of_step (CF n) (fun w => Y n w k) v (hstepF n v) 2).trans ?_
    change (1 / (infMoranN α lam n : ℝ)) ^ 2 ≤ c / (infMoranN α lam n : ℝ) ^ 2
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right hc1 (sq_nonneg _)
  let e : ℕ → ℝ := fun n => (τ n)⁻¹
  have he : Tendsto e atTop (𝓝 0) := hτ.inv_tendsto_atTop
  have hFourth : ∀ᶠ n in atTop, ∀ v,
      (CF n).expect (fun w => (Y n w k - Y n v k) ^ 4) v ≤ e n / τ n := by
    refine Eventually.of_forall fun n v => ?_
    refine (expect_pow_le_of_step (CF n) (fun w => Y n w k) v (hstepF n v) 4).trans (le_of_eq ?_)
    dsimp only [e, τ]
    simp only [div_eq_mul_inv]
    ring
  obtain ⟨d, hd, hCF⟩ := Diffusion.exists_modulusAt_of_drift CF (fun n v => Y n v k) τ hy01 hτ c e
    hβ hSecond hFourth he j (half_pos hρ)
  refine ⟨d, hd, fun n => ?_⟩
  let M : ℕ := ⌈τ n * ((j : ℝ) + 1)⌉₊ + 1
  let Q : (Fin (M + 1) → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → Prop :=
    fun γ => ¬ ModulusAt j d (rescaledPath (τ n) fun m =>
      if h : m < M + 1 then Y n (γ ⟨m, h⟩) k else 0)
  have hQeq : ∀ ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1),
      ModulusAt j d (rescaledPath (τ n) fun m => Y n (ω m) k) ↔
        ModulusAt j d (rescaledPath (τ n) fun m =>
          if m < M + 1 then Y n (ω m) k else 0) := by
    intro ω
    have heq_t : ∀ t : ℝ≥0, (t : ℝ) ≤ (j : ℝ) + 1 →
        rescaledPath (τ n) (fun m => Y n (ω m) k) t =
          rescaledPath (τ n) (fun m => if m < M + 1 then Y n (ω m) k else 0) t := by
      intro t ht
      rw [rescaledPath_apply, rescaledPath_apply]
      have hu : 0 ≤ τ n * (t : ℝ) := mul_nonneg (sq_nonneg _) t.coe_nonneg
      rw [interpolate_eq_floor _ hu, interpolate_eq_floor _ hu]
      have hfl : ⌊τ n * (t : ℝ)⌋₊ + 1 < M + 1 := by
        have h1 : (⌊τ n * (t : ℝ)⌋₊ : ℝ) ≤ τ n * (t : ℝ) := Nat.floor_le hu
        have h2 : τ n * (t : ℝ) ≤ τ n * ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ht (sq_nonneg _)
        have h3 : τ n * ((j : ℝ) + 1) ≤ (⌈τ n * ((j : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have h4 : ⌊τ n * (t : ℝ)⌋₊ ≤ ⌈τ n * ((j : ℝ) + 1)⌉₊ := by
          exact_mod_cast (h1.trans (h2.trans h3))
        dsimp only [M]; omega
      simp only [show ⌊τ n * (t : ℝ)⌋₊ < M + 1 by omega, hfl, ↓reduceIte]
    constructor
    · intro h s t hs ht hst
      rw [← heq_t s hs, ← heq_t t ht]
      exact h s t hs ht hst
    · intro h s t hs ht hst
      rw [heq_t s hs, heq_t t ht]
      exact h s t hs ht hst
  let A : Set (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) := {v | meanLoad (Y n v) ≤ R}
  let Bad : Set (ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :=
    {ω | ¬ ModulusAt j d (rescaledPath (τ n) fun m => Y n (ω m) k)}
  let Good : Set (ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :=
    {ω | ∀ l : Fin M, ω l.val ∈ A}
  have hBadGood : Bad ∩ Good =
      {ω | Q (fun l : Fin (M + 1) => ω l.val) ∧ ∀ l : Fin M, ω l.val ∈ A} := by
    ext ω
    simp only [Bad, Good, Q, mem_inter_iff, mem_ofPred_eq, hQeq ω]
    rfl
  have hagree : ∀ v ∈ A, ∀ w, (infMoranChain hα hlam n).P v w = (CF n).P v w := fun v hv w => by
    have hv' : meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) ≤ R := hv
    simp only [CF, frozenInfMoranChain, hv', ↓reduceIte]
  have hcouple : (infMoranChain hα hlam n).pathLaw (z n) (Bad ∩ Good) =
      (CF n).pathLaw (z n) (Bad ∩ Good) := by
    rw [hBadGood]
    exact finChain_measure_inter_eq_of_agree (infMoranChain hα hlam n) (CF n) hagree M Q (z n)
  have hsub : Bad ⊆ (Bad ∩ Good) ∪ {ω | ∃ l ≤ M, R < meanLoad (Y n (ω l))} := by
    intro ω hω
    by_cases hg : ω ∈ Good
    · exact Or.inl ⟨hω, hg⟩
    · refine Or.inr ?_
      simp only [Good, A, mem_ofPred_eq, not_forall, not_le] at hg
      obtain ⟨l, hl⟩ := hg
      exact ⟨l.val, l.is_lt.le, hl⟩
  have hville : (infMoranChain hα hlam n).pathLaw (z n)
      {ω | ∃ l ≤ M, R < meanLoad (Y n (ω l))} ≤ ENNReal.ofReal (ρ / 2) := by
    have hv := finChain_measureReal_exists_gt_le (infMoranChain hα hlam n)
      (V := fun v => meanLoad (Y n v))
      (fun v => meanLoad_nonneg (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) v).1)
      (div_nonneg hlam (sq_nonneg _)) hRpos
      (fun v => infMoranChain_meanLoad_drift_le hα hlam n v) M (z n)
    have hτ4 : (4 : ℝ) ≤ τ n := by
      have h2 : (2 : ℝ) ≤ (infMoranN α lam n : ℝ) := by exact_mod_cast two_le_infMoranN α lam n
      dsimp only [τ]; nlinarith
    have hMle : (M : ℝ) / τ n ≤ (j : ℝ) + 2 := by
      have hlt : (⌈τ n * ((j : ℝ) + 1)⌉₊ : ℝ) < τ n * ((j : ℝ) + 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ (by linarith)]
      have hMcast : (M : ℝ) = (⌈τ n * ((j : ℝ) + 1)⌉₊ : ℝ) + 1 := by dsimp [M]; push_cast; ring
      nlinarith
    have hbound : (meanLoad (Y n (z n)) + (M : ℝ) * (lam / τ n)) / R ≤ ρ / 2 := by
      have h1 : meanLoad (Y n (z n)) + (M : ℝ) * (lam / τ n) ≤
          meanLoad x0 + lam * ((j : ℝ) + 2) := by
        have hmul : (M : ℝ) * (lam / τ n) = lam * ((M : ℝ) / τ n) := by ring
        rw [hmul]
        nlinarith [hzM n]
      exact (div_le_div_of_nonneg_right h1 hRpos.le).trans hRtail
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def]
    exact ENNReal.ofReal_le_ofReal (((le_div_iff₀' hRpos).mpr hv).trans hbound)
  calc (infMoranChain hα hlam n).pathLaw (z n) Bad
      ≤ (infMoranChain hα hlam n).pathLaw (z n) (Bad ∩ Good) +
          (infMoranChain hα hlam n).pathLaw (z n) {ω | ∃ l ≤ M, R < meanLoad (Y n (ω l))} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = (CF n).pathLaw (z n) (Bad ∩ Good) +
          (infMoranChain hα hlam n).pathLaw (z n) {ω | ∃ l ≤ M, R < meanLoad (Y n (ω l))} := by
        rw [hcouple]
    _ ≤ (CF n).pathLaw (z n) Bad + ENNReal.ofReal (ρ / 2) :=
        add_le_add (measure_mono inter_subset_left) hville
    _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := add_le_add (hCF n (z n)) le_rfl
    _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add (half_pos hρ).le (half_pos hρ).le, add_halves]

theorem infMoranChain_isTight {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM : ∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0) :
    let μ : ℕ → Measure C(ℝ≥0, ℕ → ℝ) := fun n =>
      ((infMoranChain hα hlam n).pathLaw (z n)).map fun ω =>
        vecPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
          embedFreq (infMoranK n) (infMoranN α lam n) (ω m)
    IsTightMeasureSet (range μ) := by
  intro μ
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have hcoord : ∀ k : ℕ, ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ ∀ n : ℕ,
      (infMoranChain hα hlam n).pathLaw (z n)
        {ω | ¬ UnitModulus δ (rescaledPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
          embedFreq (infMoranK n) (infMoranN α lam n) (ω m) k)} ≤ (η k : ℝ≥0∞) := by
    intro k
    have hηne : (η k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hη k).ne'
    obtain ⟨ρ, hρ, hρη⟩ := ENNReal.exists_pos_sum_of_countable hηne ℕ
    have hj := fun j => infMoranChain_modulusAt_bound hα hlam hx0 z hzM k j (hρ j)
    choose δ hδ hδn using hj
    refine ⟨δ, hδ, fun n => ?_⟩
    have hsub : {ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1) |
          ¬ UnitModulus δ (rescaledPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
            embedFreq (infMoranK n) (infMoranN α lam n) (ω m) k)} ⊆
        ⋃ j, {ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1) |
          ¬ ModulusAt j (δ j) (rescaledPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
            embedFreq (infMoranK n) (infMoranN α lam n) (ω m) k)} := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_iUnion]
      by_contra h
      push Not at h
      exact hω ⟨fun t => rescaledPath_mem_Icc (fun m =>
        infiniteSimplex_subset_cube
          (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω m)) k
          (Set.mem_univ k)) _ t, h⟩
    calc (infMoranChain hα hlam n).pathLaw (z n) _
        ≤ ∑' j, (infMoranChain hα hlam n).pathLaw (z n) _ :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' j, (ρ j : ℝ≥0∞) :=
          ENNReal.tsum_le_tsum fun j =>
            (hδn j n).trans (le_of_eq ENNReal.ofReal_coe_nnreal)
      _ ≤ (η k : ℝ≥0∞) := hρη.le
  choose δ hδ hδn using hcoord
  let Φ : (ℕ → C(ℝ≥0, ℝ)) → C(ℝ≥0, ℕ → ℝ) := fun w => ContinuousMap.pi w
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun k => continuous_eval.comp
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)
  let Kc : Set C(ℝ≥0, ℕ → ℝ) := Φ '' Set.pi univ fun k => unitModulusSet (δ k)
  have hKc : IsCompact Kc :=
    (isCompact_univ_pi fun k => isCompact_unitModulusSet (hδ k)).image hΦ
  refine ⟨Kc, hKc, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (measurable_infVecPath _ _) hKc.isClosed.measurableSet.compl]
  have hsub : (fun ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1) =>
        vecPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
          embedFreq (infMoranK n) (infMoranN α lam n) (ω m)) ⁻¹' Kcᶜ ⊆
      ⋃ k : ℕ, {ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1) |
        ¬ UnitModulus (δ k) (rescaledPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
          embedFreq (infMoranK n) (infMoranN α lam n) (ω m) k)} := by
    intro ω hω
    by_contra hc
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hc
    exact hω ⟨fun k => rescaledPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
      embedFreq (infMoranK n) (infMoranN α lam n) (ω m) k, fun k _ => hc k, rfl⟩
  calc _ ≤ ∑' k : ℕ, (infMoranChain hα hlam n).pathLaw (z n) _ :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' k : ℕ, (η k : ℝ≥0∞) := ENNReal.tsum_le_tsum fun k => hδn k n
    _ ≤ ε := hηε.le

theorem sum_abs_finDrift_le {K N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hN0 : 0 < N)
    (v : Fin N → Fin (K + 1)) :
    ∑ h : Fin (K + 1), |finDrift K α lam (finLoadFreq K N v) h| ≤
      2 * (α * meanLoad (embedFreq K N v) + lam) := by
  let y : Fin (K + 1) → ℝ := finLoadFreq K N v
  have hy0 : ∀ a, 0 ≤ y a := finLoadFreq_nonneg K N v
  have hy1 : ∑ a, y a = 1 := sum_finLoadFreq hN0 v
  have hsel : ∀ h : Fin (K + 1),
      |finDrift K α lam y h| ≤
        α * meanLoad (embedFreq K N v) * y h + α * ((h.val : ℝ) * y h) +
          (if h0 : 0 < h.val then lam * y ⟨h.val - 1, by omega⟩ else 0) +
          (if h.val < K then lam * y h else 0) := by
    intro h
    unfold finDrift
    rw [← meanLoad_embedFreq K N v]
    have h1 : α * (meanLoad (embedFreq K N v) - (h.val : ℝ)) * y h =
        α * meanLoad (embedFreq K N v) * y h - α * ((h.val : ℝ) * y h) := by ring
    rw [h1]
    have ha1 := abs_sub (α * meanLoad (embedFreq K N v) * y h - α * ((h.val : ℝ) * y h) +
      (if h0 : 0 < h.val then lam * y ⟨h.val - 1, by omega⟩ else 0))
      (if h.val < K then lam * y h else 0)
    have ha2 := abs_add_le (α * meanLoad (embedFreq K N v) * y h - α * ((h.val : ℝ) * y h))
      (if h0 : 0 < h.val then lam * y ⟨h.val - 1, by omega⟩ else 0)
    have ha3 := abs_sub (α * meanLoad (embedFreq K N v) * y h) (α * ((h.val : ℝ) * y h))
    have hn1 : 0 ≤ α * meanLoad (embedFreq K N v) * y h :=
      mul_nonneg (mul_nonneg hα (meanLoad_nonneg (embedFreq_mem_infiniteSimplex hN0 v).1)) (hy0 h)
    have hn2 : 0 ≤ α * ((h.val : ℝ) * y h) :=
      mul_nonneg hα (mul_nonneg (Nat.cast_nonneg _) (hy0 h))
    have hn3 : 0 ≤ if h0 : 0 < h.val then lam * y ⟨h.val - 1, by omega⟩ else 0 := by
      split_ifs
      · exact mul_nonneg hlam (hy0 _)
      · exact le_rfl
    have hn4 : 0 ≤ if h.val < K then lam * y h else 0 := by
      split_ifs
      · exact mul_nonneg hlam (hy0 h)
      · exact le_rfl
    rw [abs_of_nonneg hn4] at ha1
    rw [abs_of_nonneg hn3] at ha2
    rw [abs_of_nonneg hn1, abs_of_nonneg hn2] at ha3
    linarith
  refine (sum_le_sum fun h _ => hsel h).trans ?_
  simp_rw [sum_add_distrib, ← mul_sum, hy1, mul_one]
  have hMsum : ∑ h : Fin (K + 1), (h.val : ℝ) * y h = meanLoad (embedFreq K N v) :=
    (meanLoad_embedFreq K N v).symm
  rw [hMsum]
  have hmut1 : (∑ h : Fin (K + 1),
      if h0 : 0 < h.val then lam * y ⟨h.val - 1, by omega⟩ else 0) ≤ lam := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ]
    rw [← mul_sum]
    have hle1 : ∑ i : Fin K, y ⟨i.val, by omega⟩ ≤ 1 := by
      have hcast : ∀ i : Fin K, (⟨i.val, by omega⟩ : Fin (K + 1)) = i.castSucc := fun _ => rfl
      simp_rw [hcast]
      have := Fin.sum_univ_castSucc y
      linarith [hy0 (Fin.last K)]
    exact (mul_le_mul_of_nonneg_left hle1 hlam).trans_eq (mul_one lam)
  have hmut2 : (∑ h : Fin (K + 1), if h.val < K then lam * y h else 0) ≤ lam := by
    calc ∑ h : Fin (K + 1), (if h.val < K then lam * y h else 0)
        ≤ ∑ h : Fin (K + 1), lam * y h := sum_le_sum fun h _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hlam (hy0 h)
      _ = lam := by rw [← mul_sum, hy1, mul_one]
  linarith

theorem infMoranN_tendsto_atTop (α lam : ℝ) :
    Tendsto (fun n => (infMoranN α lam n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  unfold infMoranN infMoranK
  have hc : n ≤ (n + 1 + 1) ^ 3 := by
    have h1 : n ≤ (n + 2) * ((n + 2) * (n + 2)) := by nlinarith
    simpa [pow_three, Nat.add_assoc] using h1
  exact_mod_cast (by omega : n ≤ ⌈α * ((n + 1 : ℕ) : ℝ) + lam⌉₊ + (n + 1 + 1) ^ 3 + 2)

noncomputable def optDir {K : ℕ} (g h : Option (Fin (K + 1))) : Fin (K + 1) → ℝ :=
  (match h with | some a => Pi.single a 1 | none => 0) -
    (match g with | some a => Pi.single a 1 | none => 0)

theorem exists_bound_eval_cube_line (K : ℕ) (w : Fin (K + 1) → ℝ)
    (q : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ B : ℝ, ∀ z ∈ cube (Fin (K + 1)) ×ˢ Icc (0 : ℝ) 1,
      |MvPolynomial.eval (z.1 + z.2 • w) q| ≤ B := by
  have hc : Continuous fun z : (Fin (K + 1) → ℝ) × ℝ => MvPolynomial.eval (z.1 + z.2 • w) q :=
    (MvPolynomial.continuous_eval q).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))
  obtain ⟨B, hB⟩ := (isCompact_cube.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun z hz => by simpa only [Real.norm_eq_abs] using hB z hz⟩

theorem exists_pderiv2_cube_bound (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ (a b : Fin (K + 1)), ∀ x ∈ cube (Fin (K + 1)),
      |MvPolynomial.eval x (pderiv a (pderiv b f))| ≤ M2 := by
  let q : Fin (K + 1) × Fin (K + 1) → MvPolynomial (Fin (K + 1)) ℝ := fun p =>
    pderiv p.1 (pderiv p.2 f)
  obtain ⟨M2, hM20, hM2⟩ := exists_nonneg_bound_of_forall (S := cube (Fin (K + 1)))
    (fun p x => MvPolynomial.eval x (q p))
    (fun p => exists_bound_eval_of_isCompact isCompact_cube (q p))
  exact ⟨M2, hM20, fun a b x hx => hM2 (a, b) x hx⟩

theorem exists_optDir_dirDeriv3_bound (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ M3 : ℝ, 0 ≤ M3 ∧ ∀ (g h : Option (Fin (K + 1))),
      ∀ z ∈ cube (Fin (K + 1)) ×ˢ Icc (0 : ℝ) 1,
        |MvPolynomial.eval (z.1 + z.2 • optDir g h)
          (dirDeriv (optDir g h) (dirDeriv (optDir g h) (dirDeriv (optDir g h) f)))| ≤ M3 := by
  let w : Option (Fin (K + 1)) × Option (Fin (K + 1)) → Fin (K + 1) → ℝ := fun p =>
    optDir p.1 p.2
  let q : Option (Fin (K + 1)) × Option (Fin (K + 1)) → MvPolynomial (Fin (K + 1)) ℝ := fun p =>
    dirDeriv (w p) (dirDeriv (w p) (dirDeriv (w p) f))
  obtain ⟨M3, hM30, hM3⟩ := exists_nonneg_bound_of_forall (S := cube (Fin (K + 1)) ×ˢ Icc (0 : ℝ) 1)
    (fun p (z : (Fin (K + 1) → ℝ) × ℝ) => MvPolynomial.eval (z.1 + z.2 • w p) (q p))
    (fun p => exists_bound_eval_cube_line K (w p) (q p))
  exact ⟨M3, hM30, fun g h z hz => hM3 (g, h) z hz⟩

theorem optDir_dirDeriv2_eval {K Kn : ℕ} (f : MvPolynomial (Fin (K + 1)) ℝ)
    (x : Fin (K + 1) → ℝ) (g h : Fin (Kn + 1)) :
    let opt : Fin (Kn + 1) → Option (Fin (K + 1)) := fun a =>
      if ha : a.val < K + 1 then some ⟨a.val, ha⟩ else none
    let E2 : Fin (K + 1) → Fin (K + 1) → ℝ := fun a b =>
      MvPolynomial.eval x (pderiv a (pderiv b f))
    MvPolynomial.eval x
        (dirDeriv (optDir (opt g) (opt h)) (dirDeriv (optDir (opt g) (opt h)) f)) =
      (if hh : h.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨h.val, hh⟩ else 0) -
      (if hh : h.val < K + 1 then
        if hg : g.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨g.val, hg⟩ else 0 else 0) -
      (if hg : g.val < K + 1 then
        if hh : h.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨h.val, hh⟩ else 0 else 0) +
      (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0) := by
  intro opt E2
  dsimp only [dirDeriv, E2]
  simp only [map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
    map_mul, eval_C, optDir, opt, Pi.sub_apply]
  have hsingle (a : Fin (K + 1)) (v : Fin (K + 1) → ℝ) :
      (∑ b : Fin (K + 1), (Pi.single a (1 : ℝ) : Fin (K + 1) → ℝ) b * v b) = v a := by
    simp [Pi.single_apply]
  have h1 (a : Fin (K + 1)) :
      (∑ b : Fin (K + 1), ((match (if hh : h.val < K + 1 then
            some (⟨h.val, hh⟩ : Fin (K + 1)) else none) with
          | some c => (Pi.single c (1 : ℝ) : Fin (K + 1) → ℝ)
          | none => 0) b -
        (match (if hg : g.val < K + 1 then
            some (⟨g.val, hg⟩ : Fin (K + 1)) else none) with
          | some c => (Pi.single c (1 : ℝ) : Fin (K + 1) → ℝ)
          | none => 0) b) * MvPolynomial.eval x (pderiv a (pderiv b f))) =
      (if hh : h.val < K + 1 then E2 a ⟨h.val, hh⟩ else 0) -
        (if hg : g.val < K + 1 then E2 a ⟨g.val, hg⟩ else 0) := by
    simp_rw [sub_mul, sum_sub_distrib]
    congr 1
    · split_ifs with hh
      · exact hsingle ⟨h.val, hh⟩ (fun b => MvPolynomial.eval x (pderiv a (pderiv b f)))
      · simp
    · split_ifs with hg
      · exact hsingle ⟨g.val, hg⟩ (fun b => MvPolynomial.eval x (pderiv a (pderiv b f)))
      · simp
  simp_rw [h1, sub_mul, sum_sub_distrib]
  have hsum_single (u : Fin (Kn + 1)) (v : Fin (K + 1) → ℝ) :
      (∑ a : Fin (K + 1), (match (if hu : u.val < K + 1 then
            some (⟨u.val, hu⟩ : Fin (K + 1)) else none) with
          | some c => (Pi.single c (1 : ℝ) : Fin (K + 1) → ℝ)
          | none => 0) a * v a) =
        if hu : u.val < K + 1 then v ⟨u.val, hu⟩ else 0 := by
    split_ifs with hu
    · exact hsingle ⟨u.val, hu⟩ v
    · simp
  rw [hsum_single h, hsum_single g]
  split_ifs with hh hg <;> ring

theorem infMoran_D2_bounds_and_sum {K Kn : ℕ} (hKn : K < Kn)
    (f : MvPolynomial (Fin (K + 1)) ℝ) (y : Fin (Kn + 1) → ℝ) (hy1 : ∑ a, y a = 1)
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hM2 : ∀ a b : Fin (K + 1),
      |MvPolynomial.eval (fun k : Fin (K + 1) => y ⟨k.val, by omega⟩) (pderiv a (pderiv b f))| ≤
        M2) :
    let x : Fin (K + 1) → ℝ := fun k => y ⟨k.val, by omega⟩
    let opt : Fin (Kn + 1) → Option (Fin (K + 1)) := fun a =>
      if ha : a.val < K + 1 then some ⟨a.val, ha⟩ else none
    let E2 : Fin (K + 1) → Fin (K + 1) → ℝ := fun a b =>
      MvPolynomial.eval x (pderiv a (pderiv b f))
    let D2 : Fin (Kn + 1) → Fin (Kn + 1) → ℝ := fun g h =>
      MvPolynomial.eval x
        (dirDeriv (optDir (opt g) (opt h)) (dirDeriv (optDir (opt g) (opt h)) f))
    (∀ g h : Fin (Kn + 1), |D2 g h| ≤ 4 * M2) ∧
    (∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), y h * D2 g h =
      2 * ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
        x a * ((if a = b then (1 : ℝ) else 0) - x b) * E2 a b) := by
  intro x opt E2 D2
  have hval (g h : Fin (Kn + 1)) : D2 g h =
      (if hh : h.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨h.val, hh⟩ else 0) -
      (if hh : h.val < K + 1 then
        if hg : g.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨g.val, hg⟩ else 0 else 0) -
      (if hg : g.val < K + 1 then
        if hh : h.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨h.val, hh⟩ else 0 else 0) +
      (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0) :=
    optDir_dirDeriv2_eval f x g h
  constructor
  · intro g h
    rw [hval]
    have h4 (a b c d : ℝ) (ha : |a| ≤ M2) (hb : |b| ≤ M2) (hc : |c| ≤ M2) (hd : |d| ≤ M2) :
        |a - b - c + d| ≤ 4 * M2 := by
      have h1 := abs_add_le (a - b - c) d
      have h2 := abs_sub (a - b) c
      have h3 := abs_sub a b
      linarith
    refine h4 _ _ _ _ ?_ ?_ ?_ ?_
    · split_ifs with hh
      · exact hM2 _ _
      · simpa only [abs_zero] using hM20
    · split_ifs with hh hg
      · exact hM2 _ _
      · simpa only [abs_zero] using hM20
      · simpa only [abs_zero] using hM20
    · split_ifs with hg hh
      · exact hM2 _ _
      · simpa only [abs_zero] using hM20
      · simpa only [abs_zero] using hM20
    · split_ifs with hg
      · exact hM2 _ _
      · simpa only [abs_zero] using hM20
  · let emb : Fin (K + 1) → Fin (Kn + 1) := fun k => ⟨k.val, by omega⟩
    have hsum_emb (F : Fin (K + 1) → ℝ) :
        (∑ a : Fin (Kn + 1), y a * (if ha : a.val < K + 1 then F ⟨a.val, ha⟩ else 0)) =
          ∑ a : Fin (K + 1), x a * F a := by
      rw [← sum_subset (subset_univ (univ.image emb))]
      · rw [sum_image fun a _ b _ hab => Fin.ext (by simpa [emb] using congrArg Fin.val hab)]
        refine sum_congr rfl fun a _ => ?_
        simp only [emb, a.is_lt, ↓reduceDIte, Fin.eta, x]
      · intro a _ ha
        have hnot : ¬ a.val < K + 1 := by
          intro hlt
          exact ha (mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [hnot, ↓reduceDIte, mul_zero]
    have hsym : (∑ a : Fin (K + 1), x a * ∑ b : Fin (K + 1), x b * E2 b a) =
        ∑ a : Fin (K + 1), x a * ∑ b : Fin (K + 1), x b * E2 a b := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
    simp_rw [hval]
    have hin (g : Fin (Kn + 1)) :
        (∑ h : Fin (Kn + 1), y h *
          ((if hh : h.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨h.val, hh⟩ else 0) -
          (if hh : h.val < K + 1 then
            if hg : g.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨g.val, hg⟩ else 0 else 0) -
          (if hg : g.val < K + 1 then
            if hh : h.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨h.val, hh⟩ else 0 else 0) +
          (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0))) =
        (∑ a : Fin (K + 1), x a * E2 a a) -
        (if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 b ⟨g.val, hg⟩ else 0) -
        (if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 ⟨g.val, hg⟩ b else 0) +
        (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0) := by
      have e : ∀ h : Fin (Kn + 1),
          y h * ((if hh : h.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨h.val, hh⟩ else 0) -
          (if hh : h.val < K + 1 then
            if hg : g.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨g.val, hg⟩ else 0 else 0) -
          (if hg : g.val < K + 1 then
            if hh : h.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨h.val, hh⟩ else 0 else 0) +
          (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0)) =
          y h * (if hh : h.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨h.val, hh⟩ else 0) -
          y h * (if hh : h.val < K + 1 then
            if hg : g.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨g.val, hg⟩ else 0 else 0) -
          y h * (if hg : g.val < K + 1 then
            if hh : h.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨h.val, hh⟩ else 0 else 0) +
          y h * (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0) := fun h => by ring
      simp_rw [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hy1, one_mul]
      rw [hsum_emb (fun a => E2 a a)]
      have hterm1 : (∑ h : Fin (Kn + 1), y h *
          (if hh : h.val < K + 1 then
            if hg : g.val < K + 1 then E2 ⟨h.val, hh⟩ ⟨g.val, hg⟩ else 0 else 0)) =
          if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 b ⟨g.val, hg⟩ else 0 := by
        by_cases hg : g.val < K + 1
        · simp only [hg, ↓reduceDIte]
          exact hsum_emb (fun b => E2 b ⟨g.val, hg⟩)
        · simp [hg]
      have hterm2 : (∑ h : Fin (Kn + 1), y h *
          (if hg : g.val < K + 1 then
            if hh : h.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨h.val, hh⟩ else 0 else 0)) =
          if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 ⟨g.val, hg⟩ b else 0 := by
        by_cases hg : g.val < K + 1
        · simp only [hg, ↓reduceDIte]
          exact hsum_emb (fun b => E2 ⟨g.val, hg⟩ b)
        · simp [hg]
      rw [hterm1, hterm2]
    simp_rw [hin]
    have e2 : ∀ g : Fin (Kn + 1),
        y g * ((∑ a : Fin (K + 1), x a * E2 a a) -
        (if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 b ⟨g.val, hg⟩ else 0) -
        (if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 ⟨g.val, hg⟩ b else 0) +
        (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0)) =
        y g * (∑ a : Fin (K + 1), x a * E2 a a) -
        y g * (if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 b ⟨g.val, hg⟩ else 0) -
        y g * (if hg : g.val < K + 1 then ∑ b : Fin (K + 1), x b * E2 ⟨g.val, hg⟩ b else 0) +
        y g * (if hg : g.val < K + 1 then E2 ⟨g.val, hg⟩ ⟨g.val, hg⟩ else 0) := fun g => by ring
    simp_rw [e2, sum_add_distrib, sum_sub_distrib, ← sum_mul, hy1, one_mul]
    rw [hsum_emb (fun a => ∑ b, x b * E2 b a), hsum_emb (fun a => ∑ b, x b * E2 a b),
      hsum_emb (fun a => E2 a a), hsym]
    have hrhs : (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
        x a * ((if a = b then (1 : ℝ) else 0) - x b) * E2 a b) =
        (∑ a : Fin (K + 1), x a * E2 a a) -
          ∑ a : Fin (K + 1), x a * ∑ b : Fin (K + 1), x b * E2 a b := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp [mul_sub, sub_mul, mul_sum, mul_assoc, sum_sub_distrib]
    linarith

theorem infMoranChain_generator_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, K < infMoranK n →
      ∀ v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1),
        |(infMoranN α lam n : ℝ) ^ 2 *
            ((infMoranChain hα hlam n).expect
                (fun v' => MvPolynomial.eval
                  (projFin K (embedFreq (infMoranK n) (infMoranN α lam n) v')) f) v -
              MvPolynomial.eval
                (projFin K (embedFreq (infMoranK n) (infMoranN α lam n) v)) f) -
          apInfGenerator α lam f (embedFreq (infMoranK n) (infMoranN α lam n) v)| ≤
          C * (1 + meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v)) /
            (infMoranN α lam n : ℝ) := by
  obtain ⟨M2, hM20, hM2⟩ := exists_pderiv2_cube_bound K f
  obtain ⟨M3, hM30, hM3⟩ := exists_optDir_dirDeriv3_bound K f
  let C0 : ℝ := M3 + 2 * (K + 1 : ℝ) * (α + α * (K : ℝ) + 2 * lam) * (4 * M2)
  refine ⟨C0, by positivity, fun n hKn v => ?_⟩
  let Kn := infMoranK n
  let N := infMoranN α lam n
  have hN0 : 0 < N := infMoranN_pos α lam n
  have hNs : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN0)
  have hNs1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN0)
  let y : Fin (Kn + 1) → ℝ := finLoadFreq Kn N v
  have hy0 : ∀ a, 0 ≤ y a := finLoadFreq_nonneg Kn N v
  have hy1 : ∑ a, y a = 1 := sum_finLoadFreq hN0 v
  let x : Fin (K + 1) → ℝ := projFin K (embedFreq Kn N v)
  have hxS : x ∈ cube (Fin (K + 1)) := fun k _ =>
    infiniteSimplex_subset_cube (embedFreq_mem_infiniteSimplex hN0 v) k.val (Set.mem_univ _)
  let emb : Fin (K + 1) → Fin (Kn + 1) := fun k => ⟨k.val, by omega⟩
  have hx_eq : x = fun k : Fin (K + 1) => y (emb k) := by
    funext k
    simp only [x, projFin, embedFreq, show k.val < Kn + 1 by omega, ↓reduceDIte, y, emb]
  let opt (a : Fin (Kn + 1)) : Option (Fin (K + 1)) :=
    if h : a.val < K + 1 then some ⟨a.val, h⟩ else none
  have hproj_upd (g h : Fin (Kn + 1)) :
      (fun k : Fin (K + 1) =>
        ((y + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1) : Fin (Kn + 1) → ℝ) (emb k))) =
      x + (N : ℝ)⁻¹ • optDir (opt g) (opt h) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, optDir, opt, x, projFin,
      embedFreq, show k.val < Kn + 1 by omega, ↓reduceDIte, y, emb]
    congr 2
    congr 1
    · split_ifs with hh
      · simp only [Pi.single_apply, Fin.ext_iff]
      · simp only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff,
          show ¬ k.val = h.val by omega, ↓reduceIte]
    · split_ifs with hg
      · simp only [Pi.single_apply, Fin.ext_iff]
      · simp only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff,
          show ¬ k.val = g.val by omega, ↓reduceIte]
  have hex : (infMoranChain hα hlam n).expect
      (fun v' => MvPolynomial.eval (projFin K (embedFreq Kn N v')) f) v =
      ∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h *
        MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f := by
    have hcomp : (fun v' => MvPolynomial.eval (projFin K (embedFreq Kn N v')) f) =
        (fun z : Fin (Kn + 1) → ℝ => MvPolynomial.eval (fun k : Fin (K + 1) => z (emb k)) f) ∘
          finLoadFreq Kn N := by
      ext v'
      congr 2
      funext k
      simp only [projFin, embedFreq, show k.val < Kn + 1 by omega, ↓reduceDIte, emb]
    rw [hcomp, infMoranChain_expect_comp hα hlam n _ v]
    refine sum_congr rfl fun g _ => congrArg (y g * ·) (sum_congr rfl fun h _ => ?_)
    rw [hproj_upd g h]
  rw [hex]
  let E2 (a b : Fin (K + 1)) : ℝ := MvPolynomial.eval x (pderiv a (pderiv b f))
  let D1 (a : Fin (Kn + 1)) : ℝ :=
    if h : a.val < K + 1 then MvPolynomial.eval x (pderiv ⟨a.val, h⟩ f) else 0
  let D2 (g h : Fin (Kn + 1)) : ℝ :=
    MvPolynomial.eval x (dirDeriv (optDir (opt g) (opt h)) (dirDeriv (optDir (opt g) (opt h)) f))
  have hD1eq (g h : Fin (Kn + 1)) :
      MvPolynomial.eval x (dirDeriv (optDir (opt g) (opt h)) f) = D1 h - D1 g := by
    simp only [dirDeriv, map_sum, map_mul, eval_C, optDir, opt, D1, Pi.sub_apply]
    simp_rw [sub_mul, sum_sub_distrib]
    congr 1
    · split_ifs with hh
      · simp [Pi.single_apply]
      · simp
    · split_ifs with hg
      · simp [Pi.single_apply]
      · simp
  obtain ⟨hD2bd, hQ2⟩ : (∀ g h : Fin (Kn + 1), |D2 g h| ≤ 4 * M2) ∧
      (∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), y h * D2 g h =
        2 * ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
          x a * ((if a = b then (1 : ℝ) else 0) - x b) * E2 a b) := by
    have hxb (k : Fin (K + 1)) : y ⟨k.val, by omega⟩ = x k := (congrFun hx_eq k).symm
    have hx_fn : (fun k : Fin (K + 1) => y ⟨k.val, by omega⟩) = x := funext hxb
    have hM2' : ∀ a b : Fin (K + 1),
        |MvPolynomial.eval (fun k : Fin (K + 1) => y ⟨k.val, by omega⟩) (pderiv a (pderiv b f))| ≤
          M2 := fun a b => by
      rw [hx_fn]
      exact hM2 a b x hxS
    have hres := infMoran_D2_bounds_and_sum hKn f y hy1 hM20 hM2'
    dsimp only [D2, E2, opt]
    simpa only [hx_fn, hxb] using hres
  have hD1sum : ∑ h : Fin (Kn + 1), finDrift Kn α lam y h * D1 h =
      ∑ a : Fin (K + 1), apInfDrift α lam (embedFreq Kn N v) a.val *
        MvPolynomial.eval x (pderiv a f) := by
    rw [← sum_subset (subset_univ (univ.image emb))]
    · rw [sum_image fun a _ b _ hab => Fin.ext (by simpa [emb] using congrArg Fin.val hab)]
      refine sum_congr rfl fun a _ => ?_
      simp only [D1, emb, a.is_lt, ↓reduceDIte, Fin.eta]
      rw [finDrift_eq_apInfDrift v (show (emb a).val < Kn by dsimp [emb]; omega)]
    · intro h _ hh
      have hnot : ¬ h.val < K + 1 := by
        intro hlt
        exact hh (mem_image.mpr ⟨⟨h.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp only [D1, hnot, ↓reduceDIte, mul_zero]
  have hφ : ∀ g h : Fin (Kn + 1),
      |MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f -
        (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) +
          ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h)| ≤ M3 * ((N : ℝ)⁻¹) ^ 3 := by
    intro g h
    have ht := abs_polynomial_taylor_two_le (linePoly x (optDir (opt g) (opt h)) f) hM30 hNs.le
      (fun t ht => by
        rw [derivative_linePoly, derivative_linePoly, derivative_linePoly, linePoly_eval]
        exact hM3 (opt g) (opt h) (x, t) ⟨hxS, ⟨ht.1, ht.2.trans hNs1⟩⟩)
    rw [linePoly_eval, linePoly_eval_zero, derivative_linePoly_eval_zero,
      derivative_derivative_linePoly_eval_zero, hD1eq] at ht
    convert ht using 2
    ring
  have hrate_nonneg : ∀ h, 0 ≤ infMoranRate Kn N α lam y h := fun h =>
    infMoranRate_nonneg hα hlam (le_infMoranN α lam n) hN0 hy0 h
  have hrate_sum : ∑ h, infMoranRate Kn N α lam y h = 1 := sum_infMoranRate Kn N α lam hy1
  have hmain_id : (∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h *
        (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) + ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h)) -
      MvPolynomial.eval x f - (N : ℝ)⁻¹ ^ 2 * apInfGenerator α lam f (embedFreq Kn N v) =
      ((N : ℝ)⁻¹) ^ 3 / 2 *
        ∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), finDrift Kn α lam y h * D2 g h := by
    have hsplit : ∀ g h : Fin (Kn + 1),
        infMoranRate Kn N α lam y h *
          (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) + ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h) =
        infMoranRate Kn N α lam y h * MvPolynomial.eval x f +
        (N : ℝ)⁻¹ * (infMoranRate Kn N α lam y h * D1 h) -
        (N : ℝ)⁻¹ * D1 g * infMoranRate Kn N α lam y h +
        ((N : ℝ)⁻¹) ^ 2 / 2 * (y h * D2 g h) +
        ((N : ℝ)⁻¹) ^ 3 / 2 * (finDrift Kn α lam y h * D2 g h) := fun g h => by
      dsimp only [infMoranRate]; ring
    have hinner (g : Fin (Kn + 1)) :
        ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h *
          (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) + ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h) =
        MvPolynomial.eval x f + (N : ℝ)⁻¹ * (∑ h, infMoranRate Kn N α lam y h * D1 h) -
          (N : ℝ)⁻¹ * D1 g + ((N : ℝ)⁻¹) ^ 2 / 2 * (∑ h, y h * D2 g h) +
          ((N : ℝ)⁻¹) ^ 3 / 2 * (∑ h, finDrift Kn α lam y h * D2 g h) := by
      simp only [hsplit g, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hrate_sum,
        one_mul, mul_one]
    simp_rw [hinner]
    have h1 : ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h * D1 h =
        (∑ h, y h * D1 h) + (N : ℝ)⁻¹ * ∑ h, finDrift Kn α lam y h * D1 h := by
      simp_rw [infMoranRate, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    have e2 : ∀ g : Fin (Kn + 1),
        y g * (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (∑ h, infMoranRate Kn N α lam y h * D1 h) -
          (N : ℝ)⁻¹ * D1 g + ((N : ℝ)⁻¹) ^ 2 / 2 * (∑ h, y h * D2 g h) +
          ((N : ℝ)⁻¹) ^ 3 / 2 * (∑ h, finDrift Kn α lam y h * D2 g h)) =
        y g * MvPolynomial.eval x f +
        (N : ℝ)⁻¹ * (∑ h, infMoranRate Kn N α lam y h * D1 h) * y g -
        (N : ℝ)⁻¹ * (y g * D1 g) +
        ((N : ℝ)⁻¹) ^ 2 / 2 * (y g * ∑ h, y h * D2 g h) +
        ((N : ℝ)⁻¹) ^ 3 / 2 * (y g * ∑ h, finDrift Kn α lam y h * D2 g h) := fun g => by ring
    simp_rw [e2]
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hy1, one_mul, mul_one]
    rw [h1, hQ2, hD1sum]
    unfold apInfGenerator
    dsimp only [E2, x, projFin]
    ring
  have hrem1 : |(∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h *
        MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) -
      (∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h *
        (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) + ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h))| ≤
      M3 * ((N : ℝ)⁻¹) ^ 3 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ g : Fin (Kn + 1), |y g * (∑ h, infMoranRate Kn N α lam y h * _) -
            y g * (∑ h, infMoranRate Kn N α lam y h * _)|
        ≤ ∑ g : Fin (Kn + 1), y g * (M3 * ((N : ℝ)⁻¹) ^ 3) := by
          refine sum_le_sum fun g _ => ?_
          rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (hy0 g)]
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (hy0 g)
          calc ∑ h : Fin (Kn + 1), |infMoranRate Kn N α lam y h * _ -
                  infMoranRate Kn N α lam y h * _|
              ≤ ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h * (M3 * ((N : ℝ)⁻¹) ^ 3) := by
                refine sum_le_sum fun h _ => ?_
                rw [← mul_sub, abs_mul, abs_of_nonneg (hrate_nonneg h)]
                exact mul_le_mul_of_nonneg_left (hφ g h) (hrate_nonneg h)
            _ = M3 * ((N : ℝ)⁻¹) ^ 3 := by rw [← sum_mul, hrate_sum, one_mul]
      _ = M3 * ((N : ℝ)⁻¹) ^ 3 := by rw [← sum_mul, hy1, one_mul]
  have hdrift_l1 : ∑ h : Fin (Kn + 1), |finDrift Kn α lam y h| ≤
      2 * (α * meanLoad (embedFreq Kn N v) + lam) :=
    sum_abs_finDrift_le hα hlam hN0 v
  have hrem2 : |((N : ℝ)⁻¹) ^ 3 / 2 *
      ∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), finDrift Kn α lam y h * D2 g h| ≤
      ((N : ℝ)⁻¹) ^ 3 * ((α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), finDrift Kn α lam y h * D2 g h| ≤
        2 * (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ g : Fin (Kn + 1), |y g * ∑ h, finDrift Kn α lam y h * D2 g h|
          ≤ ∑ g : Fin (Kn + 1), y g * (2 * (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) := by
            refine sum_le_sum fun g _ => ?_
            rw [abs_mul, abs_of_nonneg (hy0 g)]
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (hy0 g)
            calc ∑ h : Fin (Kn + 1), |finDrift Kn α lam y h * D2 g h|
                ≤ ∑ h : Fin (Kn + 1), |finDrift Kn α lam y h| * (4 * M2) :=
                  sum_le_sum fun h _ => by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hD2bd g h) (abs_nonneg _)
              _ = (∑ h, |finDrift Kn α lam y h|) * (4 * M2) := (sum_mul _ _ _).symm
              _ ≤ 2 * (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2) :=
                  mul_le_mul_of_nonneg_right hdrift_l1 (by positivity)
        _ = 2 * (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2) := by
            rw [← sum_mul, hy1, one_mul]
    calc ((N : ℝ)⁻¹) ^ 3 / 2 *
          |∑ g : Fin (Kn + 1), y g * ∑ h, finDrift Kn α lam y h * D2 g h|
        ≤ ((N : ℝ)⁻¹) ^ 3 / 2 * (2 * (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((N : ℝ)⁻¹) ^ 3 * ((α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) := by ring
  have hcomb : |(∑ g : Fin (Kn + 1), y g * ∑ h : Fin (Kn + 1), infMoranRate Kn N α lam y h *
        MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) -
      MvPolynomial.eval x f - ((N : ℝ)⁻¹) ^ 2 * apInfGenerator α lam f (embedFreq Kn N v)| ≤
      (M3 + (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) * ((N : ℝ)⁻¹) ^ 3 := by
    have heq : (∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
          MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) -
        MvPolynomial.eval x f - ((N : ℝ)⁻¹) ^ 2 * apInfGenerator α lam f (embedFreq Kn N v) =
        ((∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
            MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) -
          (∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
            (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) +
              ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h))) +
        (((∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
            (MvPolynomial.eval x f + (N : ℝ)⁻¹ * (D1 h - D1 g) +
              ((N : ℝ)⁻¹) ^ 2 / 2 * D2 g h)) -
          MvPolynomial.eval x f -
            ((N : ℝ)⁻¹) ^ 2 * apInfGenerator α lam f (embedFreq Kn N v))) := by
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [hmain_id]
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (N : ℝ))
  have hlhs : (N : ℝ) ^ 2 * |(∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
        MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) -
      MvPolynomial.eval x f - ((N : ℝ)⁻¹) ^ 2 * apInfGenerator α lam f (embedFreq Kn N v)| =
      |(N : ℝ) ^ 2 * ((∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
        MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) -
        MvPolynomial.eval x f) - apInfGenerator α lam f (embedFreq Kn N v)| := by
    set A : ℝ := (∑ g, y g * ∑ h, infMoranRate Kn N α lam y h *
      MvPolynomial.eval (x + (N : ℝ)⁻¹ • optDir (opt g) (opt h)) f) - MvPolynomial.eval x f -
      ((N : ℝ)⁻¹) ^ 2 * apInfGenerator α lam f (embedFreq Kn N v)
    calc (N : ℝ) ^ 2 * |A|
        = |(N : ℝ) ^ 2| * |A| := by rw [abs_of_nonneg (sq_nonneg (N : ℝ))]
      _ = |(N : ℝ) ^ 2 * A| := (abs_mul _ _).symm
      _ = _ := by
          congr 1
          dsimp only [A]
          field_simp [hNpos.ne']
  rw [hlhs] at hmul
  have hrhs : (N : ℝ) ^ 2 *
      ((M3 + (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) * ((N : ℝ)⁻¹) ^ 3) ≤
      C0 * (1 + meanLoad (embedFreq Kn N v)) / (N : ℝ) := by
    have hsimp : (N : ℝ) ^ 2 *
        ((M3 + (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) * ((N : ℝ)⁻¹) ^ 3) =
        (M3 + (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [hsimp]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    have hM0 : 0 ≤ meanLoad (embedFreq Kn N v) :=
      meanLoad_nonneg (embedFreq_mem_infiniteSimplex hN0 v).1
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h4M2 : 0 ≤ 4 * M2 := by positivity
    have hcoef1 : α + lam ≤ 2 * ((K : ℝ) + 1) * (α + α * (K : ℝ) + 2 * lam) := by
      have : 0 ≤ α * (K : ℝ) := mul_nonneg hα hK0
      nlinarith
    have hcoef2 : α * meanLoad (embedFreq Kn N v) + lam ≤
        (α + lam) * (1 + meanLoad (embedFreq Kn N v)) := by
      nlinarith
    have hpart : (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2) ≤
        2 * ((K : ℝ) + 1) * (α + α * (K : ℝ) + 2 * lam) * (4 * M2) *
          (1 + meanLoad (embedFreq Kn N v)) := by
      calc (α * meanLoad (embedFreq Kn N v) + lam) * (4 * M2)
          ≤ (α + lam) * (1 + meanLoad (embedFreq Kn N v)) * (4 * M2) :=
            mul_le_mul_of_nonneg_right hcoef2 h4M2
        _ = (α + lam) * (4 * M2) * (1 + meanLoad (embedFreq Kn N v)) := by ring
        _ ≤ 2 * ((K : ℝ) + 1) * (α + α * (K : ℝ) + 2 * lam) * (4 * M2) *
              (1 + meanLoad (embedFreq Kn N v)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef1 h4M2) (by linarith)
    have hM3_le : M3 ≤ M3 * (1 + meanLoad (embedFreq Kn N v)) := by
      nlinarith
    dsimp only [C0]
    linarith [show (M3 + 2 * ((K : ℝ) + 1) * (α + α * (K : ℝ) + 2 * lam) * (4 * M2)) *
        (1 + meanLoad (embedFreq Kn N v)) =
        M3 * (1 + meanLoad (embedFreq Kn N v)) +
        2 * ((K : ℝ) + 1) * (α + α * (K : ℝ) + 2 * lam) * (4 * M2) *
          (1 + meanLoad (embedFreq Kn N v)) by ring]
  exact le_trans hmul hrhs

theorem infMoranChain_truncErr_step_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (n : ℕ)
    (zn : Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM1 : meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) zn) ≤ meanLoad x0)
    (hzM2 : secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) zn) ≤ secondLoad x0)
    {t : ℝ≥0} {R Bc C0 : ℝ} (hR : 0 < R) (hC0 : 0 ≤ C0) {L l : ℕ}
    (hl_le : (l : ℝ) / ((infMoranN α lam n : ℝ) ^ 2) ≤ (t : ℝ) + 1) :
    (∫ ω, (|Bc| * secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) (ω l)) *
          (1 / (L : ℝ) + 1 / R) +
        C0 * (1 + meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (ω l))) /
          (infMoranN α lam n : ℝ))
      ∂(infMoranChain hα hlam n).pathLaw zn) ≤
      |Bc| * (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) +
        lam ^ 2 * ((t : ℝ) + 1) ^ 2) * (1 / (L : ℝ) + 1 / R) +
      C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ) := by
  let τ : ℝ := (infMoranN α lam n : ℝ) ^ 2
  let Y : (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
    fun v => embedFreq (infMoranK n) (infMoranN α lam n) v
  let C2 : ℝ := secondLoad x0 + (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) +
    lam ^ 2 * ((t : ℝ) + 1) ^ 2
  let truncErr : (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℝ :=
    fun v => |Bc| * secondLoad (Y v) * (1 / (L : ℝ) + 1 / R)
  let genErr : (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℝ :=
    fun v => C0 * (1 + meanLoad (Y v)) / (infMoranN α lam n : ℝ)
  have hNpos : (0 : ℝ) < (infMoranN α lam n : ℝ) := Nat.cast_pos.mpr (infMoranN_pos α lam n)
  have hτ0 : 0 < τ := sq_pos_of_pos hNpos
  have h1 := (infMoranChain hα hlam n).integral_eval l truncErr zn
  have h2 := (infMoranChain hα hlam n).integral_eval l genErr zn
  change (∫ ω, (truncErr (ω l) + genErr (ω l)) ∂(infMoranChain hα hlam n).pathLaw zn) ≤ _
  rw [integral_add ((infMoranChain hα hlam n).integrable_eval truncErr l zn)
    ((infMoranChain hα hlam n).integrable_eval genErr l zn), h1, h2]
  have ht_eq : (infMoranChain hα hlam n).expectN l truncErr zn =
      (|Bc| * (1 / (L : ℝ) + 1 / R)) *
        (infMoranChain hα hlam n).expectN l (fun v => secondLoad (Y v)) zn := by
    have hfun : truncErr = fun v => (|Bc| * (1 / (L : ℝ) + 1 / R)) * secondLoad (Y v) + 0 := by
      ext v; dsimp only [truncErr]; ring
    rw [hfun, finChain_expectN_affine, add_zero]
  have hg_eq : (infMoranChain hα hlam n).expectN l genErr zn =
      (C0 / (infMoranN α lam n : ℝ)) *
        (1 + (infMoranChain hα hlam n).expectN l (fun v => meanLoad (Y v)) zn) := by
    have hfun : genErr = fun v => (C0 / (infMoranN α lam n : ℝ)) * meanLoad (Y v) +
        (C0 / (infMoranN α lam n : ℝ)) := by
      ext v; dsimp only [genErr]; ring
    rw [hfun, finChain_expectN_affine]
    ring
  have hM2l : (infMoranChain hα hlam n).expectN l (fun v => secondLoad (Y v)) zn ≤ C2 := by
    have hb := infMoranChain_expectN_secondLoad_le hα hlam n l zn
    have hl0 : 0 ≤ (l : ℝ) / τ := div_nonneg (Nat.cast_nonneg l) hτ0.le
    have hsq : ((l : ℝ) / τ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hl0 hl_le 2
    have hc1 : 0 ≤ 2 * lam * meanLoad x0 + lam :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam) (meanLoad_nonneg hx0.1)) hlam
    have hmul : (2 * lam * meanLoad (Y zn) + lam) * ((l : ℝ) / τ) ≤
        (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hzM1 (mul_nonneg zero_le_two hlam)])
        hl_le hl0 hc1
    dsimp only [C2]
    nlinarith [hzM2, sq_nonneg lam]
  have hM1l : (infMoranChain hα hlam n).expectN l (fun v => meanLoad (Y v)) zn ≤
      meanLoad x0 + lam * ((t : ℝ) + 1) := by
    have hb := infMoranChain_expectN_meanLoad_le hα hlam n l zn
    have hmul : lam * (l : ℝ) / τ = lam * ((l : ℝ) / τ) := by ring
    nlinarith [hzM1]
  rw [ht_eq, hg_eq]
  have h1' : (|Bc| * (1 / (L : ℝ) + 1 / R)) *
      (infMoranChain hα hlam n).expectN l (fun v => secondLoad (Y v)) zn ≤
      |Bc| * C2 * (1 / (L : ℝ) + 1 / R) := by
    have := mul_le_mul_of_nonneg_left hM2l (by positivity : 0 ≤ |Bc| * (1 / (L : ℝ) + 1 / R))
    linarith
  have h2' : (C0 / (infMoranN α lam n : ℝ)) *
      (1 + (infMoranChain hα hlam n).expectN l (fun v => meanLoad (Y v)) zn) ≤
      C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 +
      (infMoranChain hα hlam n).expectN l (fun v => meanLoad (Y v)) zn ≤
      1 + meanLoad x0 + lam * ((t : ℝ) + 1)) (div_nonneg hC0 hNpos.le)
    linarith [show C0 / (infMoranN α lam n : ℝ) * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) =
      C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ) by ring]
  linarith

theorem infMoranChain_truncErr_sum_le {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (n : ℕ)
    (zn : Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM1 : meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) zn) ≤ meanLoad x0)
    (hzM2 : secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) zn) ≤ secondLoad x0)
    {t : ℝ≥0} {R Bc C0 ε : ℝ} (hR : 0 < R) (hC0 : 0 ≤ C0) {L k0 mt : ℕ}
    (hkm : k0 ≤ mt) (hmt : (mt : ℝ) < (infMoranN α lam n : ℝ) ^ 2 * (t : ℝ) + 1)
    (hErr : C0 * ((t : ℝ) + 1) * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) /
      (infMoranN α lam n : ℝ) ≤ ε) :
    (∫ ω, (∑ l ∈ Finset.Ico k0 mt,
        (|Bc| * secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) (ω l)) *
            (1 / (L : ℝ) + 1 / R) +
          C0 * (1 + meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (ω l))) /
            (infMoranN α lam n : ℝ))) / ((infMoranN α lam n : ℝ) ^ 2)
        ∂(infMoranChain hα hlam n).pathLaw zn) ≤
      |Bc| * ((t : ℝ) + 1) *
        (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) +
          lam ^ 2 * ((t : ℝ) + 1) ^ 2) * (1 / (L : ℝ) + 1 / R) + ε := by
  let τ : ℝ := (infMoranN α lam n : ℝ) ^ 2
  let C2 : ℝ := secondLoad x0 + (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) +
    lam ^ 2 * ((t : ℝ) + 1) ^ 2
  let truncErr : (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℝ :=
    fun v => |Bc| * secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) v) *
      (1 / (L : ℝ) + 1 / R)
  let genErr : (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℝ :=
    fun v => C0 * (1 + meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) v)) /
      (infMoranN α lam n : ℝ)
  have hN1 : (1 : ℝ) ≤ (infMoranN α lam n : ℝ) := by exact_mod_cast infMoranN_pos α lam n
  have hτ1 : 1 ≤ τ := one_le_pow₀ hN1
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hcard_le : ((Finset.Ico k0 mt).card : ℝ) / τ ≤ (t : ℝ) + 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hkm, div_le_iff₀ hτ0]
    linarith [Nat.cast_nonneg (α := ℝ) k0]
  have hterm_le (l : ℕ) (hl : l ∈ Finset.Ico k0 mt) :
      (∫ ω, (truncErr (ω l) + genErr (ω l)) ∂(infMoranChain hα hlam n).pathLaw zn) ≤
        |Bc| * C2 * (1 / (L : ℝ) + 1 / R) +
          C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ) := by
    have hl_le : (l : ℝ) / τ ≤ (t : ℝ) + 1 := by
      have hlt : (l : ℝ) < (mt : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hl).2
      rw [div_le_iff₀ hτ0]
      linarith
    exact infMoranChain_truncErr_step_le hα hlam hx0 n zn hzM1 hzM2 hR hC0 hl_le
  have hint (l : ℕ) (_ : l ∈ Finset.Ico k0 mt) :
      Integrable (fun ω => truncErr (ω l) + genErr (ω l)) ((infMoranChain hα hlam n).pathLaw zn) :=
    ((infMoranChain hα hlam n).integrable_eval truncErr l zn).add
      ((infMoranChain hα hlam n).integrable_eval genErr l zn)
  change (∫ ω, (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ
      ∂(infMoranChain hα hlam n).pathLaw zn) ≤ _
  rw [integral_div, integral_finsetSum (Finset.Ico k0 mt) hint]
  calc (∑ l ∈ Finset.Ico k0 mt, ∫ ω, (truncErr (ω l) + genErr (ω l))
          ∂(infMoranChain hα hlam n).pathLaw zn) / τ
      ≤ (∑ _l ∈ Finset.Ico k0 mt, (|Bc| * C2 * (1 / (L : ℝ) + 1 / R) +
          C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ))) / τ :=
        div_le_div_of_nonneg_right (sum_le_sum hterm_le) hτ0.le
    _ = ((Finset.Ico k0 mt).card : ℝ) / τ *
        (|Bc| * C2 * (1 / (L : ℝ) + 1 / R) +
          C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
    _ ≤ ((t : ℝ) + 1) *
        (|Bc| * C2 * (1 / (L : ℝ) + 1 / R) +
          C0 * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) / (infMoranN α lam n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right hcard_le ?_
        have hC20 : 0 ≤ C2 := by
          dsimp only [C2]
          have h0 := secondLoad_nonneg hx0.1
          have h1 := meanLoad_nonneg hx0.1
          positivity
        have hM10 : 0 ≤ meanLoad x0 := meanLoad_nonneg hx0.1
        positivity
    _ = |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R) +
        C0 * ((t : ℝ) + 1) * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) /
          (infMoranN α lam n : ℝ) := by ring
    _ ≤ |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R) + ε := by linarith

theorem infMoranChain_truncDefect_bound {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM1 : ∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0)
    (hzM2 : ∀ n, secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ secondLoad x0)
    (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {m : ℕ} (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s) (h : (Fin m → ℕ → ℝ) →ᵇ ℝ)
    {R : ℝ} (hR : 0 < R) {L : ℕ} (hL : 1 ≤ L)
    (coeff base : (ℕ → ℝ) → ℝ) (Bc : ℝ)
    (hcoeff : ∀ x, coeff x = ∑ g : Fin (K + 1), α * clampUnit (x g.val) *
      MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (x a.val)) (pderiv g f))
    (hgen_decomp : ∀ x ∈ infiniteSimplex, apInfGenerator α lam f x = base x + coeff x * meanLoad x)
    (hBc : ∀ x, |coeff x| ≤ |Bc|)
    (hbase_fin : ∃ g : (Fin (max K L + 1) → ℝ) → ℝ, Continuous g ∧
      ∀ x, base x = g (projFin (max K L) x))
    {ε : ℝ} (hε : 0 < ε) :
    let τ : ℕ → ℝ := fun n => (infMoranN α lam n : ℝ) ^ 2
    let Y : ∀ n, (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
      fun n v => embedFreq (infMoranK n) (infMoranN α lam n) v
    let Fcl : (ℕ → ℝ) → ℝ := fun x =>
      MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (x a.val)) f
    let genT : (ℕ → ℝ) → ℝ := fun x => base x + coeff x * meanLoadTrunc R L x
    let C2 : ℝ := secondLoad x0 + (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) +
      lam ^ 2 * ((t : ℝ) + 1) ^ 2
    ∀ᶠ n in atTop,
      |∫ ω, (Fcl (vecPath (τ n) (fun l => Y n (ω l)) t) -
          Fcl (vecPath (τ n) (fun l => Y n (ω l)) s) -
          ∫ u in (s : ℝ)..t, genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal)) *
          h (fun j => vecPath (τ n) (fun l => Y n (ω l)) (r j))
        ∂(infMoranChain hα hlam n).pathLaw (z n)| ≤
      ‖h‖ * ((2 * (t : ℝ) + 6) * ε + |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R)) := by
  classical
  intro τ Y Fcl genT C2
  let D : ℕ := max K L
  obtain ⟨gBase, hgBase_c, hgBase_eq⟩ := hbase_fin
  let Ffin : (Fin (D + 1) → ℝ) → ℝ := fun u =>
    MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (u ⟨a.val, by omega⟩)) f
  let Gfin' : (Fin (D + 1) → ℝ) → ℝ := fun u =>
    gBase u + (∑ g : Fin (K + 1), α * clampUnit (u ⟨g.val, by omega⟩) *
      MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (u ⟨a.val, by omega⟩)) (pderiv g f)) *
      min R (∑ k : Fin L, (k.val : ℝ) * clampUnit (u ⟨k.val, by omega⟩))
  have hFfin_c : Continuous Ffin :=
    (MvPolynomial.continuous_eval f).comp (continuous_pi fun a =>
      continuous_clampUnit.comp (continuous_apply (⟨a.val, by omega⟩ : Fin (D + 1))))
  have hGfin_c : Continuous Gfin' := by
    refine hgBase_c.add ((continuous_finsetSum Finset.univ fun g _ =>
      (continuous_const.mul (continuous_clampUnit.comp
        (continuous_apply (⟨g.val, by omega⟩ : Fin (D + 1))))).mul
        ((MvPolynomial.continuous_eval _).comp (continuous_pi fun a =>
          continuous_clampUnit.comp (continuous_apply (⟨a.val, by omega⟩ : Fin (D + 1)))))).mul
      (continuous_const.min (continuous_finsetSum Finset.univ fun k _ =>
        continuous_const.mul (continuous_clampUnit.comp
          (continuous_apply (⟨k.val, by omega⟩ : Fin (D + 1)))))))
  have hFfin_eq (x : ℕ → ℝ) : Fcl x = Ffin (projFin D x) := rfl
  have hGfin_eq (x : ℕ → ℝ) : genT x = Gfin' (projFin D x) := by
    dsimp only [genT, Gfin', meanLoadTrunc]
    rw [hgBase_eq x, hcoeff x]
    congr 2
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * clampUnit (x k)) L]
    rfl
  obtain ⟨Bg, hBg'⟩ := (isCompact_cube (G := Fin (D + 1))).exists_bound_of_continuousOn
    hGfin_c.continuousOn
  have hBg (u : Fin (D + 1) → ℝ) (hu : u ∈ cube (Fin (D + 1))) : |Gfin' u| ≤ |Bg| := by
    have := hBg' u hu
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self Bg)
  have hFu := (isCompact_cube (G := Fin (D + 1))).uniformContinuousOn_of_continuous
    hFfin_c.continuousOn
  have hGu := (isCompact_cube (G := Fin (D + 1))).uniformContinuousOn_of_continuous
    hGfin_c.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hFu hGu
  obtain ⟨η1, hη1, hf1⟩ := hFu ε hε
  obtain ⟨η2, hη2, hg2⟩ := hGu ε hε
  let η : ℝ := min η1 η2
  have hη : 0 < η := lt_min hη1 hη2
  have hfη : ∀ u ∈ cube (Fin (D + 1)), ∀ v ∈ cube (Fin (D + 1)), dist u v ≤ η →
      |Ffin u - Ffin v| ≤ ε := fun u hu v hv huv => by
    have := hf1 u hu v hv (huv.trans (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hgη : ∀ u ∈ cube (Fin (D + 1)), ∀ v ∈ cube (Fin (D + 1)), dist u v ≤ η →
      |Gfin' u - Gfin' v| ≤ ε := fun u hu v hv huv => by
    have := hg2 u hu v hv (huv.trans (min_le_right _ _))
    rwa [Real.dist_eq] at this
  obtain ⟨C0, hC0, hGen⟩ := infMoranChain_generator_le hα hlam K f
  have hNt : Tendsto (fun n => (infMoranN α lam n : ℝ)) atTop atTop := infMoranN_tendsto_atTop α lam
  have hτt : Tendsto τ atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hNt
  have hinvN : Tendsto (fun n => 1 / (infMoranN α lam n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hNt
  have hErrN : Tendsto (fun n => C0 * ((t : ℝ) + 1) * (1 + meanLoad x0 + lam * ((t : ℝ) + 1)) /
      (infMoranN α lam n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNt
  filter_upwards [eventually_gt_atTop K, hinvN.eventually (ge_mem_nhds hη),
    hτt.eventually_ge_atTop (max 1 (2 * |Bg| / ε)), hErrN.eventually (ge_mem_nhds hε)] with
    n hKn hNη hτge hErr
  have hKn' : K < infMoranK n := by unfold infMoranK; omega
  have hτ1 : 1 ≤ τ n := (le_max_left _ _).trans hτge
  have hτ0 : 0 < τ n := by linarith
  have hBgτ : 2 * |Bg| / τ n ≤ ε := by
    rw [div_le_iff₀ hτ0]
    have h2 := (le_max_right _ _).trans hτge
    have := (div_le_iff₀ hε).mp h2
    linarith
  let k0 : ℕ := ⌈τ n * (s : ℝ)⌉₊
  let mt : ℕ := ⌈τ n * (t : ℝ)⌉₊
  have hkm : k0 ≤ mt := Nat.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hτ0.le)
  have hu : ∀ j, τ n * (r j : ℝ) ≤ (k0 : ℝ) := fun j =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr j) hτ0.le).trans (Nat.le_ceil _)
  let H : (ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℝ :=
    fun ω => h (fun j => vint (fun l => Y n (ω l)) (τ n * (r j : ℝ)))
  have hHv : Measurable[Filtration.piLE
      (X := fun _ : ℕ => Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) k0]
      fun ω => fun j => vint (fun l => Y n (ω l)) (τ n * (r j : ℝ)) := by
    let _ : MeasurableSpace (ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :=
      Filtration.piLE (X := fun _ : ℕ => Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) k0
    exact Measurable.of_eval fun j => Measurable.of_eval fun i =>
      measurable_interpolate_piLE (fun v => Y n v i) (hu j)
  have hHm : StronglyMeasurable[Filtration.piLE
      (X := fun _ : ℕ => Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) k0] H :=
    (h.continuous.measurable.comp hHv).stronglyMeasurable
  have hHmeas : Measurable H := hHm.measurable.mono (Filtration.piLE.le _) le_rfl
  have hHB : ∀ ω, |H ω| ≤ ‖h‖ := fun ω => by
    rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _
  have hD0 := (infMoranChain hα hlam n).integral_mul_dynkin (z n) (Fcl ∘ Y n) hHm hHB mt hkm
  have hDint := (infMoranChain hα hlam n).integrable_mul_dynkin (z n) (Fcl ∘ Y n) k0 hHmeas hHB mt
  let Mdef (ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) : ℝ :=
    (Fcl (vecPath (τ n) (fun l => Y n (ω l)) t) -
      Fcl (vecPath (τ n) (fun l => Y n (ω l)) s) -
      ∫ u in (s : ℝ)..t, genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal)) * H ω
  have hMint : Integrable Mdef ((infMoranChain hα hlam n).pathLaw (z n)) := by
    have hFc : Continuous Fcl :=
      (hFfin_c.comp (continuous_pi fun a => continuous_apply a.val)).congr
        fun x => (hFfin_eq x).symm
    have hGc : Continuous genT :=
      (hGfin_c.comp (continuous_pi fun a => continuous_apply a.val)).congr
        fun x => (hGfin_eq x).symm
    have hev_c : Continuous fun p : C(ℝ≥0, ℕ → ℝ) × ℝ => p.1 p.2.toNNReal :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    have hIc : Continuous fun w : C(ℝ≥0, ℕ → ℝ) => ∫ u in (s : ℝ)..t, genT (w u.toNNReal) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : C(ℝ≥0, ℕ → ℝ)) (u : ℝ) => genT (w u.toNNReal))
        (hGc.comp hev_c) (s : ℝ) (t : ℝ)
    have hMcont : Continuous fun w : C(ℝ≥0, ℕ → ℝ) =>
        (Fcl (w t) - Fcl (w s) - ∫ u in (s : ℝ)..t, genT (w u.toNNReal)) *
          h (fun j => w (r j)) :=
      (((hFc.comp (continuous_eval_const t)).sub (hFc.comp (continuous_eval_const s))).sub
        hIc).mul (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    obtain ⟨Bf, hBf'⟩ := (isCompact_cube (G := Fin (D + 1))).exists_bound_of_continuousOn
      hFfin_c.continuousOn
    refine Integrable.of_bound
      ((hMcont.measurable.comp (measurable_infVecPath (Y n) (τ n))).aestronglyMeasurable)
      ((2 * |Bf| + |Bg| * |(t : ℝ) - s|) * ‖h‖) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Mdef]
    rw [abs_mul]
    have hmem (u : ℝ) : projFin D (vint (fun l => Y n (ω l)) u) ∈ cube (Fin (D + 1)) := fun a _ =>
      vint_mem_cube (fun l => infiniteSimplex_subset_cube
        (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω l))) u a.val (Set.mem_univ _)
    have hFt : |Fcl (vecPath (τ n) (fun l => Y n (ω l)) t)| ≤ |Bf| := by
      rw [hFfin_eq, vecPath_apply]
      have h1 := hBf' _ (hmem (τ n * (t : ℝ)))
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_abs_self Bf)
    have hFs : |Fcl (vecPath (τ n) (fun l => Y n (ω l)) s)| ≤ |Bf| := by
      rw [hFfin_eq, vecPath_apply]
      have h1 := hBf' _ (hmem (τ n * (s : ℝ)))
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_abs_self Bf)
    have hI : |∫ u in (s : ℝ)..t, genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal)| ≤
        |Bg| * |(t : ℝ) - s| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
        (C := |Bg|) (f := fun u => genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal))
        (fun u _ => by
          rw [Real.norm_eq_abs, hGfin_eq, vecPath_apply]
          exact hBg _ (hmem _))
      rwa [Real.norm_eq_abs] at h1
    have hbr : |Fcl (vecPath (τ n) (fun l => Y n (ω l)) t) -
        Fcl (vecPath (τ n) (fun l => Y n (ω l)) s) -
        ∫ u in (s : ℝ)..t, genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal)| ≤
        2 * |Bf| + |Bg| * |(t : ℝ) - s| := by
      have h1 := abs_sub (Fcl (vecPath (τ n) (fun l => Y n (ω l)) t) -
        Fcl (vecPath (τ n) (fun l => Y n (ω l)) s))
        (∫ u in (s : ℝ)..t, genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal))
      have h2 := abs_sub (Fcl (vecPath (τ n) (fun l => Y n (ω l)) t))
        (Fcl (vecPath (τ n) (fun l => Y n (ω l)) s))
      linarith
    exact mul_le_mul hbr (hHB ω) (abs_nonneg _) (by positivity)
  have hsub0 : ∫ ω, Mdef ω ∂(infMoranChain hα hlam n).pathLaw (z n) =
      ∫ ω, (Mdef ω - H ω * ((Fcl ∘ Y n) (ω mt) - (Fcl ∘ Y n) (ω k0) -
        ∑ l ∈ Finset.Ico k0 mt,
          ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))))
        ∂(infMoranChain hα hlam n).pathLaw (z n) := by
    rw [integral_sub hMint hDint, hD0, sub_zero]
  -- Pointwise decomposition of the difference into discretization + truncation + generator errors
  let truncErr (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) : ℝ :=
    |Bc| * secondLoad (Y n v) * (1 / (L : ℝ) + 1 / R)
  let genErr (v : Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) : ℝ :=
    C0 * (1 + meanLoad (Y n v)) / (infMoranN α lam n : ℝ)
  have hpt : ∀ᵐ ω ∂(infMoranChain hα hlam n).pathLaw (z n),
      |Mdef ω - H ω * ((Fcl ∘ Y n) (ω mt) - (Fcl ∘ Y n) (ω k0) -
        ∑ l ∈ Finset.Ico k0 mt,
          ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l)))| ≤
      ‖h‖ * ((2 * (t : ℝ) + 5) * ε +
        (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n) := by
    filter_upwards [ae_transition_ne_zero (infMoranChain hα hlam n) (z n)] with ω hω
    let a : ℕ → Fin (D + 1) → ℝ := fun l => projFin D (Y n (ω l))
    have ha : ∀ l, a l ∈ cube (Fin (D + 1)) := fun l i _ =>
      infiniteSimplex_subset_cube (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω l))
        i.val (Set.mem_univ _)
    have hstepD : ∀ l < mt, dist (a (l + 1)) (a l) ≤ η := by
      intro l _
      refine (dist_pi_le_iff hη.le).mpr fun i => ?_
      rw [Real.dist_eq]
      exact (infMoranChain_step hα hlam n (hω l) i.val).trans hNη
    have hvt (u : ℝ) : projFin D (vint (fun l => Y n (ω l)) u) = vint a u := rfl
    have hIntEq : (∫ u in (s : ℝ)..t, genT (vecPath (τ n) (fun l => Y n (ω l)) u.toNNReal)) =
        ∫ u in (s : ℝ)..t, Gfin' (vint a (τ n * u)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu0 : 0 ≤ u := (le_min s.coe_nonneg t.coe_nonneg).trans hu.1
      rw [hGfin_eq, vecPath_apply, Real.coe_toNNReal u hu0, hvt]
    have hdef0 := abs_vec_defect_le ha hτ1 (s := (s : ℝ)) (t := (t : ℝ)) s.coe_nonneg
      (by exact_mod_cast hst) hη.le hε.le hGfin_c hBg hBgτ hfη hgη hstepD
      (fun _ => (0 : ℝ)) (fun _ => by simpa only [abs_zero] using hε.le)
    simp only [add_zero] at hdef0
    have hFcl_eq_t : Fcl (vecPath (τ n) (fun l => Y n (ω l)) t) =
        Ffin (vint a (τ n * (t : ℝ))) := by
      rw [hFfin_eq, vecPath_apply, hvt]
    have hFcl_eq_s : Fcl (vecPath (τ n) (fun l => Y n (ω l)) s) =
        Ffin (vint a (τ n * (s : ℝ))) := by
      rw [hFfin_eq, vecPath_apply, hvt]
    have hsum_err : |(∑ l ∈ Finset.Ico k0 mt,
          ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))) -
        (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n| ≤
        (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n := by
      rw [Finset.sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_div]
      refine sum_le_sum fun l _ => ?_
      have hx := embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω l)
      have h2l : FiniteSecondLoad (Y n (ω l)) :=
        summable_of_ne_finset_zero (s := range (infMoranK n + 1)) fun k hk => by
          simp only [Finset.mem_range, not_lt] at hk
          simp only [Y, embedFreq, not_lt.mpr hk, ↓reduceDIte, mul_zero]
      have hFcl_Y : ∀ v, (Fcl ∘ Y n) v = MvPolynomial.eval (projFin K (Y n v)) f := fun v => by
        dsimp only [Function.comp_apply, Fcl, projFin]
        congr 2; funext j
        exact clampUnit_of_mem (infiniteSimplex_subset_cube
          (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) v) j.val (Set.mem_univ _))
      have hG1 : |τ n * ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l)) -
          apInfGenerator α lam f (Y n (ω l))| ≤ genErr (ω l) := by
        have hfun : Fcl ∘ Y n = fun v' => MvPolynomial.eval (projFin K (Y n v')) f := funext hFcl_Y
        rw [hfun]
        exact hGen n hKn' (ω l)
      have hG2 : |apInfGenerator α lam f (Y n (ω l)) - Gfin' (a l)| ≤ truncErr (ω l) := by
        rw [← hGfin_eq, hgen_decomp _ hx]
        dsimp only [genT, truncErr]
        rw [show base (Y n (ω l)) + coeff (Y n (ω l)) * meanLoad (Y n (ω l)) -
            (base (Y n (ω l)) + coeff (Y n (ω l)) * meanLoadTrunc R L (Y n (ω l))) =
            coeff (Y n (ω l)) * (meanLoad (Y n (ω l)) - meanLoadTrunc R L (Y n (ω l))) by ring,
          abs_mul]
        calc |coeff (Y n (ω l))| * |meanLoad (Y n (ω l)) - meanLoadTrunc R L (Y n (ω l))|
            ≤ |Bc| * (secondLoad (Y n (ω l)) * (1 / (L : ℝ) + 1 / R)) :=
              mul_le_mul (hBc _) (abs_meanLoad_sub_trunc_le hx h2l hR hL) (abs_nonneg _)
                (abs_nonneg Bc)
          _ = |Bc| * secondLoad (Y n (ω l)) * (1 / (L : ℝ) + 1 / R) := by ring
      have hdiv : ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l)) -
          Gfin' (a l) / τ n =
          ((τ n * ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l)) -
            apInfGenerator α lam f (Y n (ω l))) +
          (apInfGenerator α lam f (Y n (ω l)) - Gfin' (a l))) / τ n := by
        field_simp [hτ0.ne']; ring
      rw [hdiv, abs_div, abs_of_pos hτ0]
      refine div_le_div_of_nonneg_right ?_ hτ0.le
      linarith [abs_add_le
        (τ n * ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l)) -
          apInfGenerator α lam f (Y n (ω l)))
        (apInfGenerator α lam f (Y n (ω l)) - Gfin' (a l))]
    have hsplit : Mdef ω - H ω * ((Fcl ∘ Y n) (ω mt) - (Fcl ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt,
            ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))) =
        H ω * (((Ffin (vint a (τ n * (t : ℝ))) - Ffin (vint a (τ n * (s : ℝ))) -
            ∫ u in (s : ℝ)..t, Gfin' (vint a (τ n * u))) -
          (Ffin (a mt) - Ffin (a k0) - (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n)) +
          ((∑ l ∈ Finset.Ico k0 mt,
            ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))) -
          (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n)) := by
      dsimp only [Mdef]
      rw [hFcl_eq_t, hFcl_eq_s, hIntEq]
      simp only [Function.comp_apply, hFfin_eq]
      ring
    rw [hsplit, abs_mul]
    have hinner : |((Ffin (vint a (τ n * (t : ℝ))) - Ffin (vint a (τ n * (s : ℝ))) -
            ∫ u in (s : ℝ)..t, Gfin' (vint a (τ n * u))) -
          (Ffin (a mt) - Ffin (a k0) - (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n)) +
          ((∑ l ∈ Finset.Ico k0 mt,
            ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))) -
          (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n)| ≤
        (2 * (t : ℝ) + 5) * ε +
          (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n := by
      have h1 := abs_add_le
        ((Ffin (vint a (τ n * (t : ℝ))) - Ffin (vint a (τ n * (s : ℝ))) -
          ∫ u in (s : ℝ)..t, Gfin' (vint a (τ n * u))) -
          (Ffin (a mt) - Ffin (a k0) - (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n))
        ((∑ l ∈ Finset.Ico k0 mt,
          ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))) -
          (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n)
      have hsum_eq : (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l) / τ n) =
          (∑ l ∈ Finset.Ico k0 mt, Gfin' (a l)) / τ n := (Finset.sum_div _ _ _).symm
      rw [hsum_eq] at hdef0
      linarith
    exact mul_le_mul (hHB ω) hinner (abs_nonneg _) (norm_nonneg _)
  have hSumInt : Integrable (fun ω =>
      ∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l)))
      ((infMoranChain hα hlam n).pathLaw (z n)) :=
    integrable_finsetSum _ fun l _ =>
      ((infMoranChain hα hlam n).integrable_eval truncErr l (z n)).add
        ((infMoranChain hα hlam n).integrable_eval genErr l (z n))
  have hRhsInt : Integrable (fun ω => ‖h‖ * ((2 * (t : ℝ) + 5) * ε +
      (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n))
      ((infMoranChain hα hlam n).pathLaw (z n)) :=
    ((integrable_const _).add (hSumInt.div_const (τ n))).const_mul ‖h‖
  have hSumExp : (∫ ω, (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n
      ∂(infMoranChain hα hlam n).pathLaw (z n)) ≤
      |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R) + ε :=
    infMoranChain_truncErr_sum_le hα hlam hx0 n (z n) (hzM1 n) (hzM2 n) hR hC0 hkm
      (Nat.ceil_lt_add_one (by positivity)) hErr
  change |∫ ω, Mdef ω ∂(infMoranChain hα hlam n).pathLaw (z n)| ≤ _
  rw [hsub0]
  calc |∫ ω, (Mdef ω - H ω * ((Fcl ∘ Y n) (ω mt) - (Fcl ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt,
            ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l))))
        ∂(infMoranChain hα hlam n).pathLaw (z n)|
      ≤ ∫ ω, |Mdef ω - H ω * ((Fcl ∘ Y n) (ω mt) - (Fcl ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt,
            ((infMoranChain hα hlam n).expect (Fcl ∘ Y n) (ω l) - (Fcl ∘ Y n) (ω l)))|
        ∂(infMoranChain hα hlam n).pathLaw (z n) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ‖h‖ * ((2 * (t : ℝ) + 5) * ε +
          (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n)
        ∂(infMoranChain hα hlam n).pathLaw (z n) :=
        integral_mono_ae (hMint.sub hDint).abs hRhsInt hpt
    _ = ‖h‖ * ((2 * (t : ℝ) + 5) * ε +
          ∫ ω, (∑ l ∈ Finset.Ico k0 mt, (truncErr (ω l) + genErr (ω l))) / τ n
            ∂(infMoranChain hα hlam n).pathLaw (z n)) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hSumInt.div_const (τ n)),
          integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    _ ≤ ‖h‖ * ((2 * (t : ℝ) + 6) * ε + |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg h)
        linarith

noncomputable def infMoranPathLaw {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) (n : ℕ) :
    ProbabilityMeasure C(ℝ≥0, ℕ → ℝ) :=
  ⟨((infMoranChain hα hlam n).pathLaw (z n)).map fun ω =>
      vecPath ((infMoranN α lam n : ℝ) ^ 2) fun m =>
        embedFreq (infMoranK n) (infMoranN α lam n) (ω m),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_infVecPath
        (fun v => embedFreq (infMoranK n) (infMoranN α lam n) v)
        ((infMoranN α lam n : ℝ) ^ 2)).aemeasurable).mpr inferInstance⟩

theorem infMoranChain_weakLimit_start_mem {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (_hx0 : x0 ∈ infiniteSimplex)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzLim : Tendsto (fun n => embedFreq (infMoranK n) (infMoranN α lam n) (z n)) atTop (𝓝 x0))
    (hzM1 : ∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0)
    (P : ProbabilityMeasure C(ℝ≥0, ℕ → ℝ)) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hWeak : Tendsto (infMoranPathLaw hα hlam z ∘ ψ) atTop (𝓝 P)) :
    (∀ᵐ w ∂(P : Measure C(ℝ≥0, ℕ → ℝ)), w 0 = x0) ∧
      (∀ᵐ w ∂(P : Measure C(ℝ≥0, ℕ → ℝ)), ∀ t : ℝ≥0, w t ∈ infiniteSimplex) := by
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let τ : ℕ → ℝ := fun n => (infMoranN α lam n : ℝ) ^ 2
  let Y : ∀ n, (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
    fun n v => embedFreq (infMoranK n) (infMoranN α lam n) v
  let μ : ℕ → ProbabilityMeasure E := infMoranPathLaw hα hlam z
  have hInitialFinite (n : ℕ) : (μ n).map (fun w : E => w 0) = diracProba (Y n (z n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (((infMoranChain hα hlam n).pathLaw (z n)).map
      (fun ω => vecPath (τ n) fun m => Y n (ω m))).map (fun w : E => w 0) = _
    rw [Measure.map_map (continuous_eval_const 0).measurable
      (measurable_infVecPath (Y n) (τ n))]
    have hae : (fun ω => (vecPath (τ n) fun m => Y n (ω m)) 0) =ᵐ[(infMoranChain hα hlam n).pathLaw
        (z n)] fun _ => Y n (z n) := by
      filter_upwards [(infMoranChain hα hlam n).ae_eval_zero (z n)] with ω hω
      ext k
      simp only [vecPath_apply, vint, NNReal.coe_zero, mul_zero,
        interpolate_of_nonpos _ le_rfl, hω]
    change Measure.map (fun ω => (vecPath (τ n) fun m => Y n (ω m)) 0)
      ((infMoranChain hα hlam n).pathLaw (z n)) = _
    rw [Measure.map_congr hae, Measure.map_const]
    simp [diracProba]
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (μ ∘ ψ) P hWeak (continuous_eval_const (0 : ℝ≥0))
  have hDirac : Tendsto (fun n => (μ (ψ n)).map (fun w : E => w 0)) atTop (𝓝 (diracProba x0)) := by
    simp_rw [hInitialFinite]
    exact (continuous_diracProba.tendsto _).comp (hzLim.comp hψ.tendsto_atTop)
  have hStart : ∀ᵐ w ∂(P : Measure E), w 0 = x0 := by
    have hInitial := tendsto_nhds_unique hPush hDirac
    have hAE : ∀ᵐ v ∂(P.map (fun w : E => w 0) : Measure (ℕ → ℝ)), v = x0 := by
      rw [hInitial]
      exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
    exact ae_of_ae_map (continuous_eval_const 0).aemeasurable hAE
  have hNonneg : ∀ᵐ w ∂(P : Measure E), ∀ (t : ℝ≥0) (k : ℕ), 0 ≤ w t k := by
    let EN : Set E := {w | ∀ (t : ℝ≥0) (k : ℕ), 0 ≤ w t k}
    have hENc : IsClosed EN := by
      have : EN = ⋂ t : ℝ≥0, ⋂ k : ℕ, {w : E | 0 ≤ w t k} := by ext w; simp [EN]
      rw [this]
      exact isClosed_iInter fun t => isClosed_iInter fun k =>
        isClosed_le continuous_const ((continuous_apply k).comp (continuous_eval_const t))
    have hfin (n : ℕ) : (μ n : Measure E) EN = 1 := by
      change (((infMoranChain hα hlam n).pathLaw (z n)).map
        (fun ω => vecPath (τ n) fun m => Y n (ω m))) EN = 1
      rw [Measure.map_apply (measurable_infVecPath (Y n) (τ n)) hENc.measurableSet]
      have hpre : (fun ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1) =>
          vecPath (τ n) fun m => Y n (ω m)) ⁻¹' EN = Set.univ := by
        apply Set.eq_univ_of_forall
        intro ω t k
        exact (vint_mem_cube (fun m => infiniteSimplex_subset_cube
          (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω m))) _ k
          (Set.mem_univ k)).1
      rw [hpre, measure_univ]
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hENc
    have hconst : (atTop.limsup fun n => ((μ ∘ ψ) n : Measure E) EN) = 1 := by
      simp only [Function.comp_apply, hfin]
      exact limsup_const 1
    rw [hconst] at hp
    exact (mem_ae_iff_prob_eq_one hENc.measurableSet).mpr (one_le_prob_iff.mp hp)
  have hSumLeOne : ∀ᵐ w ∂(P : Measure E), ∀ (t : ℝ≥0) (L : ℕ), ∑ k ∈ range L, w t k ≤ 1 := by
    let ES (L : ℕ) : Set E := {w | ∀ t : ℝ≥0, ∑ k ∈ range L, w t k ≤ 1}
    have hESc (L : ℕ) : IsClosed (ES L) := by
      have : ES L = ⋂ t : ℝ≥0, {w : E | ∑ k ∈ range L, w t k ≤ 1} := by ext w; simp [ES]
      rw [this]
      exact isClosed_iInter fun t => isClosed_le
        (continuous_finsetSum (range L) fun k _ =>
          (continuous_apply k).comp (continuous_eval_const t)) continuous_const
    have hEach (L : ℕ) : ∀ᵐ w ∂(P : Measure E), ∀ t : ℝ≥0, ∑ k ∈ range L, w t k ≤ 1 := by
      have hfin (n : ℕ) : (μ n : Measure E) (ES L) = 1 := by
        change (((infMoranChain hα hlam n).pathLaw (z n)).map
          (fun ω => vecPath (τ n) fun m => Y n (ω m))) (ES L) = 1
        rw [Measure.map_apply (measurable_infVecPath (Y n) (τ n)) (hESc L).measurableSet]
        have hpre : (fun ω : ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1) =>
            vecPath (τ n) fun m => Y n (ω m)) ⁻¹' ES L = Set.univ := by
          apply Set.eq_univ_of_forall
          intro ω t
          have hconv : Convex ℝ {y : ℕ → ℝ | ∑ k ∈ range L, y k ≤ 1} := by
            intro y₁ hy₁ y₂ hy₂ a b ha hb hab
            simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              sum_add_distrib, ← mul_sum] at hy₁ hy₂ ⊢
            nlinarith
          exact vint_mem hconv (fun m => infiniteSimplex_sum_range_le_one
            (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω m)) L) _
        rw [hpre, measure_univ]
      have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak (hESc L)
      have hconst : (atTop.limsup fun n => ((μ ∘ ψ) n : Measure E) (ES L)) = 1 := by
        simp only [Function.comp_apply, hfin]
        exact limsup_const 1
      rw [hconst] at hp
      exact (mem_ae_iff_prob_eq_one (hESc L).measurableSet).mpr (one_le_prob_iff.mp hp)
    filter_upwards [ae_all_iff.mpr hEach] with w hw t L
    exact hw L t
  have hMassOnBlock (T : ℕ) (R : ℕ) (hR : 1 ≤ R) :
      (P : Measure E) {w | ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∀ L : ℕ, 1 ≤ L → 1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k} ≥
      ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ)) := by
    let B (L : ℕ) : Set E :=
      {w | ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) → 1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k}
    have hBc (L : ℕ) : IsClosed (B L) := by
      have : B L = ⋂ t : ℝ≥0, ⋂ (_ : (t : ℝ) ≤ (T : ℝ)),
          {w : E | 1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k} := by
        ext w; simp [B]
      rw [this]
      exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const
        (continuous_finsetSum (range L) fun k _ =>
          (continuous_apply k).comp (continuous_eval_const t))
    let Ball : Set E := ⋂ L : ℕ, ⋂ (_ : 1 ≤ L), B L
    have hBallc : IsClosed Ball := isClosed_iInter fun L => isClosed_iInter fun _ => hBc L
    have hfin (n : ℕ) : ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ)) ≤
        (μ n : Measure E) Ball := by
      change _ ≤ (((infMoranChain hα hlam n).pathLaw (z n)).map
        (fun ω => vecPath (τ n) fun m => Y n (ω m))) Ball
      rw [Measure.map_apply (measurable_infVecPath (Y n) (τ n)) hBallc.measurableSet]
      let M : ℕ := ⌈τ n * (T : ℝ)⌉₊ + 1
      let Good : Set (ℕ → Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) :=
        {ω | ∀ l ≤ M, meanLoad (Y n (ω l)) ≤ (R : ℝ)}
      have hsub : Good ⊆ (fun ω => vecPath (τ n) fun m => Y n (ω m)) ⁻¹' Ball := by
        intro ω hω
        simp only [Set.mem_preimage, Ball, Set.mem_iInter, B]
        intro L hL t ht
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        have hstep_le (m : ℕ) (hm : m ≤ M) :
            1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, Y n (ω m) k := by
          have hx := embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) (ω m)
          have hR' := hω m hm
          have htail : (L : ℝ) * (1 - ∑ k ∈ range L, Y n (ω m) k) ≤ meanLoad (Y n (ω m)) := by
            have h1 := (hasSum_nat_add_iff' (f := Y n (ω m)) L).mpr hx.2
            have h2s : Summable (fun k : ℕ => (k : ℝ) * Y n (ω m) k) :=
              summable_of_ne_finset_zero (s := range (infMoranK n + 1)) fun k hk => by
                simp only [Finset.mem_range, not_lt] at hk
                simp only [Y, embedFreq, not_lt.mpr hk, ↓reduceDIte, mul_zero]
            have h2 := (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) * Y n (ω m) k) L).mpr
              h2s.hasSum
            have h3 : (L : ℝ) * (1 - ∑ k ∈ range L, Y n (ω m) k) =
                ∑' k : ℕ, (L : ℝ) * Y n (ω m) (k + L) := by
              rw [← (h1.mul_left (L : ℝ)).tsum_eq]
            rw [h3]
            have h4 : (∑' k : ℕ, (L : ℝ) * Y n (ω m) (k + L)) ≤
                ∑' k : ℕ, ((k + L : ℕ) : ℝ) * Y n (ω m) (k + L) := by
              refine (h1.mul_left (L : ℝ)).summable.tsum_le_tsum (fun k => ?_) h2.summable
              have hLk : (L : ℝ) ≤ ((k + L : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left L k
              exact mul_le_mul_of_nonneg_right hLk (hx.1 _)
            have hhead : 0 ≤ ∑ k ∈ range L, (k : ℝ) * Y n (ω m) k :=
              sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (hx.1 k)
            dsimp only [meanLoad]
            linarith [h2.tsum_eq]
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
          rw [le_div_iff₀' hLpos]
          linarith
        have hu : 0 ≤ τ n * (t : ℝ) := mul_nonneg (sq_nonneg _) t.coe_nonneg
        have hfl : ⌊τ n * (t : ℝ)⌋₊ + 1 ≤ M := by
          have h1 : (⌊τ n * (t : ℝ)⌋₊ : ℝ) ≤ τ n * (t : ℝ) := Nat.floor_le hu
          have h2 : τ n * (t : ℝ) ≤ τ n * (T : ℝ) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
          have h3 : τ n * (T : ℝ) ≤ (⌈τ n * (T : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have h4 : ⌊τ n * (t : ℝ)⌋₊ ≤ ⌈τ n * (T : ℝ)⌉₊ := by
            exact_mod_cast (h1.trans (h2.trans h3))
          dsimp only [M]; omega
        have hθ0 : 0 ≤ τ n * (t : ℝ) - (⌊τ n * (t : ℝ)⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hu)
        have hθ1 : τ n * (t : ℝ) - (⌊τ n * (t : ℝ)⌋₊ : ℝ) ≤ 1 := by
          linarith [Nat.lt_floor_add_one (τ n * (t : ℝ))]
        have hlin : ∑ k ∈ range L, (vecPath (τ n) fun m => Y n (ω m)) t k =
            (1 - (τ n * (t : ℝ) - (⌊τ n * (t : ℝ)⌋₊ : ℝ))) *
              (∑ k ∈ range L, Y n (ω ⌊τ n * (t : ℝ)⌋₊) k) +
            (τ n * (t : ℝ) - (⌊τ n * (t : ℝ)⌋₊ : ℝ)) *
              (∑ k ∈ range L, Y n (ω (⌊τ n * (t : ℝ)⌋₊ + 1)) k) := by
          simp_rw [vecPath_apply, vint, interpolate_eq_floor _ hu]
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun k _ => by ring
        rw [hlin]
        nlinarith [hstep_le _ (by omega : ⌊τ n * (t : ℝ)⌋₊ ≤ M), hstep_le _ hfl]
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
      have hville := finChain_measureReal_exists_gt_le (infMoranChain hα hlam n)
        (V := fun v => meanLoad (Y n v))
        (fun v => meanLoad_nonneg (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam n) v).1)
        (div_nonneg hlam (sq_nonneg _)) hRpos
        (fun v => infMoranChain_meanLoad_drift_le hα hlam n v) M (z n)
      have hτ4 : (4 : ℝ) ≤ τ n := by
        have h2 : (2 : ℝ) ≤ (infMoranN α lam n : ℝ) := by exact_mod_cast two_le_infMoranN α lam n
        dsimp only [τ]; nlinarith
      have hMle : (M : ℝ) / τ n ≤ (T : ℝ) + 1 := by
        have hlt : (⌈τ n * (T : ℝ)⌉₊ : ℝ) < τ n * (T : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        rw [div_le_iff₀ (by linarith)]
        have hMcast : (M : ℝ) = (⌈τ n * (T : ℝ)⌉₊ : ℝ) + 1 := by dsimp [M]; push_cast; ring
        nlinarith
      have hbad : ((infMoranChain hα hlam n).pathLaw (z n)).real
          {ω | ∃ l ≤ M, (R : ℝ) < meanLoad (Y n (ω l))} ≤
          (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ) := by
        rw [le_div_iff₀' hRpos]
        have h1 : (M : ℝ) * (lam / τ n) = lam * ((M : ℝ) / τ n) := by ring
        nlinarith [hzM1 n]
      have hcompl : Goodᶜ = {ω | ∃ l ≤ M, (R : ℝ) < meanLoad (Y n (ω l))} := by
        ext ω; simp [Good]
      have hGm : MeasurableSet Good := by
        have : Good = ⋂ l ∈ range (M + 1), {ω | meanLoad (Y n (ω l)) ≤ (R : ℝ)} := by
          ext ω; simp [Good]
        rw [this]
        exact MeasurableSet.biInter (countable_toSet _) fun l _ =>
          measurableSet_le ((Measurable.of_discrete (f := fun v => meanLoad (Y n v))).comp
            (measurable_pi_apply l)) measurable_const
      have hGreal : 1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ) ≤
          ((infMoranChain hα hlam n).pathLaw (z n)).real Good := by
        have h1 := measureReal_compl (μ := (infMoranChain hα hlam n).pathLaw (z n)) hGm
        have huniv : ((infMoranChain hα hlam n).pathLaw (z n)).real Set.univ = 1 := by
          rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
        rw [huniv, hcompl] at h1
        linarith
      calc ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ))
          ≤ ENNReal.ofReal (((infMoranChain hα hlam n).pathLaw (z n)).real Good) :=
            ENNReal.ofReal_le_ofReal hGreal
        _ = (infMoranChain hα hlam n).pathLaw (z n) Good := by
            rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ (infMoranChain hα hlam n).pathLaw (z n)
              ((fun ω => vecPath (τ n) fun m => Y n (ω m)) ⁻¹' Ball) :=
            measure_mono hsub
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hBallc
    have hconst : ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ)) ≤
        atTop.limsup fun n => ((μ ∘ ψ) n : Measure E) Ball := by
      have : ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ)) =
          atTop.limsup fun _ : ℕ =>
            ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / (R : ℝ)) :=
        (limsup_const _).symm
      rw [this]
      exact limsup_le_limsup (Eventually.of_forall fun n => hfin (ψ n))
        (by isBoundedDefault) (by isBoundedDefault)
    have hset : {w : E | ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
        ∀ L : ℕ, 1 ≤ L → 1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k} = Ball := by
      ext w; simp only [Ball, B, mem_iInter, mem_ofPred_eq]; tauto
    rw [hset]
    exact hconst.trans hp
  have hMem : ∀ᵐ w ∂(P : Measure E), ∀ t : ℝ≥0, w t ∈ infiniteSimplex := by
    have hblock (T : ℕ) : ∀ᵐ w ∂(P : Measure E),
        ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
          ∃ R : ℕ, 1 ≤ R ∧ ∀ L : ℕ, 1 ≤ L → 1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k := by
      let A (R : ℕ) : Set E :=
        {w | ∀ t : ℝ≥0, (t : ℝ) ≤ (T : ℝ) →
          ∀ L : ℕ, 1 ≤ L → 1 - (R : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k}
      let U : Set E := ⋃ R : ℕ, A (R + 1)
      have hAm (R : ℕ) : MeasurableSet (A (R + 1)) := by
        have hcl : IsClosed (A (R + 1)) := by
          have : A (R + 1) = ⋂ t : ℝ≥0, ⋂ (_ : (t : ℝ) ≤ (T : ℝ)), ⋂ L : ℕ, ⋂ (_ : 1 ≤ L),
              {w : E | 1 - ((R + 1 : ℕ) : ℝ) / (L : ℝ) ≤ ∑ k ∈ range L, w t k} := by
            ext w; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
          rw [this]
          exact isClosed_iInter fun t => isClosed_iInter fun _ =>
            isClosed_iInter fun L => isClosed_iInter fun _ =>
              isClosed_le continuous_const (continuous_finsetSum (range L) fun k _ =>
                (continuous_apply k).comp (continuous_eval_const t))
        exact hcl.measurableSet
      have hU1 : (P : Measure E) U = 1 := by
        apply le_antisymm prob_le_one
        have hlim : Tendsto (fun R : ℕ =>
            ENNReal.ofReal (1 - (meanLoad x0 + lam * ((T : ℝ) + 1)) / ((R + 1 : ℕ) : ℝ)))
            atTop (𝓝 (ENNReal.ofReal 1)) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hdiv : Tendsto (fun R : ℕ =>
              (meanLoad x0 + lam * ((T : ℝ) + 1)) / ((R + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
        rw [ENNReal.ofReal_one] at hlim
        refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun R => ?_
        exact (hMassOnBlock T (R + 1) (Nat.succ_pos R)).trans
          (measure_mono (subset_iUnion (fun r : ℕ => A (r + 1)) R))
      have haeU : ∀ᵐ w ∂(P : Measure E), w ∈ U :=
        (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hAm)).mpr hU1
      filter_upwards [haeU] with w hw t ht
      obtain ⟨R, hR⟩ := mem_iUnion.mp hw
      exact ⟨R + 1, Nat.succ_pos R, hR t ht⟩
    filter_upwards [hNonneg, hSumLeOne, ae_all_iff.mpr hblock] with w hnn hle hbl t
    refine ⟨fun k => hnn t k, ?_⟩
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => hnn t k)]
    obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
    obtain ⟨R, _, hR⟩ := hbl T t hT
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun L : ℕ => 1 - (R : ℝ) / (L : ℝ))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ (Eventually.of_forall fun (L : ℕ) => hle t L)
    · have hdiv : Tendsto (fun L : ℕ => (R : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    · filter_upwards [eventually_ge_atTop 1] with L hL
      exact hR L hL
  exact ⟨hStart, hMem⟩

theorem infMoranChain_weakLimit_moments {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM1 : ∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0)
    (hzM2 : ∀ n, secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ secondLoad x0)
    (P : ProbabilityMeasure C(ℝ≥0, ℕ → ℝ)) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hWeak : Tendsto (infMoranPathLaw hα hlam z ∘ ψ) atTop (𝓝 P))
    (hMem : ∀ᵐ w ∂(P : Measure C(ℝ≥0, ℕ → ℝ)), ∀ t : ℝ≥0, w t ∈ infiniteSimplex) :
    (∀ t : ℝ≥0, ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * w t k))
        ∂(P : Measure C(ℝ≥0, ℕ → ℝ)) ≤ ENNReal.ofReal (meanLoad x0 + lam * (t : ℝ))) ∧
    (∀ t : ℝ≥0, ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k))
        ∂(P : Measure C(ℝ≥0, ℕ → ℝ)) ≤
      ENNReal.ofReal (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) +
        lam ^ 2 * (t : ℝ) ^ 2)) := by
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let τ : ℕ → ℝ := fun n => (infMoranN α lam n : ℝ) ^ 2
  let Y : ∀ n, (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
    fun n v => embedFreq (infMoranK n) (infMoranN α lam n) v
  let μ : ℕ → ProbabilityMeasure E := infMoranPathLaw hα hlam z
  have hNt : Tendsto (fun n => (infMoranN α lam n : ℝ)) atTop atTop := infMoranN_tendsto_atTop α lam
  have hτ : Tendsto τ atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hNt
  have hMomentBound (p : ℕ) (hp : p = 1 ∨ p = 2) (t : ℝ≥0) :
      let bound : ℝ :=
        if p = 1 then meanLoad x0 + lam * (t : ℝ)
        else secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) + lam ^ 2 * (t : ℝ) ^ 2
      ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p * w t k)) ∂(P : Measure E) ≤
        ENNReal.ofReal bound := by
    intro bound
    let S (L : ℕ) (w : E) : ℝ := ∑ k ∈ range L, (k : ℝ) ^ p * clampUnit (w t k)
    have hSc (L : ℕ) : Continuous (S L) :=
      continuous_finsetSum (range L) fun k _ =>
        continuous_const.mul (continuous_clampUnit.comp ((continuous_apply k).comp
          (continuous_eval_const t)))
    have hSb (L : ℕ) (w : E) : ‖S L w‖ ≤ ∑ k ∈ range L, (k : ℝ) ^ p := by
      have h0 : 0 ≤ S L w := sum_nonneg fun k _ =>
        mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) (clampUnit_mem _).1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (clampUnit_mem _).2
        (pow_nonneg (Nat.cast_nonneg k) p)).trans_eq (mul_one _)
    let Sbcf (L : ℕ) : E →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (S L) (hSc L)
        (∑ k ∈ range L, (k : ℝ) ^ p) (hSb L)
    have hS_le (L : ℕ) : (∫ w, Sbcf L w ∂(P : Measure E)) ≤ bound := by
      have htend : Tendsto (fun n => ∫ w, Sbcf L w ∂((μ (ψ n)) : Measure E)) atTop
          (𝓝 (∫ w, Sbcf L w ∂(P : Measure E))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) (Sbcf L)
      let err (n : ℕ) : ℝ :=
        if p = 1 then lam / τ n
        else (2 * lam * meanLoad x0 + lam) / τ n +
          lam ^ 2 * (2 * (t : ℝ) / τ n + 1 / (τ n) ^ 2)
      have herr : Tendsto (fun n => bound + err (ψ n)) atTop (𝓝 bound) := by
        have hinv : Tendsto (fun n => (τ (ψ n))⁻¹) atTop (𝓝 0) :=
          (hτ.comp hψ.tendsto_atTop).inv_tendsto_atTop
        have hinv2 : Tendsto (fun n => ((τ (ψ n)) ^ 2)⁻¹) atTop (𝓝 0) :=
          ((tendsto_pow_atTop two_ne_zero).comp (hτ.comp hψ.tendsto_atTop)).inv_tendsto_atTop
        have h0 : Tendsto (fun n => err (ψ n)) atTop (𝓝 0) := by
          dsimp only [err]
          split_ifs
          · simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul lam
          · have h1 := hinv.const_mul (2 * lam * meanLoad x0 + lam)
            have h2 := (hinv.const_mul (2 * (t : ℝ))).add hinv2
            have h3 := h2.const_mul (lam ^ 2)
            simpa only [div_eq_mul_inv, one_mul, mul_zero, add_zero] using h1.add h3
        simpa only [add_zero] using tendsto_const_nhds.add h0
      refine le_of_tendsto_of_tendsto' htend herr fun n => ?_
      let k := ψ n
      have hmap : ∫ w, Sbcf L w ∂((μ k) : Measure E) =
          ∫ ω, S L (vecPath (τ k) fun m => Y k (ω m))
            ∂(infMoranChain hα hlam k).pathLaw (z k) := by
        change ∫ w, Sbcf L w ∂(((infMoranChain hα hlam k).pathLaw (z k)).map
          fun ω => vecPath (τ k) fun m => Y k (ω m)) = _
        rw [integral_map (measurable_infVecPath (Y k) (τ k)).aemeasurable
          (Sbcf L).continuous.aestronglyMeasurable]
        rfl
      rw [hmap]
      let m := ⌊τ k * (t : ℝ)⌋₊
      have hu : 0 ≤ τ k * (t : ℝ) := mul_nonneg (sq_nonneg _) t.coe_nonneg
      let θ : ℝ := τ k * (t : ℝ) - (m : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hu)
      have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one (τ k * (t : ℝ))]
      have hpt (ω : ℕ → Fin (infMoranN α lam k) → Fin (infMoranK k + 1)) :
          S L (vecPath (τ k) fun r => Y k (ω r)) ≤
            (1 - θ) * (∑ j : Fin (infMoranK k + 1), (j.val : ℝ) ^ p *
              finLoadFreq (infMoranK k) (infMoranN α lam k) (ω m) j) +
            θ * (∑ j : Fin (infMoranK k + 1), (j.val : ℝ) ^ p *
              finLoadFreq (infMoranK k) (infMoranN α lam k) (ω (m + 1)) j) := by
        have hcl (j : ℕ) : clampUnit ((vecPath (τ k) fun r => Y k (ω r)) t j) =
            (1 - θ) * Y k (ω m) j + θ * Y k (ω (m + 1)) j := by
          rw [vecPath_apply, clampUnit_of_mem (vint_mem_cube (fun r => infiniteSimplex_subset_cube
            (embedFreq_mem_infiniteSimplex (infMoranN_pos α lam k) (ω r))) _ j
            (Set.mem_univ j)),
            vint, interpolate_eq_floor _ hu]
          dsimp only [m, θ]
          ring
        have hsum_le (v : Fin (infMoranN α lam k) → Fin (infMoranK k + 1)) :
            ∑ j ∈ range L, (j : ℝ) ^ p * Y k v j ≤
              ∑ j : Fin (infMoranK k + 1), (j.val : ℝ) ^ p *
                finLoadFreq (infMoranK k) (infMoranN α lam k) v j := by
          have h1 : (∑ j : Fin (infMoranK k + 1), (j.val : ℝ) ^ p *
              finLoadFreq (infMoranK k) (infMoranN α lam k) v j) =
              ∑ j ∈ range (infMoranK k + 1), (j : ℝ) ^ p * Y k v j := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) ^ p * Y k v j) (infMoranK k + 1)]
            exact sum_congr rfl fun j _ => by
              simp only [Y, embedFreq, j.is_lt, ↓reduceDIte, Fin.eta]
          rw [h1]
          rcases le_total L (infMoranK k + 1) with hL | hL
          · exact sum_le_sum_of_subset_of_nonneg (range_mono hL) fun j _ _ =>
              mul_nonneg (pow_nonneg (Nat.cast_nonneg j) p)
                ((embedFreq_mem_infiniteSimplex (infMoranN_pos α lam k) v).1 j)
          · rw [← sum_subset (range_mono hL)]
            intro j _ hj
            simp only [Finset.mem_range, not_lt] at hj
            simp only [Y, embedFreq, not_lt.mpr hj, ↓reduceDIte, mul_zero]
        dsimp only [S]
        simp_rw [hcl, mul_add, sum_add_distrib, ← mul_assoc]
        have hlin1 : (∑ j ∈ range L, (j : ℝ) ^ p * (1 - θ) * Y k (ω m) j) =
            (1 - θ) * ∑ j ∈ range L, (j : ℝ) ^ p * Y k (ω m) j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        have hlin2 : (∑ j ∈ range L, (j : ℝ) ^ p * θ * Y k (ω (m + 1)) j) =
            θ * ∑ j ∈ range L, (j : ℝ) ^ p * Y k (ω (m + 1)) j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        rw [hlin1, hlin2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hsum_le _) (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left (hsum_le _) hθ0)
      let F (v : Fin (infMoranN α lam k) → Fin (infMoranK k + 1)) : ℝ :=
        ∑ j : Fin (infMoranK k + 1), (j.val : ℝ) ^ p *
          finLoadFreq (infMoranK k) (infMoranN α lam k) v j
      have hiL : Integrable (fun ω => S L (vecPath (τ k) fun r => Y k (ω r)))
          ((infMoranChain hα hlam k).pathLaw (z k)) :=
        Integrable.of_bound
          (((Sbcf L).continuous.measurable.comp
            (measurable_infVecPath (Y k) (τ k))).aestronglyMeasurable) ‖Sbcf L‖
          (Eventually.of_forall fun ω => (Sbcf L).norm_coe_le_norm _)
      have hi1 := ((infMoranChain hα hlam k).integrable_eval F m (z k)).const_mul (1 - θ)
      have hi2 := ((infMoranChain hα hlam k).integrable_eval F (m + 1) (z k)).const_mul θ
      have hmono := integral_mono hiL (hi1.fun_add hi2) hpt
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        (infMoranChain hα hlam k).integral_eval m F (z k),
        (infMoranChain hα hlam k).integral_eval (m + 1) F (z k)] at hmono
      have hτpos : 0 < τ k := sq_pos_of_pos (Nat.cast_pos.mpr (infMoranN_pos α lam k))
      have hm_le : (m : ℝ) / τ k ≤ (t : ℝ) := by
        rw [div_le_iff₀ hτpos, mul_comm]; exact Nat.floor_le hu
      have hm1_le : ((m + 1 : ℕ) : ℝ) / τ k ≤ (t : ℝ) + 1 / τ k := by
        rw [show ((m + 1 : ℕ) : ℝ) / τ k = (m : ℝ) / τ k + 1 / τ k by push_cast; ring]
        linarith
      rcases hp with rfl | rfl
      · have hFeq : F = fun v => meanLoad (Y k v) := by
          ext v; simp only [F, Y, pow_one, meanLoad_embedFreq]
        rw [hFeq] at hmono
        have h1 := infMoranChain_expectN_meanLoad_le hα hlam k m (z k)
        have h2' := infMoranChain_expectN_meanLoad_le hα hlam k (m + 1) (z k)
        dsimp only [bound, err]
        simp only [↓reduceIte]
        have h1' : (infMoranChain hα hlam k).expectN m (fun v => meanLoad (Y k v)) (z k) ≤
            meanLoad x0 + lam * (t : ℝ) + lam / τ k := by
          have : lam * (m : ℝ) / τ k = lam * ((m : ℝ) / τ k) := by ring
          nlinarith [hzM1 k, div_nonneg hlam hτpos.le]
        have h2'' : (infMoranChain hα hlam k).expectN (m + 1) (fun v => meanLoad (Y k v)) (z k) ≤
            meanLoad x0 + lam * (t : ℝ) + lam / τ k := by
          have : lam * ((m + 1 : ℕ) : ℝ) / τ k = lam * (((m + 1 : ℕ) : ℝ) / τ k) := by ring
          nlinarith [hzM1 k, show lam * ((t : ℝ) + 1 / τ k) = lam * (t : ℝ) + lam / τ k by ring]
        nlinarith
      · have hFeq : F = fun v => secondLoad (Y k v) := by
          ext v; simp only [F, Y, secondLoad_embedFreq]
        rw [hFeq] at hmono
        have h1 := infMoranChain_expectN_secondLoad_le hα hlam k m (z k)
        have h2' := infMoranChain_expectN_secondLoad_le hα hlam k (m + 1) (z k)
        dsimp only [bound, err]
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        have hc1 : 0 ≤ 2 * lam * meanLoad x0 + lam :=
          add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam) (meanLoad_nonneg hx0.1)) hlam
        have h1' : (infMoranChain hα hlam k).expectN m (fun v => secondLoad (Y k v)) (z k) ≤
            secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) + lam ^ 2 * (t : ℝ) ^ 2 +
            ((2 * lam * meanLoad x0 + lam) / τ k +
              lam ^ 2 * (2 * (t : ℝ) / τ k + 1 / (τ k) ^ 2)) := by
          have hm0 : 0 ≤ (m : ℝ) / τ k := div_nonneg (Nat.cast_nonneg m) hτpos.le
          have hsq : ((m : ℝ) / τ k) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ hm0 hm_le 2
          have hmul : (2 * lam * meanLoad (Y k (z k)) + lam) * ((m : ℝ) / τ k) ≤
              (2 * lam * meanLoad x0 + lam) * (t : ℝ) :=
            mul_le_mul
              (by linarith [mul_le_mul_of_nonneg_left (hzM1 k) (mul_nonneg zero_le_two hlam)])
              hm_le hm0 hc1
          have herr0 : 0 ≤ (2 * lam * meanLoad x0 + lam) / τ k +
              lam ^ 2 * (2 * (t : ℝ) / τ k + 1 / (τ k) ^ 2) := by positivity
          nlinarith [hzM2 k, sq_nonneg lam]
        have h2'' : (infMoranChain hα hlam k).expectN (m + 1) (fun v => secondLoad (Y k v)) (z k) ≤
            secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) + lam ^ 2 * (t : ℝ) ^ 2 +
            ((2 * lam * meanLoad x0 + lam) / τ k +
              lam ^ 2 * (2 * (t : ℝ) / τ k + 1 / (τ k) ^ 2)) := by
          have hm0 : 0 ≤ ((m + 1 : ℕ) : ℝ) / τ k := div_nonneg (Nat.cast_nonneg _) hτpos.le
          have hsq : (((m + 1 : ℕ) : ℝ) / τ k) ^ 2 ≤ ((t : ℝ) + 1 / τ k) ^ 2 :=
            pow_le_pow_left₀ hm0 hm1_le 2
          have hmul : (2 * lam * meanLoad (Y k (z k)) + lam) * (((m + 1 : ℕ) : ℝ) / τ k) ≤
              (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1 / τ k) :=
            mul_le_mul
              (by linarith [mul_le_mul_of_nonneg_left (hzM1 k) (mul_nonneg zero_le_two hlam)])
              hm1_le hm0 hc1
          have hexp : ((t : ℝ) + 1 / τ k) ^ 2 =
              (t : ℝ) ^ 2 + (2 * (t : ℝ) / τ k + 1 / (τ k) ^ 2) := by ring
          have hexp2 : (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1 / τ k) =
              (2 * lam * meanLoad x0 + lam) * (t : ℝ) + (2 * lam * meanLoad x0 + lam) / τ k := by
            ring
          nlinarith [hzM2 k, sq_nonneg lam]
        nlinarith
    have hL_enn (L : ℕ) : ∫⁻ w, ENNReal.ofReal (S L w) ∂(P : Measure E) ≤ ENNReal.ofReal bound := by
      have hnn : ∀ w, 0 ≤ Sbcf L w := fun w => by
        change 0 ≤ S L w
        exact sum_nonneg fun k _ =>
          mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) (clampUnit_mem _).1
      change ∫⁻ w, ENNReal.ofReal (Sbcf L w) ∂(P : Measure E) ≤ ENNReal.ofReal bound
      rw [← ofReal_integral_eq_lintegral_ofReal ((Sbcf L).integrable _) (Eventually.of_forall hnn)]
      exact ENNReal.ofReal_le_ofReal (hS_le L)
    have hmono : Monotone fun L : ℕ => fun w : E => ENNReal.ofReal (S L w) := by
      intro L₁ L₂ hL w
      refine ENNReal.ofReal_le_ofReal ?_
      exact sum_le_sum_of_subset_of_nonneg (range_mono hL) fun k _ _ =>
        mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) (clampUnit_mem _).1
    have hsup_le : (∫⁻ w, ⨆ L : ℕ, ENNReal.ofReal (S L w) ∂(P : Measure E)) ≤
        ENNReal.ofReal bound := by
      rw [lintegral_iSup (f := fun L w => ENNReal.ofReal (S L w))
        (fun L => (ENNReal.continuous_ofReal.comp (hSc L)).measurable) hmono]
      exact iSup_le hL_enn
    refine le_trans ?_ hsup_le
    refine lintegral_mono_ae ?_
    filter_upwards [hMem] with w hw
    have hcl (k : ℕ) : clampUnit (w t k) = w t k :=
      clampUnit_of_mem (infiniteSimplex_subset_cube (hw t) k (Set.mem_univ k))
    have hnn (k : ℕ) : 0 ≤ (k : ℝ) ^ p * w t k :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) ((hw t).1 k)
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun L => ?_
    refine le_iSup_of_le L (le_of_eq ?_)
    dsimp only [S]
    simp_rw [hcl]
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k).symm
  have hM1_bound : ∀ t : ℝ≥0,
      ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * w t k)) ∂(P : Measure E) ≤
        ENNReal.ofReal (meanLoad x0 + lam * (t : ℝ)) := by
    intro t
    simpa only [pow_one, ↓reduceIte] using hMomentBound 1 (Or.inl rfl) t
  have hM2_bound : ∀ t : ℝ≥0,
      ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) ∂(P : Measure E) ≤
        ENNReal.ofReal (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) +
          lam ^ 2 * (t : ℝ) ^ 2) := by
    intro t
    simpa only [OfNat.ofNat_ne_one, ↓reduceIte] using hMomentBound 2 (Or.inr rfl) t
  exact ⟨hM1_bound, hM2_bound⟩

theorem infMoranChain_weakLimit_martingale {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex)
    (z : ∀ n : ℕ, Fin (infMoranN α lam n) → Fin (infMoranK n + 1))
    (hzM1 : ∀ n, meanLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ meanLoad x0)
    (hzM2 : ∀ n, secondLoad (embedFreq (infMoranK n) (infMoranN α lam n) (z n)) ≤ secondLoad x0)
    (P : ProbabilityMeasure C(ℝ≥0, ℕ → ℝ)) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hWeak : Tendsto (infMoranPathLaw hα hlam z ∘ ψ) atTop (𝓝 P))
    (hMem : ∀ᵐ w ∂(P : Measure C(ℝ≥0, ℕ → ℝ)), ∀ t : ℝ≥0, w t ∈ infiniteSimplex)
    (hM2_bound : ∀ t : ℝ≥0, ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k))
        ∂(P : Measure C(ℝ≥0, ℕ → ℝ)) ≤
      ENNReal.ofReal (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) +
        lam ^ 2 * (t : ℝ) ^ 2)) :
    ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
    ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
      (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
          MvPolynomial.eval (projFin K (w s)) f -
          ∫ u in (s : ℝ)..t, apInfGenerator α lam f (w u.toNNReal)) *
        h (fun j => w (r j)) ∂(P : Measure C(ℝ≥0, ℕ → ℝ))) = 0 := by
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let τ : ℕ → ℝ := fun n => (infMoranN α lam n : ℝ) ^ 2
  let Y : ∀ n, (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
    fun n v => embedFreq (infMoranK n) (infMoranN α lam n) v
  let μ : ℕ → ProbabilityMeasure E := infMoranPathLaw hα hlam z
  have hCluster : MapClusterPt P atTop μ := (hWeak.mapClusterPt).of_comp hψ.tendsto_atTop
  intro K f s t hst m r hr h
  let C2 : ℝ := secondLoad x0 + (2 * lam * meanLoad x0 + lam) * ((t : ℝ) + 1) +
    lam ^ 2 * ((t : ℝ) + 1) ^ 2
  have hC20 : 0 ≤ C2 := by
    dsimp only [C2]
    have h0 := secondLoad_nonneg hx0.1
    have h1 := meanLoad_nonneg hx0.1
    positivity
  let coeff (x : ℕ → ℝ) : ℝ :=
    ∑ g : Fin (K + 1), α * clampUnit (x g.val) *
      MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (x a.val)) (pderiv g f)
  let base (x : ℕ → ℝ) : ℝ :=
    (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
      clampUnit (x g.val) * ((if g = j then (1 : ℝ) else 0) - clampUnit (x j.val)) *
        MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (x a.val)) (pderiv g (pderiv j f))) +
    ∑ g : Fin (K + 1),
      (-α * (g.val : ℝ) * clampUnit (x g.val) +
        lam * ((if g.val = 0 then 0 else clampUnit (x (g.val - 1))) - clampUnit (x g.val))) *
        MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (x a.val)) (pderiv g f)
  have hcoeff_c : Continuous coeff :=
    continuous_finsetSum Finset.univ fun g _ =>
      (continuous_const.mul (continuous_clampUnit.comp (continuous_apply g.val))).mul
        ((MvPolynomial.continuous_eval _).comp (continuous_pi fun a =>
          continuous_clampUnit.comp (continuous_apply a.val)))
  have hbase_c : Continuous base := by
    refine (continuous_finsetSum Finset.univ fun g _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_clampUnit.comp (continuous_apply g.val)).mul
          (continuous_const.sub (continuous_clampUnit.comp (continuous_apply j.val)))).mul
          ((MvPolynomial.continuous_eval _).comp (continuous_pi fun a =>
            continuous_clampUnit.comp (continuous_apply a.val)))).add ?_
    refine continuous_finsetSum Finset.univ fun g _ => ?_
    have hprev : Continuous fun x : ℕ → ℝ =>
        if g.val = 0 then (0 : ℝ) else clampUnit (x (g.val - 1)) := by
      by_cases hg : g.val = 0
      · simp only [hg, ↓reduceIte]; exact continuous_const
      · simp only [hg, ↓reduceIte]; exact continuous_clampUnit.comp (continuous_apply (g.val - 1))
    exact ((continuous_const.mul (continuous_clampUnit.comp (continuous_apply g.val))).add
      (continuous_const.mul (hprev.sub (continuous_clampUnit.comp (continuous_apply g.val))))).mul
      ((MvPolynomial.continuous_eval _).comp (continuous_pi fun a =>
        continuous_clampUnit.comp (continuous_apply a.val)))
  have hgen_decomp : ∀ x ∈ infiniteSimplex,
      apInfGenerator α lam f x = base x + coeff x * meanLoad x := by
    intro x hx
    have hcl (k : ℕ) : clampUnit (x k) = x k :=
      clampUnit_of_mem (infiniteSimplex_subset_cube hx k (Set.mem_univ k))
    unfold apInfGenerator apInfDrift projFin
    dsimp only [base, coeff]
    simp_rw [hcl]
    simp only [Finset.sum_mul]
    rw [add_assoc]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => by ring
  obtain ⟨Bc, hBc⟩ := (isCompact_cube (G := ℕ)).exists_bound_of_continuousOn hcoeff_c.continuousOn
  have hBc_all (x : ℕ → ℝ) : |coeff x| ≤ |Bc| := by
    have heq : coeff x = coeff (clampVec x) := by
      simp only [coeff, clampVec, clampUnit_of_mem (clampUnit_mem _)]
    rw [heq]
    have h1 := hBc (clampVec x) (clampVec_mem x)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_abs_self Bc)
  obtain ⟨Bb, hBb⟩ := (isCompact_cube (G := ℕ)).exists_bound_of_continuousOn hbase_c.continuousOn
  have hBb_all (x : ℕ → ℝ) : |base x| ≤ |Bb| := by
    have heq : base x = base (clampVec x) := by
      simp only [base, clampVec, clampUnit_of_mem (clampUnit_mem _)]
    rw [heq]
    have h1 := hBb (clampVec x) (clampVec_mem x)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_abs_self Bb)
  let genT (R : ℝ) (L : ℕ) (x : ℕ → ℝ) : ℝ := base x + coeff x * meanLoadTrunc R L x
  have hgenT_c (R : ℝ) (L : ℕ) : Continuous (genT R L) :=
    hbase_c.add (hcoeff_c.mul (continuous_meanLoadTrunc R L))
  let Fcl (x : ℕ → ℝ) : ℝ := MvPolynomial.eval (fun a : Fin (K + 1) => clampUnit (x a.val)) f
  have hFcl_c : Continuous Fcl :=
    (MvPolynomial.continuous_eval f).comp (continuous_pi fun a =>
      continuous_clampUnit.comp (continuous_apply a.val))
  obtain ⟨Bf, hBf⟩ := (isCompact_cube (G := ℕ)).exists_bound_of_continuousOn hFcl_c.continuousOn
  have hBf_all (x : ℕ → ℝ) : |Fcl x| ≤ |Bf| := by
    have heq : Fcl x = Fcl (clampVec x) := by
      simp only [Fcl, clampVec, clampUnit_of_mem (clampUnit_mem _)]
    rw [heq]
    have h1 := hBf (clampVec x) (clampVec_mem x)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_abs_self Bf)
  let Φ (R : ℝ) (L : ℕ) (w : E) : ℝ :=
    (Fcl (w t) - Fcl (w s) - ∫ u in (s : ℝ)..t, genT R L (w u.toNNReal)) * h (fun j => w (r j))
  have hΦ_bcf (R : ℝ) (hR : 0 < R) (L : ℕ) : ∃ Ψ : E →ᵇ ℝ, ∀ w, Ψ w = Φ R L w := by
    have hgenT_b (x : ℕ → ℝ) : |genT R L x| ≤ |Bb| + |Bc| * R := by
      have h1 : |meanLoadTrunc R L x| ≤ R := by
        have h0 : 0 ≤ meanLoadTrunc R L x :=
          le_min hR.le (sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem _).1)
        rw [abs_of_nonneg h0]
        exact min_le_left _ _
      calc |base x + coeff x * meanLoadTrunc R L x|
          ≤ |base x| + |coeff x| * |meanLoadTrunc R L x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |Bb| + |Bc| * R := add_le_add (hBb_all x)
            (mul_le_mul (hBc_all x) h1 (abs_nonneg _) (abs_nonneg Bc))
    have hev_c : Continuous fun p : E × ℝ => p.1 p.2.toNNReal :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    have hIc : Continuous fun w : E => ∫ u in (s : ℝ)..t, genT R L (w u.toNNReal) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => genT R L (w u.toNNReal))
        ((hgenT_c R L).comp hev_c) (s : ℝ) (t : ℝ)
    have hΦc : Continuous (Φ R L) :=
      (((hFcl_c.comp (continuous_eval_const t)).sub (hFcl_c.comp (continuous_eval_const s))).sub
        hIc).mul (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    let B : ℝ := (2 * |Bf| + (|Bb| + |Bc| * R) * |(t : ℝ) - s|) * ‖h‖
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Φ R L) hΦc B fun w => ?_, fun _ => rfl⟩
    rw [Real.norm_eq_abs]
    dsimp only [Φ]
    rw [abs_mul]
    have hIbd : |∫ u in (s : ℝ)..t, genT R L (w u.toNNReal)| ≤
        (|Bb| + |Bc| * R) * |(t : ℝ) - s| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
        (C := |Bb| + |Bc| * R) (f := fun u => genT R L (w u.toNNReal))
        (fun u _ => by rw [Real.norm_eq_abs]; exact hgenT_b _)
      rwa [Real.norm_eq_abs] at h1
    have hbr : |Fcl (w t) - Fcl (w s) - ∫ u in (s : ℝ)..t, genT R L (w u.toNNReal)| ≤
        2 * |Bf| + (|Bb| + |Bc| * R) * |(t : ℝ) - s| := by
      have h1 := abs_sub (Fcl (w t) - Fcl (w s)) (∫ u in (s : ℝ)..t, genT R L (w u.toNNReal))
      have h2 := abs_sub (Fcl (w t)) (Fcl (w s))
      linarith [hBf_all (w t), hBf_all (w s)]
    have hhb : |h (fun j => w (r j))| ≤ ‖h‖ := by
      simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm (fun j => w (r j))
    exact mul_le_mul hbr hhb (abs_nonneg _) (by positivity)
  -- Product-measure integrability of secondLoad via Tonelli
  let secondLoadCl (x : ℕ → ℝ) : ℝ≥0∞ :=
    ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * clampUnit (x k))
  have hS2_meas : Measurable secondLoadCl :=
    Measurable.tsum fun k =>
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))).measurable
  have hS2_eq (x : ℕ → ℝ) (hx : x ∈ infiniteSimplex) (hfin : secondLoadCl x ≠ ⊤) :
      FiniteSecondLoad x ∧ (secondLoadCl x).toReal = secondLoad x := by
    have hcl (k : ℕ) : clampUnit (x k) = x k :=
      clampUnit_of_mem (infiniteSimplex_subset_cube hx k (Set.mem_univ k))
    have hnn (k : ℕ) : 0 ≤ (k : ℝ) ^ 2 * x k := mul_nonneg (sq_nonneg _) (hx.1 k)
    have hsum : FiniteSecondLoad x := by
      refine summable_of_sum_range_le hnn (c := (secondLoadCl x).toReal) fun L => ?_
      have h1 : ENNReal.ofReal (∑ k ∈ range L, (k : ℝ) ^ 2 * x k) ≤ secondLoadCl x := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
        refine (ENNReal.sum_le_tsum (range L)).trans_eq ?_
        exact tsum_congr fun k => by simp only [hcl]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    refine ⟨hsum, ?_⟩
    have hts : secondLoadCl x = ENNReal.ofReal (secondLoad x) := by
      rw [secondLoad, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact tsum_congr fun k => by simp only [hcl]
    rw [hts, ENNReal.toReal_ofReal (secondLoad_nonneg hx.1)]
  have hS2_int_t (u : ℝ) (hu : u ∈ Ioc (s : ℝ) (t : ℝ)) :
      ∫⁻ w, secondLoadCl (w u.toNNReal) ∂(P : Measure E) ≤ ENNReal.ofReal C2 := by
    have hcongr : (∫⁻ w, secondLoadCl (w u.toNNReal) ∂(P : Measure E)) =
        ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w u.toNNReal k)) ∂(P : Measure E) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hMem] with w hw
      exact tsum_congr fun k => by
        rw [clampUnit_of_mem (infiniteSimplex_subset_cube (hw u.toNNReal) k (Set.mem_univ k))]
    rw [hcongr]
    refine (hM2_bound u.toNNReal).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1.le
    have h1 : 0 ≤ 2 * lam * meanLoad x0 + lam :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two hlam) (meanLoad_nonneg hx0.1)) hlam
    have hut : (u.toNNReal : ℝ) ≤ (t : ℝ) + 1 := by
      rw [Real.coe_toNNReal u hu0]
      linarith [hu.2]
    have hsq : (u.toNNReal : ℝ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ u.toNNReal.coe_nonneg hut 2
    dsimp only [C2]
    nlinarith [sq_nonneg lam]
  have hev_m : Measurable fun p : E × ℝ => p.1 p.2.toNNReal :=
    (ContinuousEval.continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
  have hProd_lint : ∫⁻ p : E × ℝ, secondLoadCl (p.1 p.2.toNNReal)
      ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) ≤
      ENNReal.ofReal (C2 * ((t : ℝ) - s)) := by
    have hcomp_m : Measurable fun p : E × ℝ => secondLoadCl (p.1 p.2.toNNReal) :=
      hS2_meas.comp hev_m
    rw [lintegral_prod_symm _ hcomp_m.aemeasurable]
    calc ∫⁻ u in Ioc (s : ℝ) (t : ℝ), ∫⁻ w, secondLoadCl (w u.toNNReal) ∂(P : Measure E)
        ≤ ∫⁻ _u in Ioc (s : ℝ) (t : ℝ), ENNReal.ofReal C2 :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (Eventually.of_forall fun u hu => hS2_int_t u hu)
      _ = ENNReal.ofReal C2 * volume (Ioc (s : ℝ) (t : ℝ)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (C2 * ((t : ℝ) - s)) := by
          rw [Real.volume_Ioc, ENNReal.ofReal_mul hC20]
  have hS2_prod_int : Integrable (fun p : E × ℝ => (secondLoadCl (p.1 p.2.toNNReal)).toReal)
      ((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) := by
    have hcomp_m : Measurable fun p : E × ℝ => secondLoadCl (p.1 p.2.toNNReal) :=
      hS2_meas.comp hev_m
    have hlt : ∫⁻ p : E × ℝ, secondLoadCl (p.1 p.2.toNNReal)
        ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) < ⊤ :=
      hProd_lint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hcomp_m.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ p, ‖(secondLoadCl (p.1 p.2.toNNReal)).toReal‖ₑ
            ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ))))
        ≤ ∫⁻ p, secondLoadCl (p.1 p.2.toNNReal)
            ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) :=
          lintegral_mono fun p => by
            rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
            exact ENNReal.ofReal_toReal_le
      _ < ⊤ := hlt
  have hS2_prod_fin : ∀ᵐ p : E × ℝ ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))),
      FiniteSecondLoad (p.1 p.2.toNNReal) ∧
        (secondLoadCl (p.1 p.2.toNNReal)).toReal = secondLoad (p.1 p.2.toNNReal) := by
    have hcomp_m : Measurable fun p : E × ℝ => secondLoadCl (p.1 p.2.toNNReal) :=
      hS2_meas.comp hev_m
    have hlt : ∀ᵐ p : E × ℝ ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))),
        secondLoadCl (p.1 p.2.toNNReal) < ⊤ :=
      ae_lt_top hcomp_m (hProd_lint.trans_lt ENNReal.ofReal_lt_top).ne
    have hpm : ∀ᵐ p : E × ℝ ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))),
        ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
      Measure.quasiMeasurePreserving_fst.ae hMem
    filter_upwards [hpm, hlt] with p hp hfin
    exact hS2_eq _ (hp p.2.toNNReal) hfin.ne
  have hS2_int_bound : (∫ w, (∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal)
      ∂(P : Measure E)) ≤ C2 * ((t : ℝ) - s) := by
    have hle : (∫ p : E × ℝ, (secondLoadCl (p.1 p.2.toNNReal)).toReal
        ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ))))) ≤ C2 * ((t : ℝ) - s) := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hS2_prod_int
        (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      have h2 : ENNReal.ofReal (∫ p : E × ℝ, (secondLoadCl (p.1 p.2.toNNReal)).toReal
          ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ))))) ≤
          ENNReal.ofReal (C2 * ((t : ℝ) - s)) := by
        rw [h1]
        exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans hProd_lint
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC20 (sub_nonneg.mpr
        (by exact_mod_cast hst)))).mp h2
    rw [integral_prod _ hS2_prod_int] at hle
    simpa only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t by exact_mod_cast hst)] using hle
  -- Show true defect minus Φ R L is bounded by O(1/L + 1/R) under P
  let Ψtrue (w : E) : ℝ :=
    (MvPolynomial.eval (projFin K (w t)) f - MvPolynomial.eval (projFin K (w s)) f -
      ∫ u in (s : ℝ)..t, apInfGenerator α lam f (w u.toNNReal)) * h (fun j => w (r j))
  have hP_diff (R : ℝ) (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L) :
      |∫ w, Ψtrue w ∂(P : Measure E) - ∫ w, Φ R L w ∂(P : Measure E)| ≤
        ‖h‖ * |Bc| * (C2 * ((t : ℝ) - s)) * (1 / (L : ℝ) + 1 / R) := by
    obtain ⟨Ψ, hΨ⟩ := hΦ_bcf R hR L
    have hΦint : Integrable (Φ R L) (P : Measure E) :=
      (Ψ.integrable _).congr (Eventually.of_forall hΨ)
    have hIntDiff : Integrable (fun w : E =>
        ∫ u in (s : ℝ)..t, (apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal)))
        (P : Measure E) := by
      have hprod_diff : Integrable (fun p : E × ℝ =>
          apInfGenerator α lam f (p.1 p.2.toNNReal) - genT R L (p.1 p.2.toNNReal))
          ((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) := by
        have hdom : Integrable (fun p : E × ℝ =>
            (|Bc| * (1 / (L : ℝ) + 1 / R)) * (secondLoadCl (p.1 p.2.toNNReal)).toReal)
            ((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) :=
          hS2_prod_int.const_mul _
        have hm1 : AEStronglyMeasurable (fun p : E × ℝ =>
            apInfGenerator α lam f (p.1 p.2.toNNReal) - genT R L (p.1 p.2.toNNReal))
            ((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) := by
          let meanLoadCl (x : ℕ → ℝ) : ℝ≥0∞ :=
            ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * clampUnit (x k))
          have hmcl : Measurable fun p : E × ℝ =>
              coeff (p.1 p.2.toNNReal) * ((meanLoadCl (p.1 p.2.toNNReal)).toReal -
                meanLoadTrunc R L (p.1 p.2.toNNReal)) := by
            have h1 : Measurable meanLoadCl := Measurable.tsum fun k =>
              (ENNReal.continuous_ofReal.comp
                (continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))).measurable
            exact (hcoeff_c.measurable.comp hev_m).mul
              (((h1.comp hev_m).ennreal_toReal).sub
                ((continuous_meanLoadTrunc R L).measurable.comp hev_m))
          refine hmcl.aestronglyMeasurable.congr ?_
          have hpm : ∀ᵐ p : E × ℝ ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))),
              ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
            Measure.quasiMeasurePreserving_fst.ae hMem
          filter_upwards [hpm, hS2_prod_fin] with p hp h2p
          have hx := hp p.2.toNNReal
          have h1p := h2p.1.finiteFirstLoad hx
          have hcl (k : ℕ) : clampUnit (p.1 p.2.toNNReal k) = p.1 p.2.toNNReal k :=
            clampUnit_of_mem (infiniteSimplex_subset_cube hx k (Set.mem_univ k))
          have hm_eq : (meanLoadCl (p.1 p.2.toNNReal)).toReal = meanLoad (p.1 p.2.toNNReal) := by
            have hts : meanLoadCl (p.1 p.2.toNNReal) =
                ENNReal.ofReal (meanLoad (p.1 p.2.toNNReal)) := by
              rw [meanLoad, ENNReal.ofReal_tsum_of_nonneg
                (fun k => mul_nonneg (Nat.cast_nonneg k) (hx.1 k)) h1p]
              exact tsum_congr fun k => by simp only [hcl]
            rw [hts, ENNReal.toReal_ofReal (meanLoad_nonneg hx.1)]
          rw [hm_eq, hgen_decomp _ hx]
          dsimp only [genT]
          ring
        refine hdom.mono' hm1 ?_
        have hpm : ∀ᵐ p : E × ℝ ∂((P : Measure E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))),
            ∀ u : ℝ≥0, p.1 u ∈ infiniteSimplex :=
          Measure.quasiMeasurePreserving_fst.ae hMem
        filter_upwards [hpm, hS2_prod_fin] with p hp h2p
        have hx := hp p.2.toNNReal
        rw [Real.norm_eq_abs, hgen_decomp _ hx]
        dsimp only [genT]
        rw [show base (p.1 p.2.toNNReal) + coeff (p.1 p.2.toNNReal) * meanLoad (p.1 p.2.toNNReal) -
            (base (p.1 p.2.toNNReal) +
              coeff (p.1 p.2.toNNReal) * meanLoadTrunc R L (p.1 p.2.toNNReal)) =
            coeff (p.1 p.2.toNNReal) * (meanLoad (p.1 p.2.toNNReal) -
              meanLoadTrunc R L (p.1 p.2.toNNReal)) by ring, abs_mul, h2p.2]
        calc |coeff (p.1 p.2.toNNReal)| *
              |meanLoad (p.1 p.2.toNNReal) - meanLoadTrunc R L (p.1 p.2.toNNReal)|
            ≤ |Bc| * (secondLoad (p.1 p.2.toNNReal) * (1 / (L : ℝ) + 1 / R)) :=
              mul_le_mul (hBc_all _) (abs_meanLoad_sub_trunc_le hx h2p.1 hR hL) (abs_nonneg _)
                (abs_nonneg Bc)
          _ = |Bc| * (1 / (L : ℝ) + 1 / R) * secondLoad (p.1 p.2.toNNReal) := by ring
      simpa only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t by exact_mod_cast hst)] using
        hprod_diff.integral_prod_left
    have hDiff_ae : ∀ᵐ w ∂(P : Measure E),
        Ψtrue w - Φ R L w =
          -(∫ u in (s : ℝ)..t, (apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal))) *
            h (fun j => w (r j)) := by
      have hae_slice : ∀ᵐ w ∂(P : Measure E),
          Integrable (fun u : ℝ => (secondLoadCl (w u.toNNReal)).toReal)
            (volume.restrict (Ioc (s : ℝ) (t : ℝ))) ∧
          ∀ᵐ u ∂(volume.restrict (Ioc (s : ℝ) (t : ℝ))),
            FiniteSecondLoad (w u.toNNReal) ∧
              (secondLoadCl (w u.toNNReal)).toReal = secondLoad (w u.toNNReal) :=
        hS2_prod_int.prod_right_ae.and (Measure.ae_ae_of_ae_prod hS2_prod_fin)
      filter_upwards [hMem, hae_slice] with w hw ⟨hwi, hw2⟩
      have hF_eq (v : ℝ≥0) : Fcl (w v) = MvPolynomial.eval (projFin K (w v)) f := by
        dsimp only [Fcl, projFin]
        congr 2; funext a
        exact clampUnit_of_mem (infiniteSimplex_subset_cube (hw v) a.val (Set.mem_univ _))
      have hint2 : IntervalIntegrable (fun u => genT R L (w u.toNNReal)) volume (s : ℝ) (t : ℝ) :=
        ((hgenT_c R L).comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
      have hint1 : IntervalIntegrable (fun u => apInfGenerator α lam f (w u.toNNReal))
          volume (s : ℝ) (t : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hst)]
        have hdom : IntegrableOn (fun u =>
            |Bb| + |Bc| * (1 + (secondLoadCl (w u.toNNReal)).toReal))
            (Ioc (s : ℝ) (t : ℝ)) volume :=
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
            (((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hwi).const_mul |Bc|)
        have hm1 : AEStronglyMeasurable (fun u => apInfGenerator α lam f (w u.toNNReal))
            (volume.restrict (Ioc (s : ℝ) (t : ℝ))) := by
          let meanLoadCl (x : ℕ → ℝ) : ℝ≥0∞ :=
            ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * clampUnit (x k))
          have h1 : Measurable meanLoadCl := Measurable.tsum fun k =>
            (ENNReal.continuous_ofReal.comp
              (continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))).measurable
          have hev : Measurable fun u : ℝ => w u.toNNReal :=
            (w.continuous.comp continuous_real_toNNReal).measurable
          refine ((hbase_c.measurable.comp hev).add ((hcoeff_c.measurable.comp hev).mul
            (h1.comp hev).ennreal_toReal)).aestronglyMeasurable.congr ?_
          filter_upwards [hw2] with u hu
          have hx := hw u.toNNReal
          have h1u := hu.1.finiteFirstLoad hx
          have hcl (k : ℕ) : clampUnit (w u.toNNReal k) = w u.toNNReal k :=
            clampUnit_of_mem (infiniteSimplex_subset_cube hx k (Set.mem_univ k))
          have hm_eq : (meanLoadCl (w u.toNNReal)).toReal = meanLoad (w u.toNNReal) := by
            have hts : meanLoadCl (w u.toNNReal) = ENNReal.ofReal (meanLoad (w u.toNNReal)) := by
              rw [meanLoad, ENNReal.ofReal_tsum_of_nonneg
                (fun k => mul_nonneg (Nat.cast_nonneg k) (hx.1 k)) h1u]
              exact tsum_congr fun k => by simp only [hcl]
            rw [hts, ENNReal.toReal_ofReal (meanLoad_nonneg hx.1)]
          dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
          rw [hm_eq, hgen_decomp _ hx]
        refine hdom.mono' hm1 ?_
        filter_upwards [hw2] with u hu
        have hx := hw u.toNNReal
        rw [Real.norm_eq_abs, hgen_decomp _ hx]
        have hm_le : meanLoad (w u.toNNReal) ≤ 1 + secondLoad (w u.toNNReal) := by
          have hsq := meanLoad_sq_le_secondLoad hx hu.1
          nlinarith [sq_nonneg (meanLoad (w u.toNNReal) - 1)]
        have hm0 := meanLoad_nonneg hx.1
        calc |base (w u.toNNReal) + coeff (w u.toNNReal) * meanLoad (w u.toNNReal)|
            ≤ |base (w u.toNNReal)| + |coeff (w u.toNNReal)| * |meanLoad (w u.toNNReal)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |Bb| + |Bc| * (1 + (secondLoadCl (w u.toNNReal)).toReal) := by
              rw [abs_of_nonneg hm0, hu.2]
              exact add_le_add (hBb_all _)
                (mul_le_mul (hBc_all _) hm_le hm0 (abs_nonneg Bc))
      dsimp only [Ψtrue, Φ]
      rw [hF_eq t, hF_eq s, intervalIntegral.integral_sub hint1 hint2]
      ring
    have hDiffInt : Integrable (fun w : E => Ψtrue w - Φ R L w) (P : Measure E) := by
      have hbd : Integrable (fun w : E =>
          -(∫ u in (s : ℝ)..t, (apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal))) *
            h (fun j => w (r j))) (P : Measure E) := by
        have hdom := (hIntDiff.norm.const_mul ‖h‖)
        refine hdom.mono' ((hIntDiff.aestronglyMeasurable.neg).mul
          (h.continuous.comp
            (continuous_pi fun j => continuous_eval_const (r j))).aestronglyMeasurable)
          (Eventually.of_forall fun w => ?_)
        rw [norm_mul, norm_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (norm_nonneg _)
      exact hbd.congr (hDiff_ae.mono fun w hw => hw.symm)
    have hTrueInt : Integrable Ψtrue (P : Measure E) :=
      (hDiffInt.add hΦint).congr (Eventually.of_forall fun w => sub_add_cancel (Ψtrue w) (Φ R L w))
    rw [← integral_sub hTrueInt hΦint]
    have hpt_bd : ∀ᵐ w ∂(P : Measure E), |Ψtrue w - Φ R L w| ≤
        (‖h‖ * |Bc| * (1 / (L : ℝ) + 1 / R)) *
          ∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal := by
      have hae_slice : ∀ᵐ w ∂(P : Measure E),
          Integrable (fun u : ℝ => (secondLoadCl (w u.toNNReal)).toReal)
            (volume.restrict (Ioc (s : ℝ) (t : ℝ))) ∧
          ∀ᵐ u ∂(volume.restrict (Ioc (s : ℝ) (t : ℝ))),
            FiniteSecondLoad (w u.toNNReal) ∧
              (secondLoadCl (w u.toNNReal)).toReal = secondLoad (w u.toNNReal) :=
        hS2_prod_int.prod_right_ae.and (Measure.ae_ae_of_ae_prod hS2_prod_fin)
      filter_upwards [hMem, hDiff_ae, hae_slice] with w hw hdw ⟨hwi, hw2⟩
      rw [hdw, abs_mul, abs_neg]
      have hhb : |h (fun j => w (r j))| ≤ ‖h‖ := by
        simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm (fun j => w (r j))
      have hI : |∫ u in (s : ℝ)..t,
          (apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal))| ≤
          (|Bc| * (1 / (L : ℝ) + 1 / R)) *
            ∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal := by
        rw [intervalIntegral.integral_of_le (by exact_mod_cast hst),
          intervalIntegral.integral_of_le (by exact_mod_cast hst)]
        refine abs_integral_le_integral_abs.trans ?_
        rw [← integral_const_mul]
        have hi_abs : Integrable (fun u : ℝ =>
            |apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal)|)
            (volume.restrict (Ioc (s : ℝ) (t : ℝ))) := by
          have hdom := hwi.const_mul (|Bc| * (1 / (L : ℝ) + 1 / R))
          have hm1 : AEStronglyMeasurable (fun u =>
              |apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal)|)
              (volume.restrict (Ioc (s : ℝ) (t : ℝ))) := by
            let meanLoadCl (x : ℕ → ℝ) : ℝ≥0∞ :=
              ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * clampUnit (x k))
            have h1 : Measurable meanLoadCl := Measurable.tsum fun k =>
              (ENNReal.continuous_ofReal.comp
                (continuous_const.mul (continuous_clampUnit.comp (continuous_apply k)))).measurable
            have hev : Measurable fun u : ℝ => w u.toNNReal :=
              (w.continuous.comp continuous_real_toNNReal).measurable
            have hm_abs : Measurable fun u : ℝ =>
                |coeff (w u.toNNReal) * ((meanLoadCl (w u.toNNReal)).toReal -
                  meanLoadTrunc R L (w u.toNNReal))| :=
              ((hcoeff_c.measurable.comp hev).mul
                (((h1.comp hev).ennreal_toReal).sub
                  ((continuous_meanLoadTrunc R L).measurable.comp hev))).abs
            refine hm_abs.aestronglyMeasurable.congr ?_
            filter_upwards [hw2] with u hu
            have hx := hw u.toNNReal
            have h1u := hu.1.finiteFirstLoad hx
            have hcl (k : ℕ) : clampUnit (w u.toNNReal k) = w u.toNNReal k :=
              clampUnit_of_mem (infiniteSimplex_subset_cube hx k (Set.mem_univ k))
            have hm_eq : (meanLoadCl (w u.toNNReal)).toReal = meanLoad (w u.toNNReal) := by
              have hts : meanLoadCl (w u.toNNReal) = ENNReal.ofReal (meanLoad (w u.toNNReal)) := by
                rw [meanLoad, ENNReal.ofReal_tsum_of_nonneg
                  (fun k => mul_nonneg (Nat.cast_nonneg k) (hx.1 k)) h1u]
                exact tsum_congr fun k => by simp only [hcl]
              rw [hts, ENNReal.toReal_ofReal (meanLoad_nonneg hx.1)]
            rw [hm_eq, hgen_decomp _ hx]
            dsimp only [genT]
            congr 1; ring
          refine hdom.mono' hm1 ?_
          filter_upwards [hw2] with u hu
          have hx := hw u.toNNReal
          rw [Real.norm_eq_abs, abs_abs, hgen_decomp _ hx]
          dsimp only [genT]
          rw [show base (w u.toNNReal) + coeff (w u.toNNReal) * meanLoad (w u.toNNReal) -
              (base (w u.toNNReal) + coeff (w u.toNNReal) * meanLoadTrunc R L (w u.toNNReal)) =
              coeff (w u.toNNReal) * (meanLoad (w u.toNNReal) -
                meanLoadTrunc R L (w u.toNNReal)) by ring, abs_mul, hu.2]
          calc |coeff (w u.toNNReal)| *
                |meanLoad (w u.toNNReal) - meanLoadTrunc R L (w u.toNNReal)|
              ≤ |Bc| * (secondLoad (w u.toNNReal) * (1 / (L : ℝ) + 1 / R)) :=
                mul_le_mul (hBc_all _) (abs_meanLoad_sub_trunc_le hx hu.1 hR hL) (abs_nonneg _)
                  (abs_nonneg Bc)
            _ = |Bc| * (1 / (L : ℝ) + 1 / R) * secondLoad (w u.toNNReal) := by ring
        refine integral_mono_ae hi_abs (hwi.const_mul _) ?_
        filter_upwards [hw2] with u hu
        have hx := hw u.toNNReal
        rw [hgen_decomp _ hx]
        dsimp only [genT]
        rw [show base (w u.toNNReal) + coeff (w u.toNNReal) * meanLoad (w u.toNNReal) -
            (base (w u.toNNReal) + coeff (w u.toNNReal) * meanLoadTrunc R L (w u.toNNReal)) =
            coeff (w u.toNNReal) * (meanLoad (w u.toNNReal) -
              meanLoadTrunc R L (w u.toNNReal)) by ring, abs_mul, hu.2]
        calc |coeff (w u.toNNReal)| *
              |meanLoad (w u.toNNReal) - meanLoadTrunc R L (w u.toNNReal)|
            ≤ |Bc| * (secondLoad (w u.toNNReal) * (1 / (L : ℝ) + 1 / R)) :=
              mul_le_mul (hBc_all _) (abs_meanLoad_sub_trunc_le hx hu.1 hR hL) (abs_nonneg _)
                (abs_nonneg Bc)
          _ = |Bc| * (1 / (L : ℝ) + 1 / R) * secondLoad (w u.toNNReal) := by ring
      calc |∫ u in (s : ℝ)..t, (apInfGenerator α lam f (w u.toNNReal) - genT R L (w u.toNNReal))| *
            |h (fun j => w (r j))|
          ≤ ((|Bc| * (1 / (L : ℝ) + 1 / R)) *
              ∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal) * ‖h‖ :=
            mul_le_mul hI hhb (abs_nonneg _) (by
              have hnn : 0 ≤ ∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal :=
                intervalIntegral.integral_nonneg (by exact_mod_cast hst) fun _ _ =>
                  ENNReal.toReal_nonneg
              positivity)
        _ = (‖h‖ * |Bc| * (1 / (L : ℝ) + 1 / R)) *
            ∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal := by ring
    have hS2_w_int : Integrable (fun w : E =>
        ∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal) (P : Measure E) := by
      simpa only [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t by exact_mod_cast hst)] using
        hS2_prod_int.integral_prod_left
    calc |∫ w, (Ψtrue w - Φ R L w) ∂(P : Measure E)|
        ≤ ∫ w, |Ψtrue w - Φ R L w| ∂(P : Measure E) := abs_integral_le_integral_abs
      _ ≤ ∫ w, (‖h‖ * |Bc| * (1 / (L : ℝ) + 1 / R)) *
            (∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal) ∂(P : Measure E) :=
          integral_mono_ae hDiffInt.abs (hS2_w_int.const_mul _) hpt_bd
      _ = (‖h‖ * |Bc| * (1 / (L : ℝ) + 1 / R)) *
            ∫ w, (∫ u in (s : ℝ)..t, (secondLoadCl (w u.toNNReal)).toReal) ∂(P : Measure E) :=
          integral_const_mul _ _
      _ ≤ (‖h‖ * |Bc| * (1 / (L : ℝ) + 1 / R)) * (C2 * ((t : ℝ) - s)) :=
          mul_le_mul_of_nonneg_left hS2_int_bound (by positivity)
      _ = ‖h‖ * |Bc| * (C2 * ((t : ℝ) - s)) * (1 / (L : ℝ) + 1 / R) := by ring
  -- Bound |∫ Φ R L ∂P| via weak convergence and infMoranChain_truncDefect_bound
  have hP_trunc (R : ℝ) (hR : 0 < R) (L : ℕ) (hL : 1 ≤ L) :
      |∫ w, Φ R L w ∂(P : Measure E)| ≤
        ‖h‖ * |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R) := by
    obtain ⟨Ψ, hΨ⟩ := hΦ_bcf R hR L
    have htend : Tendsto (fun n => ∫ w, Ψ w ∂((μ (ψ n)) : Measure E)) atTop
        (𝓝 (∫ w, Ψ w ∂(P : Measure E))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) Ψ
    have hbase_fin : ∃ g : (Fin (max K L + 1) → ℝ) → ℝ, Continuous g ∧
        ∀ x, base x = g (projFin (max K L) x) := by
      let g : (Fin (max K L + 1) → ℝ) → ℝ := fun u =>
        (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
          clampUnit (u ⟨a.val, by omega⟩) *
            ((if a = b then (1 : ℝ) else 0) - clampUnit (u ⟨b.val, by omega⟩)) *
            MvPolynomial.eval (fun c : Fin (K + 1) => clampUnit (u ⟨c.val, by omega⟩))
              (pderiv a (pderiv b f))) +
        ∑ a : Fin (K + 1),
          (-α * (a.val : ℝ) * clampUnit (u ⟨a.val, by omega⟩) +
            lam * ((if a.val = 0 then 0 else clampUnit (u ⟨a.val - 1, by omega⟩)) -
              clampUnit (u ⟨a.val, by omega⟩))) *
            MvPolynomial.eval (fun c : Fin (K + 1) => clampUnit (u ⟨c.val, by omega⟩)) (pderiv a f)
      refine ⟨g, ?_, fun x => rfl⟩
      refine (continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ =>
          ((continuous_clampUnit.comp
              (continuous_apply (⟨a.val, by omega⟩ : Fin (max K L + 1)))).mul
            (continuous_const.sub (continuous_clampUnit.comp
              (continuous_apply (⟨b.val, by omega⟩ : Fin (max K L + 1)))))).mul
            ((MvPolynomial.continuous_eval _).comp (continuous_pi fun c =>
              continuous_clampUnit.comp
                (continuous_apply (⟨c.val, by omega⟩ : Fin (max K L + 1)))))).add ?_
      refine continuous_finsetSum Finset.univ fun a _ => ?_
      have hprev : Continuous fun u : Fin (max K L + 1) → ℝ =>
          if a.val = 0 then (0 : ℝ) else clampUnit (u ⟨a.val - 1, by omega⟩) := by
        by_cases ha : a.val = 0
        · simp only [ha, ↓reduceIte]; exact continuous_const
        · simp only [ha, ↓reduceIte]
          exact continuous_clampUnit.comp
            (continuous_apply (⟨a.val - 1, by omega⟩ : Fin (max K L + 1)))
      exact ((continuous_const.mul (continuous_clampUnit.comp
          (continuous_apply (⟨a.val, by omega⟩ : Fin (max K L + 1))))).add
        (continuous_const.mul (hprev.sub (continuous_clampUnit.comp
          (continuous_apply (⟨a.val, by omega⟩ : Fin (max K L + 1))))))).mul
        ((MvPolynomial.continuous_eval _).comp (continuous_pi fun c =>
          continuous_clampUnit.comp
            (continuous_apply (⟨c.val, by omega⟩ : Fin (max K L + 1)))))
    have hle_eps : ∀ ε > 0, |∫ w, Ψ w ∂(P : Measure E)| ≤
        ‖h‖ * ((2 * (t : ℝ) + 6) * ε + |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R)) := by
      intro ε hε
      have hbd := infMoranChain_truncDefect_bound hα hlam hx0 z hzM1 hzM2 K f hst r hr h hR hL
        coeff base Bc (fun _ => rfl) hgen_decomp hBc_all hbase_fin hε
      have hev : ∀ᶠ n in atTop, |∫ w, Ψ w ∂((μ (ψ n)) : Measure E)| ≤
          ‖h‖ * ((2 * (t : ℝ) + 6) * ε + |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R)) := by
        filter_upwards [hψ.tendsto_atTop.eventually hbd] with n hn
        have hmap : ∫ w, Ψ w ∂((μ (ψ n)) : Measure E) =
            ∫ ω, Φ R L (vecPath (τ (ψ n)) fun l => Y (ψ n) (ω l))
              ∂(infMoranChain hα hlam (ψ n)).pathLaw (z (ψ n)) := by
          change ∫ w, Ψ w ∂(((infMoranChain hα hlam (ψ n)).pathLaw (z (ψ n))).map
            fun ω => vecPath (τ (ψ n)) fun l => Y (ψ n) (ω l)) = _
          rw [integral_map (measurable_infVecPath (Y (ψ n)) (τ (ψ n))).aemeasurable
            Ψ.continuous.aestronglyMeasurable]
          exact integral_congr_ae (Eventually.of_forall fun ω => hΨ _)
        rw [hmap]
        exact hn
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend) hev
    have hEq : ∫ w, Φ R L w ∂(P : Measure E) = ∫ w, Ψ w ∂(P : Measure E) := by
      exact integral_congr_ae (Eventually.of_forall fun w => (hΨ w).symm)
    rw [hEq]
    by_contra hgt
    push Not at hgt
    let gap : ℝ := |∫ w, Ψ w ∂(P : Measure E)| -
      ‖h‖ * |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R)
    have hgap : 0 < gap := sub_pos.mpr hgt
    let ε : ℝ := gap / (2 * (‖h‖ * (2 * (t : ℝ) + 6) + 1))
    have hε : 0 < ε := by positivity
    have h1 := hle_eps ε hε
    have h2 : ‖h‖ * ((2 * (t : ℝ) + 6) * ε) < gap := by
      have hden : 0 < 2 * (‖h‖ * (2 * (t : ℝ) + 6) + 1) := by positivity
      have hmul : ‖h‖ * ((2 * (t : ℝ) + 6) * ε) =
          (‖h‖ * (2 * (t : ℝ) + 6)) * gap / (2 * (‖h‖ * (2 * (t : ℝ) + 6) + 1)) := by
        dsimp only [ε]; ring
      rw [hmul, div_lt_iff₀ hden]
      nlinarith [norm_nonneg h, t.coe_nonneg]
    have halg : ‖h‖ * ((2 * (t : ℝ) + 6) * ε +
        |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R)) =
        ‖h‖ * ((2 * (t : ℝ) + 6) * ε) +
        ‖h‖ * |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / R) := by ring
    linarith
  -- Conclude ∫ Ψtrue ∂P = 0 by letting R = L → ∞
  change ∫ w, Ψtrue w ∂(P : Measure E) = 0
  by_contra hne
  have hpos : 0 < |∫ w, Ψtrue w ∂(P : Measure E)| := abs_pos.mpr hne
  let Mconst : ℝ := ‖h‖ * |Bc| * C2 * (2 * (t : ℝ) + 1)
  have hM0 : 0 ≤ Mconst := by
    have : 0 ≤ 2 * (t : ℝ) + 1 := by positivity
    positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (Mconst + 1) / |∫ w, Ψtrue w ∂(P : Measure E)|)
  let L : ℕ := N0 + 1
  have hL1 : 1 ≤ L := Nat.succ_pos N0
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hd := hP_diff (L : ℝ) hLpos L hL1
  have ht' := hP_trunc (L : ℝ) hLpos L hL1
  have htri : |∫ w, Ψtrue w ∂(P : Measure E)| ≤
      |∫ w, Ψtrue w ∂(P : Measure E) - ∫ w, Φ (L : ℝ) L w ∂(P : Measure E)| +
        |∫ w, Φ (L : ℝ) L w ∂(P : Measure E)| := by
    have := abs_add_le (∫ w, Ψtrue w ∂(P : Measure E) - ∫ w, Φ (L : ℝ) L w ∂(P : Measure E))
      (∫ w, Φ (L : ℝ) L w ∂(P : Measure E))
    simpa only [sub_add_cancel] using this
  have hsum : ‖h‖ * |Bc| * (C2 * ((t : ℝ) - s)) * (1 / (L : ℝ) + 1 / (L : ℝ)) +
      ‖h‖ * |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / (L : ℝ)) ≤
      2 * Mconst / (L : ℝ) := by
    have hts : ((t : ℝ) - s) + ((t : ℝ) + 1) ≤ 2 * (t : ℝ) + 1 := by linarith [s.coe_nonneg]
    have h1 : ‖h‖ * |Bc| * (C2 * ((t : ℝ) - s)) * (1 / (L : ℝ) + 1 / (L : ℝ)) +
        ‖h‖ * |Bc| * ((t : ℝ) + 1) * C2 * (1 / (L : ℝ) + 1 / (L : ℝ)) =
        (‖h‖ * |Bc| * C2 * (((t : ℝ) - s) + ((t : ℝ) + 1))) * (2 / (L : ℝ)) := by ring
    rw [h1]
    have h2 : (‖h‖ * |Bc| * C2 * (((t : ℝ) - s) + ((t : ℝ) + 1))) * (2 / (L : ℝ)) ≤
        (‖h‖ * |Bc| * C2 * (2 * (t : ℝ) + 1)) * (2 / (L : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts (by positivity)) (by positivity)
    linarith [show (‖h‖ * |Bc| * C2 * (2 * (t : ℝ) + 1)) * (2 / (L : ℝ)) =
      2 * Mconst / (L : ℝ) by dsimp only [Mconst]; ring]
  have hlt : 2 * Mconst / (L : ℝ) < |∫ w, Ψtrue w ∂(P : Measure E)| := by
    rw [div_lt_iff₀ hLpos]
    have hgt' : 4 * (Mconst + 1) / |∫ w, Ψtrue w ∂(P : Measure E)| < (L : ℝ) := by
      have : (N0 : ℝ) < (L : ℝ) := by dsimp [L]; push_cast; linarith
      linarith
    have hmul := (div_lt_iff₀ hpos).mp hgt'
    nlinarith
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 3 (existence part), Proposition 2.2 (existence part). -/
theorem apInfiniteSimplexLaw_exists {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (h2 : FiniteSecondLoad x0) :
    ∃ P : Measure C(ℝ≥0, ℕ → ℝ), IsAPInfiniteSimplexLaw α lam x0 P := by
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let τ : ℕ → ℝ := fun n => (infMoranN α lam n : ℝ) ^ 2
  let Y : ∀ n, (Fin (infMoranN α lam n) → Fin (infMoranK n + 1)) → ℕ → ℝ :=
    fun n v => embedFreq (infMoranK n) (infMoranN α lam n) v
  obtain ⟨z, hzLim, hzM1, hzM2⟩ := infiniteSimplex_exists_embedFreq_tendsto (α := α) (lam := lam)
    hx0 h2
  let μ : ℕ → ProbabilityMeasure E := infMoranPathLaw hα hlam z
  have hTight : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range μ} := by
    have hEq : {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range μ} =
        range fun n => ((infMoranChain hα hlam n).pathLaw (z n)).map fun ω =>
          vecPath (τ n) fun m => Y n (ω m) := by
      ext m
      constructor
      · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩; exact ⟨μ n, ⟨n, rfl⟩, rfl⟩
    rw [hEq]
    exact infMoranChain_isTight hα hlam hx0 z hzM1
  have hCompact : IsCompact (closure (range μ)) :=
    isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨P, _, ψ, hψ, hWeak⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  obtain ⟨hStart, hMem⟩ := infMoranChain_weakLimit_start_mem hα hlam hx0 z hzLim hzM1 P ψ hψ hWeak
  obtain ⟨hM1, hM2⟩ := infMoranChain_weakLimit_moments hα hlam hx0 z hzM1 hzM2 P ψ hψ hWeak hMem
  have hMart := infMoranChain_weakLimit_martingale hα hlam hx0 z hzM1 hzM2 P ψ hψ hWeak hMem hM2
  exact ⟨(P : Measure E), ⟨inferInstance, hStart, hMem, hM1, hM2, hMart⟩⟩

end FiniteNInfiniteSimplexExistence

section InfiniteSimplexTheorem2

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
noncomputable def apInfClickTime (w : C(ℝ≥0, ℕ → ℝ)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t 0 = 0})

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem apInfClickTime_le_iff (w : C(ℝ≥0, ℕ → ℝ)) (T : ℝ≥0) :
    apInfClickTime w ≤ (T : ℝ≥0∞) ↔ ∃ t ≤ T, w t 0 = 0 := by
  let H : Set ℝ≥0 := {t | w t 0 = 0}
  have hc : IsClosed H :=
    isClosed_eq ((continuous_apply 0).comp w.continuous) continuous_const
  constructor
  · intro h
    have hn : H.Nonempty := by
      by_contra he
      have he' : H = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      have hh : apInfClickTime w = ⊤ := by
        change sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' H) = ⊤
        simp [he']
      rw [hh] at h
      exact ENNReal.coe_ne_top (top_le_iff.mp h)
    have hl := hc.isLeast_csInf hn (OrderBot.bddBelow H)
    have he : apInfClickTime w = ((sInf H : ℝ≥0) : ℝ≥0∞) := by
      apply le_antisymm
      · exact sInf_le ⟨sInf H, hl.1, rfl⟩
      · apply le_sInf
        rintro y ⟨u, hu, rfl⟩
        exact ENNReal.coe_le_coe.mpr (hl.2 hu)
    rw [he] at h
    have ht : sInf H ≤ T := by exact_mod_cast h
    exact ⟨sInf H, ht, hl.1⟩
  · rintro ⟨u, hu, h0⟩
    exact le_trans (sInf_le ⟨u, h0, rfl⟩) (ENNReal.coe_le_coe.mpr hu)

theorem measurable_apInfClickTime : Measurable apInfClickTime := by
  apply measurable_of_Iic
  intro a
  by_cases ha : a = ⊤
  · subst a; simp
  · lift a to ℝ≥0 using ha with a
    have hclosed : IsClosed {w : C(ℝ≥0, ℕ → ℝ) | ∃ t : ℝ≥0, t ≤ a ∧ w t 0 = 0} := by
      have : CompactSpace (Icc (0 : ℝ≥0) a) := isCompact_iff_compactSpace.mp isCompact_Icc
      have hZ : IsClosed {p : C(ℝ≥0, ℕ → ℝ) × Icc (0 : ℝ≥0) a | p.1 p.2.1 0 = 0} :=
        isClosed_eq
          ((continuous_apply 0).comp
            (continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp
              continuous_snd))))
          continuous_const
      have hS : {w : C(ℝ≥0, ℕ → ℝ) | ∃ t : ℝ≥0, t ≤ a ∧ w t 0 = 0} =
          Prod.fst '' {p : C(ℝ≥0, ℕ → ℝ) × Icc (0 : ℝ≥0) a | p.1 p.2.1 0 = 0} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists, Set.mem_Icc,
          zero_le, true_and]
        constructor
        · rintro ⟨t, ht, hw⟩; exact ⟨w, t, ht, hw, rfl⟩
        · rintro ⟨w', t, ht, hw, rfl⟩; exact ⟨t, ht, hw⟩
      rw [hS]
      exact isClosedMap_fst_of_compactSpace _ hZ
    have he : apInfClickTime ⁻¹' Iic (a : ℝ≥0∞) =
        {w : C(ℝ≥0, ℕ → ℝ) | ∃ t : ℝ≥0, t ≤ a ∧ w t 0 = 0} := by
      ext w
      exact apInfClickTime_le_iff w a
    rw [he]
    exact hclosed.measurableSet

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem lyapunov_coming_down_from_infinity {y : ℝ → ℝ} (hyc : Continuous y)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hy0 : ∀ u, 0 ≤ u → 0 ≤ y u)
    (hdiff : ∀ s t, 0 ≤ s → s ≤ t → y t - y s ≤ ∫ u in s..t, (lam - c * y u ^ 2))
    {t : ℝ} (ht : 0 < t) :
    y t ≤ max (Real.sqrt (2 * lam / c)) (2 / (c * t)) := by
  let B : ℝ := Real.sqrt (2 * lam / c)
  have hBpos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hBsq : B ^ 2 = 2 * lam / c := Real.sq_sqrt (by positivity)
  by_cases hle : y t ≤ B
  · exact hle.trans (le_max_left _ _)
  · push Not at hle
    have hge_all : ∀ u ∈ Icc (0 : ℝ) t, B ≤ y u := by
      intro u hu
      by_contra hlt
      push Not at hlt
      let S : Set ℝ := {r ∈ Icc u t | y r ≤ B}
      have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hyc continuous_const)
      have hSn : S.Nonempty := ⟨u, ⟨le_rfl, hu.2⟩, hlt.le⟩
      have hSb : BddAbove S := ⟨t, fun _ hr => hr.1.2⟩
      let s0 : ℝ := sSup S
      have hs0S : s0 ∈ S := hSc.csSup_mem hSn hSb
      have hs0lt : s0 < t := by
        rcases eq_or_lt_of_le hs0S.1.2 with heq | hlt'
        · rw [heq] at hs0S; linarith [hs0S.2]
        · exact hlt'
      have habove : ∀ r ∈ Ioc s0 t, B ≤ y r := by
        intro r hr
        by_contra hrl
        push Not at hrl
        have hrS : r ∈ S := ⟨⟨hs0S.1.1.trans hr.1.le, hr.2⟩, hrl.le⟩
        have := le_csSup hSb hrS
        linarith [hr.1]
      have hI : (∫ r in s0..t, (lam - c * y r ^ 2)) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hs0lt.le]
        refine integral_nonpos_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hyr : B ≤ y r := habove r hr
        have hsq : 2 * lam / c ≤ y r ^ 2 := by
          rw [← hBsq]; exact pow_le_pow_left₀ hBpos.le hyr 2
        have hmul : 2 * lam ≤ c * y r ^ 2 := by rw [div_le_iff₀ hc] at hsq; linarith
        change lam - c * y r ^ 2 ≤ 0
        linarith
      have hsub := hdiff s0 t (hu.1.trans hs0S.1.1) hs0lt.le
      linarith [hs0S.2]
    have hdec : ∀ u v, 0 ≤ u → u ≤ v → v ≤ t →
        y v - y u ≤ -(c / 2) * ∫ r in u..v, y r ^ 2 := by
      intro u v hu huv hv
      have h1 := hdiff u v hu huv
      have h2 : (∫ r in u..v, (lam - c * y r ^ 2)) ≤ ∫ r in u..v, (-(c / 2) * y r ^ 2) := by
        refine intervalIntegral.integral_mono_on (μ := volume) huv
          ((continuous_const.sub (continuous_const.mul (hyc.pow 2))).intervalIntegrable u v)
          ((continuous_const.mul (hyc.pow 2)).intervalIntegrable u v) fun r hr => ?_
        have hyr : B ≤ y r := hge_all r ⟨hu.trans hr.1, hr.2.trans hv⟩
        have hsq : 2 * lam / c ≤ y r ^ 2 := by
          rw [← hBsq]; exact pow_le_pow_left₀ hBpos.le hyr 2
        have hmul : 2 * lam ≤ c * y r ^ 2 := by rw [div_le_iff₀ hc] at hsq; linarith
        linarith
      rw [intervalIntegral.integral_const_mul] at h2
      exact h1.trans h2
    have hanti : ∀ u v, 0 ≤ u → u ≤ v → v ≤ t → y v ≤ y u := by
      intro u v hu huv hv
      have h1 := hdec u v hu huv hv
      have hnn : 0 ≤ ∫ r in u..v, y r ^ 2 :=
        intervalIntegral.integral_nonneg huv fun r _ => sq_nonneg _
      nlinarith
    have hrec_ge : c * t / 2 ≤ 1 / y t := by
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hyc.continuousOn (s := Icc 0 t))
      rw [Metric.uniformContinuousOn_iff_le] at huc
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hδpos : 0 < min (1 / 2) (ε * (B ^ 2) / (c * t + 1)) := by positivity
      obtain ⟨δ, hδ, hmod⟩ := huc (min (B / 2) (ε * B / (c * t + 1))) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
      let M : ℕ := N + 1
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_pos N
      have hstep : t / (M : ℝ) ≤ δ := by
        have h1 : t / δ < (M : ℝ) := by
          have : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
          linarith
        rw [div_le_iff₀ hMpos]
        have := (div_lt_iff₀ hδ).mp h1
        linarith
      let pt (k : ℕ) : ℝ := (k : ℝ) * (t / (M : ℝ))
      have hpt_mem (k : ℕ) (hk : k ≤ M) : pt k ∈ Icc (0 : ℝ) t := by
        constructor
        · dsimp only [pt]; positivity
        · dsimp only [pt]
          have hk' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
          calc (k : ℝ) * (t / (M : ℝ)) ≤ (M : ℝ) * (t / (M : ℝ)) :=
                mul_le_mul_of_nonneg_right hk' (by positivity)
            _ = t := mul_div_cancel₀ t hMpos.ne'
      have hstep_rec (k : ℕ) (hk : k < M) :
          (c / 2) * (t / (M : ℝ)) - ε / (M : ℝ) ≤ 1 / y (pt (k + 1)) - 1 / y (pt k) := by
        have hk1 : k + 1 ≤ M := Nat.succ_le_of_lt hk
        have hmem1 := hpt_mem k (Nat.le_of_lt hk)
        have hmem2 := hpt_mem (k + 1) hk1
        have hle_pt : pt k ≤ pt (k + 1) := by
          dsimp only [pt]; push_cast; nlinarith [div_nonneg ht.le hMpos.le]
        have hdiff_pt : pt (k + 1) - pt k = t / (M : ℝ) := by
          dsimp only [pt]; push_cast; ring
        have hInt : (t / (M : ℝ)) * y (pt (k + 1)) ^ 2 ≤ ∫ r in pt k..pt (k + 1), y r ^ 2 := by
          have hconst : (∫ _r in pt k..pt (k + 1), y (pt (k + 1)) ^ 2) =
              (t / (M : ℝ)) * y (pt (k + 1)) ^ 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hdiff_pt]
          rw [← hconst]
          refine intervalIntegral.integral_mono_on (μ := volume) hle_pt
            intervalIntegrable_const ((hyc.pow 2).intervalIntegrable _ _) fun r hr => ?_
          exact pow_le_pow_left₀ (hy0 _ hmem2.1)
            (hanti r (pt (k + 1)) (hmem1.1.trans hr.1) hr.2 hmem2.2) 2
        have hdec_k := hdec (pt k) (pt (k + 1)) hmem1.1 hle_pt hmem2.2
        have h1 : (c / 2) * (t / (M : ℝ)) * y (pt (k + 1)) ^ 2 ≤ y (pt k) - y (pt (k + 1)) := by
          nlinarith
        have hy1 : 0 < y (pt k) := hBpos.trans_le (hge_all _ hmem1)
        have hy2 : 0 < y (pt (k + 1)) := hBpos.trans_le (hge_all _ hmem2)
        have hdist : dist (pt (k + 1)) (pt k) ≤ δ := by
          rw [Real.dist_eq, hdiff_pt, abs_of_nonneg (by positivity)]
          exact hstep
        have hosc : y (pt k) - y (pt (k + 1)) ≤ ε * B / (c * t + 1) := by
          have hm := hmod (pt (k + 1)) hmem2 (pt k) hmem1 hdist
          rw [Real.dist_eq, abs_sub_comm] at hm
          have hnn : 0 ≤ y (pt k) - y (pt (k + 1)) := sub_nonneg.mpr
            (hanti _ _ hmem1.1 hle_pt hmem2.2)
          rw [abs_of_nonneg hnn] at hm
          exact hm.trans (min_le_right _ _)
        have hrec_id : 1 / y (pt (k + 1)) - 1 / y (pt k) =
            (y (pt k) - y (pt (k + 1))) / (y (pt k) * y (pt (k + 1))) := by
          field_simp [hy1.ne', hy2.ne']
        rw [hrec_id]
        have hlow : (c / 2) * (t / (M : ℝ)) * (y (pt (k + 1)) / y (pt k)) ≤
            (y (pt k) - y (pt (k + 1))) / (y (pt k) * y (pt (k + 1))) := by
          have heq : (c / 2) * (t / (M : ℝ)) * (y (pt (k + 1)) / y (pt k)) =
              ((c / 2) * (t / (M : ℝ)) * y (pt (k + 1)) ^ 2) / (y (pt k) * y (pt (k + 1))) := by
            field_simp [hy1.ne', hy2.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right h1 (mul_pos hy1 hy2).le
        have hratio : 1 - y (pt (k + 1)) / y (pt k) ≤ ε / (c * t + 1) := by
          have heq : 1 - y (pt (k + 1)) / y (pt k) = (y (pt k) - y (pt (k + 1))) / y (pt k) := by
            field_simp [hy1.ne']
          rw [heq]
          have hB1 : B ≤ y (pt k) := hge_all _ hmem1
          calc (y (pt k) - y (pt (k + 1))) / y (pt k)
              ≤ (ε * B / (c * t + 1)) / B := by
                refine div_le_div₀ (by positivity) hosc hBpos hB1
            _ = ε / (c * t + 1) := by field_simp [hBpos.ne']
        have hgap : (c / 2) * (t / (M : ℝ)) * (1 - y (pt (k + 1)) / y (pt k)) ≤ ε / (M : ℝ) := by
          have h1' := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (c / 2) * (t / (M : ℝ)))
          have h2' : (c / 2) * (t / (M : ℝ)) * (ε / (c * t + 1)) ≤ ε / (M : ℝ) := by
            have hct : c * t / 2 ≤ c * t + 1 := by linarith [mul_pos hc ht]
            rw [show (c / 2) * (t / (M : ℝ)) * (ε / (c * t + 1)) =
              ((c * t / 2) / (c * t + 1)) * (ε / (M : ℝ)) by ring]
            have hle1 : (c * t / 2) / (c * t + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr hct
            exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
          exact h1'.trans h2'
        linarith
      have hsum := sum_le_sum fun k (hk : k ∈ range M) => hstep_rec k (Finset.mem_range.mp hk)
      rw [sum_range_sub (fun k => 1 / y (pt k)) M] at hsum
      have hlhs : ∑ _k ∈ range M, ((c / 2) * (t / (M : ℝ)) - ε / (M : ℝ)) = c * t / 2 - ε := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp [hMpos.ne']
      have hptM : pt M = t := by dsimp only [pt]; exact mul_div_cancel₀ t hMpos.ne'
      have hpt0 : pt 0 = 0 := by dsimp only [pt]; simp
      have hy0pos : 0 ≤ 1 / y 0 := div_nonneg zero_le_one (hy0 0 le_rfl)
      rw [hlhs, hptM, hpt0] at hsum
      linarith
    have hyt_pos : 0 < y t := hBpos.trans hle
    have hct_pos : 0 < c * t := mul_pos hc ht
    have hbound : y t ≤ 2 / (c * t) := by
      rw [le_div_iff₀ hct_pos]
      have h1 := (le_div_iff₀ hyt_pos).mp hrec_ge
      linarith
    exact hbound.trans (le_max_right _ _)

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
noncomputable def thirdLoad (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ 3 * x k

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
def FiniteThirdLoad (x : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ => (k : ℝ) ^ 3 * x k

theorem FiniteThirdLoad.finiteSecondLoad {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h3 : FiniteThirdLoad x) : FiniteSecondLoad x := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg (k : ℝ)) (hx.1 k)) (fun k => ?_) h3
  have hk : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
    cases k with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_right hk (hx.1 k)

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem apInf_secondMoment_dissipation_ge {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h3 : FiniteThirdLoad x) :
    x 0 * (secondLoad x) ^ (3 / 2 : ℝ) ≤
      Real.sqrt (1 - x 0) * (thirdLoad x - meanLoad x * secondLoad x) := by
  have h2 := h3.finiteSecondLoad hx
  have h1 := h2.finiteFirstLoad hx
  have hM10 : 0 ≤ meanLoad x := meanLoad_nonneg hx.1
  have hM20 : 0 ≤ secondLoad x := secondLoad_nonneg hx.1
  have hM30 : 0 ≤ thirdLoad x := tsum_nonneg fun k => mul_nonneg (by positivity) (hx.1 k)
  have h1x0 : 0 ≤ 1 - x 0 := sub_nonneg.mpr (infiniteSimplex_le_one hx 0)
  have hcs1 : (secondLoad x) ^ 2 ≤ meanLoad x * thirdLoad x := by
    by_cases hM3z : thirdLoad x = 0
    · have hzero : ∀ k : ℕ, (k : ℝ) ^ 3 * x k = 0 := by
        intro k
        have hle : (k : ℝ) ^ 3 * x k ≤ thirdLoad x :=
          h3.le_tsum k fun j _ => mul_nonneg (by positivity) (hx.1 j)
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3) (hx.1 k)]
      have hM2z : secondLoad x = 0 := by
        have hzfun : (fun k : ℕ => (k : ℝ) ^ 2 * x k) = fun _ => 0 := funext fun k => by
          cases k with
          | zero => simp
          | succ m =>
            have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 3 := by positivity
            have hx0k : x (m + 1) = 0 := by
              have := hzero (m + 1)
              rcases mul_eq_zero.mp this with h | h
              · linarith
              · exact h
            simp [hx0k]
        rw [secondLoad, hzfun, tsum_zero]
      rw [hM2z, hM3z]; norm_num
    · have hM3pos : 0 < thirdLoad x := lt_of_le_of_ne hM30 (Ne.symm hM3z)
      have hquad : HasSum
          (fun k : ℕ => (thirdLoad x * (k : ℝ) - secondLoad x * (k : ℝ) ^ 2) ^ 2 *
            (if k = 0 then 0 else x k / (k : ℝ)))
          (thirdLoad x * (thirdLoad x * meanLoad x - (secondLoad x) ^ 2)) := by
        have hterm : (fun k : ℕ => (thirdLoad x * (k : ℝ) - secondLoad x * (k : ℝ) ^ 2) ^ 2 *
            (if k = 0 then 0 else x k / (k : ℝ))) =
            fun (k : ℕ) => (thirdLoad x) ^ 2 * ((k : ℝ) * x k) +
              (-(2 * thirdLoad x * secondLoad x) * ((k : ℝ) ^ 2 * x k) +
                (secondLoad x) ^ 2 * ((k : ℝ) ^ 3 * x k)) := by
          ext k
          cases k with
          | zero => simp
          | succ m =>
            have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            field_simp [hm]
            ring
        rw [hterm]
        have h1s : HasSum (fun k : ℕ => (k : ℝ) * x k) (meanLoad x) := h1.hasSum
        have h2s : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * x k) (secondLoad x) := h2.hasSum
        have h3s : HasSum (fun k : ℕ => (k : ℝ) ^ 3 * x k) (thirdLoad x) := h3.hasSum
        have hsum := (h1s.mul_left ((thirdLoad x) ^ 2)).add
          ((h2s.mul_left (-(2 * thirdLoad x * secondLoad x))).add
            (h3s.mul_left ((secondLoad x) ^ 2)))
        have heq : (thirdLoad x) ^ 2 * meanLoad x +
            (-(2 * thirdLoad x * secondLoad x) * secondLoad x +
              (secondLoad x) ^ 2 * thirdLoad x) =
            thirdLoad x * (thirdLoad x * meanLoad x - (secondLoad x) ^ 2) := by ring
        simpa only [heq] using hsum
      have hnn : 0 ≤ thirdLoad x * (thirdLoad x * meanLoad x - (secondLoad x) ^ 2) := by
        rw [← hquad.tsum_eq]
        exact tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (hx.1 k) (Nat.cast_nonneg k))
      nlinarith
  have hcs0 := meanLoad_sq_le_one_sub_zero_mul_secondLoad hx h2
  have hM2_rpow : (secondLoad x) ^ (3 / 2 : ℝ) = secondLoad x * Real.sqrt (secondLoad x) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hM20 (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hM2_rpow]
  have hM3_lb : secondLoad x * Real.sqrt (secondLoad x) ≤
      Real.sqrt (1 - x 0) * thirdLoad x := by
    have hsq : (secondLoad x * Real.sqrt (secondLoad x)) ^ 2 ≤
        (Real.sqrt (1 - x 0) * thirdLoad x) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM20, Real.sq_sqrt h1x0]
      have h4 : (secondLoad x) ^ 4 ≤ (1 - x 0) * secondLoad x * (thirdLoad x) ^ 2 := by
        have h1' : (secondLoad x) ^ 4 ≤ (meanLoad x) ^ 2 * (thirdLoad x) ^ 2 := by
          have := pow_le_pow_left₀ (sq_nonneg (secondLoad x)) hcs1 2
          linarith [show ((secondLoad x) ^ 2) ^ 2 = (secondLoad x) ^ 4 by ring,
            show (meanLoad x * thirdLoad x) ^ 2 = (meanLoad x) ^ 2 * (thirdLoad x) ^ 2 by ring]
        have h2' := mul_le_mul_of_nonneg_right hcs0 (sq_nonneg (thirdLoad x))
        linarith
      by_cases hM2z : secondLoad x = 0
      · rw [hM2z]; simp only [mul_zero]; positivity
      · have hM2pos : 0 < secondLoad x := lt_of_le_of_ne hM20 (Ne.symm hM2z)
        nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM30)
  have hM1M2 : meanLoad x * secondLoad x ≤
      Real.sqrt (1 - x 0) * (secondLoad x * Real.sqrt (secondLoad x)) := by
    have h1' := meanLoad_le_sqrt_one_sub_mul_sqrt_secondLoad hx h2
    have h2' := mul_le_mul_of_nonneg_right h1' hM20
    linarith
  have hsub1 : Real.sqrt (1 - x 0) * (meanLoad x * secondLoad x) ≤
      (1 - x 0) * (secondLoad x * Real.sqrt (secondLoad x)) := by
    have h1' := mul_le_mul_of_nonneg_left hM1M2 (Real.sqrt_nonneg (1 - x 0))
    have hsq : Real.sqrt (1 - x 0) *
        (Real.sqrt (1 - x 0) * (secondLoad x * Real.sqrt (secondLoad x))) =
        (1 - x 0) * (secondLoad x * Real.sqrt (secondLoad x)) := by
      rw [← mul_assoc, Real.mul_self_sqrt h1x0]
    linarith
  nlinarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
noncomputable def apInfZeroCoordOp (α lam : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  x 0 * (1 - x 0) * deriv (deriv f) (x 0) +
    (α * meanLoad x * x 0 - lam * x 0) * deriv f (x 0)

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem apInf_oneWay_wf_barrier {α lam R2 eps : ℝ} (hα : 0 ≤ α) (_hlam : 0 < lam)
    (_hR2 : 0 ≤ R2) (heps : 0 < eps) (_heps1 : eps ≤ 1)
    (hsmall : α * Real.sqrt R2 * Real.sqrt eps ≤ lam / 2) :
    let C : ℝ := α * Real.sqrt R2
    let Dfn : ℝ → ℝ := fun z =>
      Real.exp (2 * C * (Real.sqrt (1 - z + eps) - Real.sqrt (1 + eps))) *
        (z + eps) ^ (-(1 / 2 : ℝ)) / 2 * (z * (1 - z) / (2 * (z + eps)) + lam / 2 * z)
    ∃ f : ℝ → ℝ,
      ContDiff ℝ 2 f ∧
      f 0 = 0 ∧
      (∀ z ∈ Icc (0 : ℝ) 1, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, f z ≤ z * (z + eps) ^ (-(1 / 2 : ℝ))) ∧
      (∀ x ∈ infiniteSimplex, FiniteSecondLoad x → secondLoad x ≤ R2 →
        apInfZeroCoordOp α lam f x ≤ -Dfn (x 0)) := by
  intro C Dfn
  have hC0 : 0 ≤ C := mul_nonneg hα (Real.sqrt_nonneg R2)
  let gam1 : ℝ → ℝ := fun z =>
    eps / 4 + (z + eps - eps / 4) * Real.smoothTransition (4 * (z + eps) / eps - 1)
  let gam2 : ℝ → ℝ := fun z =>
    eps / 4 + (1 - z + eps - eps / 4) * Real.smoothTransition (4 * (1 - z + eps) / eps - 1)
  have hgam1_pos (z : ℝ) : 0 < gam1 z := by
    dsimp only [gam1]
    rcases le_or_gt (z + eps) (eps / 4) with h | h
    · have hle : 4 * (z + eps) / eps - 1 ≤ 0 := by rw [sub_nonpos, div_le_one heps]; linarith
      rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
      positivity
    · have htr := Real.smoothTransition.nonneg (4 * (z + eps) / eps - 1)
      nlinarith
  have hgam2_pos (z : ℝ) : 0 < gam2 z := by
    dsimp only [gam2]
    rcases le_or_gt (1 - z + eps) (eps / 4) with h | h
    · have hle : 4 * (1 - z + eps) / eps - 1 ≤ 0 := by rw [sub_nonpos, div_le_one heps]; linarith
      rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
      positivity
    · have htr := Real.smoothTransition.nonneg (4 * (1 - z + eps) / eps - 1)
      nlinarith
  have hgam1_eq (z : ℝ) (hz : eps / 2 ≤ z + eps) : gam1 z = z + eps := by
    dsimp only [gam1]
    have hge : 1 ≤ 4 * (z + eps) / eps - 1 := by
      have : 2 ≤ 4 * (z + eps) / eps := by rw [le_div_iff₀ heps]; linarith
      linarith
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring
  have hgam2_eq (z : ℝ) (hz : eps / 2 ≤ 1 - z + eps) : gam2 z = 1 - z + eps := by
    dsimp only [gam2]
    have hge : 1 ≤ 4 * (1 - z + eps) / eps - 1 := by
      have : 2 ≤ 4 * (1 - z + eps) / eps := by rw [le_div_iff₀ heps]; linarith
      linarith
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring
  have hgam1_C : ContDiff ℝ 1 gam1 := by
    dsimp only [gam1]
    refine contDiff_const.add ((contDiff_id.add contDiff_const |>.sub contDiff_const).mul ?_)
    exact (Real.smoothTransition.contDiff (n := (1 : ℕ))).comp
      (((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const eps).sub contDiff_const)
  have hgam2_C : ContDiff ℝ 1 gam2 := by
    dsimp only [gam2]
    refine contDiff_const.add
      ((((contDiff_const.sub contDiff_id).add contDiff_const).sub contDiff_const).mul ?_)
    exact (Real.smoothTransition.contDiff (n := (1 : ℕ))).comp
      (((contDiff_const.mul
        ((contDiff_const.sub contDiff_id).add contDiff_const)).div_const eps).sub
        contDiff_const)
  let G : ℝ → ℝ := fun z =>
    Real.exp (2 * C * (Real.sqrt (gam2 z) - Real.sqrt (1 + eps))) *
      (gam1 z) ^ (-(1 / 2 : ℝ)) / 2
  have hGC : ContDiff ℝ 1 G := by
    have hsqrt2 : ContDiff ℝ 1 fun z => Real.sqrt (gam2 z) := by
      have h : (fun z => Real.sqrt (gam2 z)) = fun z => (gam2 z) ^ (1 / 2 : ℝ) := by
        ext z; exact Real.sqrt_eq_rpow (gam2 z)
      rw [h]
      exact hgam2_C.rpow_const_of_ne (fun z => (hgam2_pos z).ne')
    refine ((contDiff_const.mul (hsqrt2.sub contDiff_const)).exp.mul
      (hgam1_C.rpow_const_of_ne (fun z => (hgam1_pos z).ne'))).div_const 2
  have hGpos (z : ℝ) : 0 < G z :=
    div_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hgam1_pos z) _)) two_pos
  let f : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, G y
  have hfd (z : ℝ) : HasDerivAt f (G z) z :=
    (hGC.continuous.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hderiv : deriv f = G := funext fun z => (hfd z).deriv
  have hfC : ContDiff ℝ 2 f := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun z => (hfd z).differentiableAt, by norm_num, ?_⟩
    rw [hderiv]; exact hGC
  have hGeq (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      G z = Real.exp (2 * C * (Real.sqrt (1 - z + eps) - Real.sqrt (1 + eps))) *
        (z + eps) ^ (-(1 / 2 : ℝ)) / 2 := by
    dsimp only [G]
    rw [hgam1_eq z (by linarith [heps, hz.1]), hgam2_eq z (by linarith [heps, hz.2])]
  have hsqrtBound (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      f z ≤ Real.sqrt (z + eps) - Real.sqrt eps := by
    have h1 : ∀ y ∈ Icc (0 : ℝ) z, G y ≤ (y + eps) ^ (-(1 / 2 : ℝ)) / 2 := by
      intro y hy
      have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hz.2⟩
      rw [hGeq y hy01]
      have hsq_le : Real.sqrt (1 - y + eps) ≤ Real.sqrt (1 + eps) :=
        Real.sqrt_le_sqrt (by linarith [hy.1])
      have hexp1 : Real.exp (2 * C * (Real.sqrt (1 - y + eps) - Real.sqrt (1 + eps))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr hsq_le))
      have hrp : 0 ≤ (y + eps) ^ (-(1 / 2 : ℝ)) :=
        (Real.rpow_pos_of_pos (by linarith [hy.1, heps]) _).le
      nlinarith
    have hGint : IntervalIntegrable G volume 0 z := hGC.continuous.intervalIntegrable 0 z
    have hRint : IntervalIntegrable (fun y : ℝ => (y + eps) ^ (-(1 / 2 : ℝ)) / 2) volume 0 z := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hz.1]
      intro y hy
      refine ContinuousAt.continuousWithinAt ?_
      have hpos : y + eps ≠ 0 := by linarith [hy.1, heps]
      exact (((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hpos)).div_const 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hz.1 hGint hRint h1
    have hftc : (∫ y in (0 : ℝ)..z, (y + eps) ^ (-(1 / 2 : ℝ)) / 2) =
        Real.sqrt (z + eps) - Real.sqrt eps := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) z,
          HasDerivAt (fun w : ℝ => Real.sqrt (w + eps)) ((y + eps) ^ (-(1 / 2 : ℝ)) / 2) y := by
        intro y hy
        rw [uIcc_of_le hz.1] at hy
        have hypos : 0 < y + eps := by linarith [hy.1, heps]
        have h1' := ((hasDerivAt_id y).add_const eps).rpow_const (p := (1 / 2 : ℝ))
          (Or.inl hypos.ne')
        have heq_fn : (fun w : ℝ => Real.sqrt (w + eps)) = fun w => (w + eps) ^ (1 / 2 : ℝ) := by
          ext w; exact Real.sqrt_eq_rpow (w + eps)
        rw [heq_fn]
        refine h1'.congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hRint, zero_add]
    linarith
  refine ⟨f, hfC, intervalIntegral.integral_same, ?_, ?_, ?_⟩
  · intro z hz
    constructor
    · exact intervalIntegral.integral_nonneg hz.1 fun y _ => (hGpos y).le
    · have hsq := hsqrtBound z hz
      have hsub : Real.sqrt (z + eps) - Real.sqrt eps ≤ 1 := by
        have h1 : Real.sqrt (z + eps) ≤ 1 + Real.sqrt eps := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hsq : (1 + Real.sqrt eps) ^ 2 = 1 + 2 * Real.sqrt eps + eps := by
            rw [add_sq, one_pow, mul_one, Real.sq_sqrt heps.le]
          linarith [hz.2, Real.sqrt_nonneg eps]
        linarith
      linarith
  · intro z hz
    have hsq := hsqrtBound z hz
    have hpos : 0 < Real.sqrt (z + eps) + Real.sqrt eps := by positivity
    have hmul : (Real.sqrt (z + eps) - Real.sqrt eps) *
        (Real.sqrt (z + eps) + Real.sqrt eps) = z := by
      have := Real.mul_self_sqrt (by linarith [hz.1, heps] : 0 ≤ z + eps)
      have := Real.mul_self_sqrt heps.le
      nlinarith
    have h1 : Real.sqrt (z + eps) - Real.sqrt eps = z / (Real.sqrt (z + eps) + Real.sqrt eps) := by
      rw [eq_div_iff hpos.ne']; exact hmul
    have h2 : z / (Real.sqrt (z + eps) + Real.sqrt eps) ≤ z / Real.sqrt (z + eps) :=
      div_le_div_of_nonneg_left hz.1 (Real.sqrt_pos.mpr (by linarith [hz.1, heps]))
        (by linarith [Real.sqrt_nonneg eps])
    have h3 : z / Real.sqrt (z + eps) = z * (z + eps) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [hz.1, heps]), div_eq_mul_inv]
    linarith
  · intro x hx h2 hR2x
    have hz : x 0 ∈ Icc (0 : ℝ) 1 := infiniteSimplex_subset_cube hx 0 (Set.mem_univ 0)
    have hz0 : 0 < x 0 + eps := by linarith [hz.1, heps]
    have hz1 : 0 < 1 - x 0 + eps := by linarith [hz.2, heps]
    have hEq : G =ᶠ[𝓝 (x 0)] fun y =>
        Real.exp (2 * C * (Real.sqrt (1 - y + eps) - Real.sqrt (1 + eps))) *
          (y + eps) ^ (-(1 / 2 : ℝ)) / 2 := by
      have ho1 : IsOpen {y : ℝ | eps / 2 < y + eps} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      have ho2 : IsOpen {y : ℝ | eps / 2 < 1 - y + eps} :=
        isOpen_lt continuous_const ((continuous_const.sub continuous_id).add continuous_const)
      have hmem : x 0 ∈ {y : ℝ | eps / 2 < y + eps} ∩ {y : ℝ | eps / 2 < 1 - y + eps} :=
        ⟨show eps / 2 < x 0 + eps by linarith [heps, hz.1],
          show eps / 2 < 1 - x 0 + eps by linarith [heps, hz.2]⟩
      filter_upwards [(ho1.inter ho2).mem_nhds hmem] with y ⟨hy1, hy2⟩
      dsimp only [G]
      rw [hgam1_eq y hy1.le, hgam2_eq y hy2.le]
    have hOrig : HasDerivAt
        (fun y => Real.exp (2 * C * (Real.sqrt (1 - y + eps) - Real.sqrt (1 + eps))) *
          (y + eps) ^ (-(1 / 2 : ℝ)) / 2)
        (Real.exp (2 * C * (Real.sqrt (1 - x 0 + eps) - Real.sqrt (1 + eps))) *
          (x 0 + eps) ^ (-(1 / 2 : ℝ)) / 2 *
          (-C / Real.sqrt (1 - x 0 + eps) - 1 / (2 * (x 0 + eps)))) (x 0) := by
      have hd_in : HasDerivAt (fun y : ℝ => 1 - y + eps) (-1) (x 0) := by
        simpa using ((hasDerivAt_const (x 0) (1 : ℝ)).sub (hasDerivAt_id (x 0))).add_const eps
      have hd_sq : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y + eps))
          (-1 / (2 * Real.sqrt (1 - x 0 + eps))) (x 0) := by
        have h1 := hd_in.sqrt hz1.ne'
        refine h1.congr_deriv ?_
        ring
      have hd_exp : HasDerivAt
          (fun y : ℝ => Real.exp (2 * C * (Real.sqrt (1 - y + eps) - Real.sqrt (1 + eps))))
          (Real.exp (2 * C * (Real.sqrt (1 - x 0 + eps) - Real.sqrt (1 + eps))) *
            (-C / Real.sqrt (1 - x 0 + eps))) (x 0) := by
        have h1 := ((hd_sq.sub_const (Real.sqrt (1 + eps))).const_mul (2 * C)).exp
        refine h1.congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hz1).ne']
      have hd_rp := ((hasDerivAt_id (x 0)).add_const eps).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl hz0.ne')
      have hprod := (hd_exp.mul hd_rp).div_const 2
      refine hprod.congr_deriv ?_
      have hp : (x 0 + eps) ^ (-(1 / 2 : ℝ) - 1) = (x 0 + eps) ^ (-(1 / 2 : ℝ)) / (x 0 + eps) := by
        rw [Real.rpow_sub hz0, Real.rpow_one]
      dsimp only [id_eq]
      rw [hp]
      field_simp [hz0.ne', (Real.sqrt_pos.mpr hz1).ne']
      ring
    have hdd : deriv (deriv f) (x 0) =
        G (x 0) * (-C / Real.sqrt (1 - x 0 + eps) - 1 / (2 * (x 0 + eps))) := by
      rw [hderiv, hEq.deriv_eq, hOrig.deriv, hGeq (x 0) hz]
    have hM_le : meanLoad x ≤ Real.sqrt (1 - x 0) * Real.sqrt R2 :=
      (meanLoad_le_sqrt_one_sub_mul_sqrt_secondLoad hx h2).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR2x) (Real.sqrt_nonneg _))
    have hdrift : α * meanLoad x * x 0 - lam * x 0 ≤ C * x 0 * Real.sqrt (1 - x 0) - lam * x 0 := by
      have h1 := mul_le_mul_of_nonneg_left hM_le hα
      have h2' := mul_le_mul_of_nonneg_right h1 hz.1
      dsimp only [C]
      linarith
    have hsq_gap : Real.sqrt (1 - x 0) - (1 - x 0) / Real.sqrt (1 - x 0 + eps) ≤ Real.sqrt eps := by
      have h10 : 0 ≤ 1 - x 0 := sub_nonneg.mpr hz.2
      have hpos : 0 < Real.sqrt (1 - x 0 + eps) := Real.sqrt_pos.mpr hz1
      have h1 : Real.sqrt (1 - x 0 + eps) ≤ Real.sqrt (1 - x 0) + Real.sqrt eps := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt h10, Real.sq_sqrt heps.le]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - x 0)) (Real.sqrt_nonneg eps)]
      have h2' : Real.sqrt (1 - x 0) * Real.sqrt (1 - x 0 + eps) - (1 - x 0) =
          Real.sqrt (1 - x 0) * (Real.sqrt (1 - x 0 + eps) - Real.sqrt (1 - x 0)) := by
        rw [mul_sub, Real.mul_self_sqrt h10]
      have h3' : Real.sqrt (1 - x 0) ≤ Real.sqrt (1 - x 0 + eps) :=
        Real.sqrt_le_sqrt (by linarith [heps])
      have h4' : Real.sqrt (1 - x 0) * (Real.sqrt (1 - x 0 + eps) - Real.sqrt (1 - x 0)) ≤
          Real.sqrt (1 - x 0 + eps) * Real.sqrt eps :=
        mul_le_mul h3' (by linarith) (sub_nonneg.mpr h3') hpos.le
      have hdiv : Real.sqrt (1 - x 0) - (1 - x 0) / Real.sqrt (1 - x 0 + eps) =
          (Real.sqrt (1 - x 0) * Real.sqrt (1 - x 0 + eps) - (1 - x 0)) /
            Real.sqrt (1 - x 0 + eps) := by
        field_simp [hpos.ne']
      rw [hdiv, div_le_iff₀ hpos, h2']
      linarith
    unfold apInfZeroCoordOp
    rw [hdd, hderiv]
    have hmul := mul_le_mul_of_nonneg_right hdrift (hGpos (x 0)).le
    have hmain : x 0 * (1 - x 0) *
          (G (x 0) * (-C / Real.sqrt (1 - x 0 + eps) - 1 / (2 * (x 0 + eps)))) +
        (C * x 0 * Real.sqrt (1 - x 0) - lam * x 0) * G (x 0) =
        G (x 0) * (C * x 0 * (Real.sqrt (1 - x 0) - (1 - x 0) / Real.sqrt (1 - x 0 + eps)) -
          lam * x 0 - x 0 * (1 - x 0) / (2 * (x 0 + eps))) := by
      field_simp [hz0.ne', (Real.sqrt_pos.mpr hz1).ne']
      ring
    have hCgap : C * x 0 * (Real.sqrt (1 - x 0) - (1 - x 0) / Real.sqrt (1 - x 0 + eps)) ≤
        lam / 2 * x 0 := by
      calc C * x 0 * (Real.sqrt (1 - x 0) - (1 - x 0) / Real.sqrt (1 - x 0 + eps))
          ≤ C * x 0 * Real.sqrt eps := mul_le_mul_of_nonneg_left hsq_gap (mul_nonneg hC0 hz.1)
        _ = (C * Real.sqrt eps) * x 0 := by ring
        _ ≤ (lam / 2) * x 0 := mul_le_mul_of_nonneg_right hsmall hz.1
    have hGe := hGeq (x 0) hz
    have hD_eq : -Dfn (x 0) =
        G (x 0) * (-(lam / 2 * x 0) - x 0 * (1 - x 0) / (2 * (x 0 + eps))) := by
      dsimp only [Dfn]
      rw [hGe]
      ring
    rw [hD_eq]
    have hG0 := (hGpos (x 0)).le
    nlinarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
def shiftPath (T : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) : C(ℝ≥0, ℕ → ℝ) where
  toFun t := w (T + t)
  continuous_toFun := w.continuous.comp (continuous_const.add continuous_id)

theorem apInfClickTime_gt_add_iff (T S : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) :
    (((T + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w) ↔
      ((T : ℝ≥0∞) < apInfClickTime w) ∧ ((S : ℝ≥0∞) < apInfClickTime (shiftPath T w)) := by
  simp only [← not_le, apInfClickTime_le_iff, not_exists, not_and]
  constructor
  · intro h
    refine ⟨fun t ht => h t (ht.trans le_self_add), fun t ht => ?_⟩
    exact h (T + t) (add_le_add le_rfl ht)
  · rintro ⟨h1, h2⟩ t ht
    rcases le_or_gt t T with hle | hgt
    · exact h1 t hle
    · obtain ⟨u, rfl⟩ := exists_add_of_le hgt.le
      exact h2 u (by exact add_le_add_iff_left T |>.mp ht)

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
structure IsAPMarkovFamily (α lam : ℝ)
    (P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ)) : Prop where
  law : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x → IsAPInfiniteSimplexLaw α lam x (P x)
  markov_click : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
    ∀ T S : ℝ≥0,
      P x {w | (((T + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} =
        ∫⁻ w in {w | ((T : ℝ≥0∞) < apInfClickTime w)},
          P (w T) {w' | ((S : ℝ≥0∞) < apInfClickTime w')} ∂(P x)

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem IsAPMarkovFamily.exp_click_moment_of_uniform_click {α lam : ℝ}
    {P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ)} (hP : IsAPMarkovFamily α lam P)
    {T : ℝ≥0} (hT : 0 < T) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hclick : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
      ENNReal.ofReal p ≤ P x {w | apInfClickTime w ≤ (T : ℝ≥0∞)})
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (hx2 : FiniteSecondLoad x0) :
    (∀ n : ℕ, P x0 {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
        ENNReal.ofReal ((1 - p) ^ n)) ∧
    (∀ᵐ w ∂(P x0), apInfClickTime w < ⊤) ∧
    (∀ η : ℝ, 0 < η → η < -Real.log (1 - p) / (T : ℝ) →
      ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂(P x0) ≤
        ENNReal.ofReal (Real.exp (η * (T : ℝ)) /
          (1 - Real.exp (η * (T : ℝ)) * (1 - p)))) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsurv_one (x : ℕ → ℝ) (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
      P x {w | (T : ℝ≥0∞) < apInfClickTime w} ≤ ENNReal.ofReal (1 - p) := by
    let _ := (hP.law x hx h2).isProbabilityMeasure
    have hm : MeasurableSet {w | apInfClickTime w ≤ (T : ℝ≥0∞)} :=
      measurable_apInfClickTime measurableSet_Iic
    have hcompl : {w | (T : ℝ≥0∞) < apInfClickTime w} =
        {w | apInfClickTime w ≤ (T : ℝ≥0∞)}ᶜ := by
      ext w; simp [not_le]
    rw [hcompl, prob_compl_eq_one_sub hm]
    have h1 : ENNReal.ofReal p ≤ P x {w | apInfClickTime w ≤ (T : ℝ≥0∞)} := hclick x hx h2
    calc 1 - P x {w | apInfClickTime w ≤ (T : ℝ≥0∞)}
        ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left h1 1
      _ = ENNReal.ofReal (1 - p) := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0.le]
  have hgeom : ∀ n : ℕ, P x0 {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
      ENNReal.ofReal ((1 - p) ^ n) := by
    intro n
    induction n with
    | zero =>
      let _ := (hP.law x0 hx0 hx2).isProbabilityMeasure
      simp only [Nat.cast_zero, zero_mul, pow_zero, ENNReal.ofReal_one]
      exact prob_le_one
    | succ n ih =>
      have hadd : (((n + 1 : ℕ) : ℝ≥0) * T : ℝ≥0) = (n : ℝ≥0) * T + T := by
        push_cast; ring
      rw [hadd, hP.markov_click x0 hx0 hx2 ((n : ℝ≥0) * T) T]
      have hae : ∀ᵐ w ∂(P x0),
          P (w ((n : ℝ≥0) * T)) {w' | (T : ℝ≥0∞) < apInfClickTime w'} ≤ ENNReal.ofReal (1 - p) := by
        filter_upwards [(hP.law x0 hx0 hx2).mem_ae,
          (hP.law x0 hx0 hx2).finiteSecondLoad_ae ((n : ℝ≥0) * T)] with w hw h2w
        exact hsurv_one _ (hw _) h2w
      calc ∫⁻ w in {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)},
            P (w ((n : ℝ≥0) * T)) {w' | (T : ℝ≥0∞) < apInfClickTime w'} ∂(P x0)
          ≤ ∫⁻ _w in {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)},
              ENNReal.ofReal (1 - p) ∂(P x0) :=
            setLIntegral_mono_ae' (measurable_apInfClickTime measurableSet_Ioi)
              (hae.mono fun w hw _ => hw)
        _ = ENNReal.ofReal (1 - p) *
            P x0 {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 - p) ^ n) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal ((1 - p) ^ (n + 1)) := by
            rw [← ENNReal.ofReal_mul h1p.le, pow_succ']
  have hae_fin : ∀ᵐ w ∂(P x0), apInfClickTime w < ⊤ := by
    let _ := (hP.law x0 hx0 hx2).isProbabilityMeasure
    rw [ae_iff]
    have hsub (n : ℕ) : {w | ¬ apInfClickTime w < ⊤} ⊆
        {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} := by
      intro w hw
      simp only [mem_ofPred_eq, not_lt, top_le_iff] at hw
      simp only [mem_ofPred_eq, hw, ENNReal.coe_lt_top]
    have hle0 : P x0 {w | ¬ apInfClickTime w < ⊤} ≤ 0 := by
      have htend : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - p) ^ n))
          atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one h1p.le (by linarith))
      rw [ENNReal.ofReal_zero] at htend
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n =>
        (measure_mono (hsub n)).trans (hgeom n)
    exact le_antisymm hle0 zero_le
  refine ⟨hgeom, hae_fin, ?_⟩
  intro η hη0 hηlt
  let _ := (hP.law x0 hx0 hx2).isProbabilityMeasure
  let A (n : ℕ) : Set C(ℝ≥0, ℕ → ℝ) :=
    if n = 0 then {w | apInfClickTime w ≤ (T : ℝ≥0∞)}
    else {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w) ∧
      apInfClickTime w ≤ ((((n + 1 : ℕ) : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞)}
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    dsimp only [A]
    split_ifs
    · exact measurable_apInfClickTime measurableSet_Iic
    · exact (measurable_apInfClickTime measurableSet_Ioi).inter
        (measurable_apInfClickTime measurableSet_Iic)
  have hpoint : ∀ᵐ w ∂(P x0),
      ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ≤
        ∑' n : ℕ, (A n).indicator
          (fun _ => ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ)))) w := by
    filter_upwards [hae_fin] with w hw
    have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    lift apInfClickTime w to ℝ≥0 using hw.ne with r hr
    by_cases hrT : r ≤ T
    · have hw0 : w ∈ A 0 := by
        dsimp only [A]; simp only [↓reduceIte, mem_ofPred_eq, ← hr, ENNReal.coe_le_coe]; exact hrT
      refine le_trans ?_ (ENNReal.le_tsum (0 : ℕ))
      rw [Set.indicator_of_mem hw0]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simp only [ENNReal.coe_toReal, zero_add, Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrT) hη0.le
    · push Not at hrT
      let m : ℕ := ⌈(r : ℝ) / (T : ℝ)⌉₊
      have hdiv : (1 : ℝ) < (r : ℝ) / (T : ℝ) := (one_lt_div hTpos).mpr (by exact_mod_cast hrT)
      have hm2 : 2 ≤ m := by
        have h1lt : (1 : ℕ) < m := by
          exact_mod_cast (show (1 : ℝ) < (m : ℝ) from hdiv.trans_le (Nat.le_ceil _))
        omega
      let n : ℕ := m - 1
      have hn1 : 1 ≤ n := by omega
      have hmn : n + 1 = m := by omega
      have hlo : ((n : ℝ≥0) * T : ℝ≥0) < r := by
        have hlt : (n : ℝ) < (r : ℝ) / (T : ℝ) := by
          by_contra hge
          push Not at hge
          have hle : m ≤ n := Nat.ceil_le.mpr hge
          omega
        have hmul : (n : ℝ) * (T : ℝ) < (r : ℝ) := (lt_div_iff₀ hTpos).mp hlt
        exact_mod_cast hmul
      have hhi : r ≤ (((n + 1 : ℕ) : ℝ≥0) * T : ℝ≥0) := by
        have hle : (r : ℝ) / (T : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
        have hmul : (r : ℝ) ≤ (m : ℝ) * (T : ℝ) := (div_le_iff₀ hTpos).mp hle
        rw [← hmn] at hmul
        exact_mod_cast hmul
      have hwn : w ∈ A n := by
        dsimp only [A]
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte, Set.mem_ofPred_eq, ← hr, ENNReal.coe_lt_coe, ENNReal.coe_le_coe]
        exact ⟨hlo, hhi⟩
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [Set.indicator_of_mem hwn]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simp only [ENNReal.coe_toReal]
      have hhiR : (r : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (T : ℝ) := by exact_mod_cast hhi
      calc η * (r : ℝ) ≤ η * (((n + 1 : ℕ) : ℝ) * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hhiR hη0.le
        _ = η * ((n + 1 : ℕ) : ℝ) * (T : ℝ) := by ring
  have hmeas (n : ℕ) :
      Measurable (A n |>.indicator
        (fun _ => ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ))))) :=
    measurable_const.indicator (hAm n)
  have hA_le (n : ℕ) : P x0 (A n) ≤ ENNReal.ofReal ((1 - p) ^ n) := by
    by_cases hn : n = 0
    · subst hn
      simp only [pow_zero, ENNReal.ofReal_one]
      exact prob_le_one
    · refine (measure_mono ?_).trans (hgeom n)
      intro w hw
      dsimp only [A] at hw
      simp only [hn, ↓reduceIte, Set.mem_ofPred_eq] at hw
      exact hw.1
  have hq_nonneg : 0 ≤ Real.exp (η * (T : ℝ)) * (1 - p) :=
    mul_nonneg (Real.exp_pos _).le h1p.le
  have hq_lt : Real.exp (η * (T : ℝ)) * (1 - p) < 1 := by
    have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    have h1 : η * (T : ℝ) < -Real.log (1 - p) := (lt_div_iff₀ hTpos).mp hηlt
    have h2 : Real.exp (η * (T : ℝ)) < Real.exp (-Real.log (1 - p)) := Real.exp_lt_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log h1p] at h2
    calc Real.exp (η * (T : ℝ)) * (1 - p) < (1 - p)⁻¹ * (1 - p) :=
          mul_lt_mul_of_pos_right h2 h1p
      _ = 1 := inv_mul_cancel₀ h1p.ne'
  have hterm (n : ℕ) :
      ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ))) *
          ENNReal.ofReal ((1 - p) ^ n) =
        ENNReal.ofReal (Real.exp (η * (T : ℝ)) * (Real.exp (η * (T : ℝ)) * (1 - p)) ^ n) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (η * (T : ℝ)) * Real.exp ((n : ℝ) * (η * (T : ℝ))) =
        Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring
  have hsum :
      (∑' n : ℕ, ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ))) *
          ENNReal.ofReal ((1 - p) ^ n)) =
        ENNReal.ofReal (Real.exp (η * (T : ℝ)) / (1 - Real.exp (η * (T : ℝ)) * (1 - p))) := by
    simp_rw [hterm]
    have hsumm : Summable fun n : ℕ =>
        Real.exp (η * (T : ℝ)) * (Real.exp (η * (T : ℝ)) * (1 - p)) ^ n :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm, tsum_mul_left,
      tsum_geometric_of_lt_one hq_nonneg hq_lt, div_eq_mul_inv]
  calc ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂(P x0)
      ≤ ∫⁻ w, ∑' n : ℕ, (A n).indicator
          (fun _ => ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ)))) w ∂(P x0) :=
        lintegral_mono_ae hpoint
    _ = ∑' n : ℕ, ∫⁻ w, (A n).indicator
          (fun _ => ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ)))) w ∂(P x0) :=
        lintegral_tsum fun n => (hmeas n).aemeasurable
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ))) * P x0 (A n) := by
        refine tsum_congr fun n => ?_
        rw [lintegral_indicator (hAm n), setLIntegral_const]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (η * ((n + 1 : ℕ) : ℝ) * (T : ℝ))) *
          ENNReal.ofReal ((1 - p) ^ n) :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hA_le n) _
    _ = ENNReal.ofReal (Real.exp (η * (T : ℝ)) / (1 - Real.exp (η * (T : ℝ)) * (1 - p))) :=
        hsum

/-- Source: audiffren_pardoux2013, Theorem 2. -/
theorem IsAPMarkovFamily.click_exp_moment_of_lyapunov_return
    {α lam : ℝ} {P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ)}
    (hP : IsAPMarkovFamily α lam P)
    {T₁ T₂ : ℝ≥0} (hT₂ : 0 < T₂) {R p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1)
    (hreturn : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
      ENNReal.ofReal p₁ ≤
        P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞) ∨ meanLoad (w T₁) ≤ R})
    (hsublevel : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x → meanLoad x ≤ R →
      ENNReal.ofReal p₂ ≤ P x {w | apInfClickTime w ≤ (T₂ : ℝ≥0∞)})
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (hx2 : FiniteSecondLoad x0) :
    (∀ n : ℕ, P x0 {w | ((((n : ℝ≥0) * (T₁ + T₂) : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
      ENNReal.ofReal ((1 - min (p₁ * p₂) (1 / 2)) ^ n)) ∧
    (∀ᵐ w ∂(P x0), apInfClickTime w < ⊤) ∧
    (∀ η : ℝ, 0 < η → η < -Real.log (1 - min (p₁ * p₂) (1 / 2)) / ((T₁ + T₂ : ℝ≥0) : ℝ) →
      (∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂(P x0)) ≤
        ENNReal.ofReal (Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) /
          (1 - Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) * (1 - min (p₁ * p₂) (1 / 2))))) := by
  let p : ℝ := min (p₁ * p₂) (1 / 2)
  have hp0 : 0 < p := lt_min (mul_pos hp₁ hp₂) (by norm_num)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hT : 0 < T₁ + T₂ := lt_of_lt_of_le hT₂ le_add_self
  refine hP.exp_click_moment_of_uniform_click hT hp0 hp1 (fun x hx h2 => ?_) hx0 hx2
  let _ := (hP.law x hx h2).isProbabilityMeasure
  have hm1 : MeasurableSet {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)} :=
    measurable_apInfClickTime measurableSet_Iic
  have hm1gt : MeasurableSet {w | (T₁ : ℝ≥0∞) < apInfClickTime w} :=
    measurable_apInfClickTime measurableSet_Ioi
  have hmean_meas : Measurable (fun w : C(ℝ≥0, ℕ → ℝ) => meanLoad (w T₁)) := by
    unfold meanLoad
    have hk (k : ℕ) : Continuous (fun w : C(ℝ≥0, ℕ → ℝ) => w T₁ k) :=
      (continuous_apply k).comp (continuous_eval_const T₁)
    exact Measurable.tsum fun k => measurable_const.mul (hk k).measurable
  have hB_meas : MeasurableSet {w : C(ℝ≥0, ℕ → ℝ) |
      (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R} :=
    hm1gt.inter (hmean_meas measurableSet_Iic)
  have hdisj : Disjoint {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}
      {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R} :=
    Set.disjoint_left.mpr fun w hw1 hw2 => not_lt_of_ge hw1 hw2.1
  have hunion : {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞) ∨ meanLoad (w T₁) ≤ R} =
      {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)} ∪
        {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R} := by
    ext w
    by_cases hle : apInfClickTime w ≤ (T₁ : ℝ≥0∞)
    · simp [hle]
    · simp [hle, lt_of_not_ge hle]
  have hret_sum : ENNReal.ofReal p₁ ≤
      P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)} +
        P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R} := by
    rw [← measure_union hdisj hB_meas, ← hunion]
    exact hreturn x hx h2
  have hsurv12 : P x {w | ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞) < apInfClickTime w} ≤
      P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w} -
        ENNReal.ofReal p₂ *
          P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R} := by
    have hq₂_sub : ∀ y ∈ infiniteSimplex, FiniteSecondLoad y → meanLoad y ≤ R →
        P y {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ≤ ENNReal.ofReal (1 - p₂) := by
      intro y hy h2y hRy
      let _ := (hP.law y hy h2y).isProbabilityMeasure
      have hm2 : MeasurableSet {w' | apInfClickTime w' ≤ (T₂ : ℝ≥0∞)} :=
        measurable_apInfClickTime measurableSet_Iic
      have hcompl : {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} =
          {w' | apInfClickTime w' ≤ (T₂ : ℝ≥0∞)}ᶜ := by
        ext w'; simp [not_le]
      rw [hcompl, prob_compl_eq_one_sub hm2]
      calc 1 - P y {w' | apInfClickTime w' ≤ (T₂ : ℝ≥0∞)}
          ≤ 1 - ENNReal.ofReal p₂ := tsub_le_tsub_left (hsublevel y hy h2y hRy) 1
        _ = ENNReal.ofReal (1 - p₂) := by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp₂.le]
    let B := {w : C(ℝ≥0, ℕ → ℝ) | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}
    let C := {w : C(ℝ≥0, ℕ → ℝ) | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ ¬ meanLoad (w T₁) ≤ R}
    have hCm : MeasurableSet C := hm1gt.inter (hmean_meas measurableSet_Iic).compl
    have hBCdisj : Disjoint B C := Set.disjoint_left.mpr fun w hb hc => hc.2 hb.2
    have hBCunion : B ∪ C = {w | (T₁ : ℝ≥0∞) < apInfClickTime w} := by
      ext w; simp only [B, C, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [hP.markov_click x hx h2 T₁ T₂, ← hBCunion, Measure.restrict_union hBCdisj hCm,
      lintegral_add_measure]
    have hB_int : ∫⁻ w in B, P (w T₁) {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ∂(P x) ≤
        ENNReal.ofReal (1 - p₂) * P x B := by
      have hae : ∀ᵐ w ∂(P x), w ∈ B →
          P (w T₁) {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ≤ ENNReal.ofReal (1 - p₂) := by
        filter_upwards [(hP.law x hx h2).mem_ae, (hP.law x hx h2).finiteSecondLoad_ae T₁]
          with w hw h2w hB
        exact hq₂_sub (w T₁) (hw T₁) h2w hB.2
      calc ∫⁻ w in B, P (w T₁) {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ∂(P x)
          ≤ ∫⁻ _w in B, ENNReal.ofReal (1 - p₂) ∂(P x) := setLIntegral_mono_ae' hB_meas hae
        _ = ENNReal.ofReal (1 - p₂) * P x B := by rw [setLIntegral_const]
    have hC_int : ∫⁻ w in C, P (w T₁) {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ∂(P x) ≤
        P x C := by
      have hae : ∀ᵐ w ∂(P x), w ∈ C →
          P (w T₁) {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ≤ 1 := by
        filter_upwards [(hP.law x hx h2).mem_ae, (hP.law x hx h2).finiteSecondLoad_ae T₁]
          with w hw h2w _
        let _ := (hP.law (w T₁) (hw T₁) h2w).isProbabilityMeasure
        exact prob_le_one
      calc ∫⁻ w in C, P (w T₁) {w' | (T₂ : ℝ≥0∞) < apInfClickTime w'} ∂(P x)
          ≤ ∫⁻ _w in C, (1 : ℝ≥0∞) ∂(P x) := setLIntegral_mono_ae' hCm hae
        _ = P x C := by rw [setLIntegral_const, one_mul]
    have hsub_eq : ENNReal.ofReal (1 - p₂) * P x B + P x C =
        P x (B ∪ C) - ENNReal.ofReal p₂ * P x B := by
      rw [measure_union hBCdisj hCm]
      have hBfin : P x B ≠ ⊤ := measure_ne_top _ _
      have hqfin : ENNReal.ofReal p₂ ≠ ⊤ := ENNReal.ofReal_ne_top
      have h1q : ENNReal.ofReal (1 - p₂) + ENNReal.ofReal p₂ = 1 := by
        rw [← ENNReal.ofReal_add (by linarith) hp₂.le, sub_add_cancel, ENNReal.ofReal_one]
      symm
      refine ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top hqfin hBfin) ?_
      calc P x B + P x C
          = (ENNReal.ofReal (1 - p₂) + ENNReal.ofReal p₂) * P x B + P x C := by
            rw [h1q, one_mul]
        _ = (ENNReal.ofReal (1 - p₂) * P x B + P x C) + ENNReal.ofReal p₂ * P x B := by ring
    exact (add_le_add hB_int hC_int).trans_eq hsub_eq
  have hcompl12 : P x {w | apInfClickTime w ≤ ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞)} =
      1 - P x {w | ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞) < apInfClickTime w} := by
    have hcomp : {w | apInfClickTime w ≤ ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞)} =
        {w | ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}ᶜ := by
      ext w; simp [not_lt]
    have hm12gt : MeasurableSet {w | ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞) < apInfClickTime w} :=
      measurable_apInfClickTime measurableSet_Ioi
    rw [hcomp, prob_compl_eq_one_sub hm12gt]
  have hcompl1 : P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w} =
      1 - P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)} := by
    have hcomp : {w | (T₁ : ℝ≥0∞) < apInfClickTime w} =
        {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}ᶜ := by
      ext w; simp [not_le]
    rw [hcomp, prob_compl_eq_one_sub hm1]
  have hlow_real : p ≤ (P x {w | apInfClickTime w ≤ ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞)}).toReal := by
    have hp1_real : p₁ ≤ (P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal +
        (P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hret_sum
      rwa [ENNReal.toReal_ofReal hp₁.le,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    have hsurv_real : (P x {w | ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}).toReal ≤
        1 - (P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal -
          p₂ * (P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}).toReal := by
      have hle_sub : ENNReal.ofReal p₂ *
          P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R} ≤
          P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w} := by
        calc ENNReal.ofReal p₂ *
              P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}
            ≤ 1 * P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w} :=
              mul_le_mul' (ENNReal.ofReal_le_one.mpr hp₂1) (measure_mono fun _ hw => hw.1)
          _ = P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w} := one_mul _
      have h := ENNReal.toReal_mono (ENNReal.sub_ne_top (measure_ne_top _ _)) hsurv12
      rw [ENNReal.toReal_sub_of_le hle_sub (measure_ne_top _ _), hcompl1,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₂.le] at h
      exact h
    have hclick_real : (P x {w | apInfClickTime w ≤ ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞)}).toReal =
        1 - (P x {w | ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞) < apInfClickTime w}).toReal := by
      rw [hcompl12, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have h1_nn : 0 ≤ (P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal := ENNReal.toReal_nonneg
    have hcomb : p₂ * p₁ ≤
        (P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal +
          p₂ * (P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}).toReal := by
      calc p₂ * p₁
          ≤ p₂ * ((P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal +
              (P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}).toReal) :=
            mul_le_mul_of_nonneg_left hp1_real hp₂.le
        _ = p₂ * (P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal +
              p₂ * (P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}).toReal :=
            mul_add _ _ _
        _ ≤ 1 * (P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞)}).toReal +
              p₂ * (P x {w | (T₁ : ℝ≥0∞) < apInfClickTime w ∧ meanLoad (w T₁) ≤ R}).toReal :=
            add_le_add (mul_le_mul_of_nonneg_right hp₂1 h1_nn) le_rfl
        _ = _ := by rw [one_mul]
    have hp_le : p ≤ p₂ * p₁ := by
      rw [mul_comm]
      exact min_le_left _ _
    linarith
  calc ENNReal.ofReal p
      ≤ ENNReal.ofReal (P x {w | apInfClickTime w ≤ ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞)}).toReal :=
        ENNReal.ofReal_le_ofReal hlow_real
    _ = P x {w | apInfClickTime w ≤ ((T₁ + T₂ : ℝ≥0) : ℝ≥0∞)} :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)

end InfiniteSimplexTheorem2

end Rhone.Diffusion
