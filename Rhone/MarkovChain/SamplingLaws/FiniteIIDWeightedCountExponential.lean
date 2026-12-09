/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDWeightedFactorialMoments
public import Rhone.MarkovChain.HouseOfCards.WeightedCountReplacementSlope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # An exponential bound from the tagged finite iid factorial moments -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z] [Nonempty I]

theorem iidExpect_exp_weightedDrawCount_le (q h : Z → ℝ)
    (a : Z) (hq₀ : ∀ z, 0 ≤ q z) (hq : ∑ z, q z = 1)
    (b : ℝ) (hb : 0 < b) (hl : ∀ z, b ≤ h z) (hu : ∀ z, h z ≤ h a) {t : ℝ} (ht : 0 ≤ t) :
    let H := ∑ z, q z * h z
    iidExpect q (fun y : I → Z => Real.exp (t * weightedDrawCount h a y)) ≤
      Real.exp ((Fintype.card I : ℝ) * b * (Real.exp (t / b) - 1) * (q a / H)) := by
  classical
  let n : ℝ := Fintype.card I
  let W (y : I → Z) := ∑ i, h (y i)
  let K (y : I → Z) := iidCount a y
  let c := n * b * (Real.exp (t / b) - 1)
  let Q := q a / ∑ z, q z * h z
  have hn : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hn.le hb.le)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg ht hb.le)))
  have hQ : 0 ≤ Q := div_nonneg (hq₀ a)
    (sum_nonneg fun z _ => mul_nonneg (hq₀ z) (hb.le.trans (hl z)))
  have hW (y : I → Z) : n * b ≤ W y := calc
    _ = ∑ _i : I, b := by simp [n, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => hl (y i)
  have hWp (y : I → Z) : 0 < W y := (mul_pos hn hb).trans_le (hW y)
  have hK (y : I → Z) : K y ≤ Fintype.card I := card_le_univ _
  have hK' (y : I → Z) : (K y : ℝ) = drawCount a y := by
    unfold K iidCount drawCount
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hpoint (y : I → Z) :
      Real.exp (t * weightedDrawCount h a y) ≤
        ∑ j ∈ range (Fintype.card I + 1),
          (c ^ j / (j.factorial : ℝ)) * (((K y).descFactorial j : ℝ) / W y ^ j) := by
    let δ := n * b / W y
    have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hn.le hb.le) (hWp y).le
    have hδ' : δ ≤ 1 := (div_le_one (hWp y)).mpr (hW y)
    have hs : δ * (t / b) = t * n / W y := by
      unfold δ
      field_simp [hb.ne', (hWp y).ne']
    have hCh := convexOn_exp.2 (Set.mem_univ (t / b)) (Set.mem_univ (0 : ℝ))
      hδ (sub_nonneg.mpr hδ') (show δ + (1 - δ) = 1 by ring)
    have he : Real.exp (t * n / W y) ≤ 1 + c / W y := by
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, hs] at hCh
      apply hCh.trans_eq
      unfold δ c
      ring
    have hpower : Real.exp (t * weightedDrawCount h a y) =
        Real.exp (t * n / W y) ^ K y := by
      rw [← Real.exp_nat_mul, weightedDrawCount, ← hK']
      change Real.exp (t * (n * (K y : ℝ) / W y)) =
        Real.exp ((K y : ℝ) * (t * n / W y))
      congr 1
      ring
    rw [hpower]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le he _).trans ?_
    rw [add_comm 1, add_pow]
    simp only [one_pow, mul_one]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (hK y)))
      (fun j _ _ => mul_nonneg (pow_nonneg (div_nonneg hc (hWp y).le) _)
        (Nat.cast_nonneg _))).trans_eq ?_
    apply sum_congr rfl
    intro j _
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow]
    have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    field_simp [hf, (hWp y).ne']
  change iidExpect q (fun y : I → Z => Real.exp (t * weightedDrawCount h a y)) ≤
    Real.exp (c * Q)
  calc
    _ ≤ iidExpect q (fun y : I → Z => ∑ j ∈ range (Fintype.card I + 1),
        (c ^ j / (j.factorial : ℝ)) * (((K y).descFactorial j : ℝ) / W y ^ j)) :=
      iidExpect_mono q hq₀ _ _ hpoint
    _ ≤ ∑ j ∈ range (Fintype.card I + 1), (c * Q) ^ j / (j.factorial : ℝ) := by
      rw [iidExpect_sum]
      apply sum_le_sum
      intro j _
      rw [iidExpect_const_mul]
      have hh := iidExpect_weighted_count_descFactorial_le (I := I) q h a hq₀ hq
        b hb hl hu j j le_rfl
      dsimp only at hh
      simp only [Nat.sub_self, pow_zero, div_one] at hh
      refine (mul_le_mul_of_nonneg_left hh
        (div_nonneg (pow_nonneg hc j) (Nat.cast_nonneg j.factorial))).trans_eq ?_
      change (c ^ j / (j.factorial : ℝ)) * Q ^ j = (c * Q) ^ j / (j.factorial : ℝ)
      rw [mul_pow c Q]
      ring
    _ ≤ ∑' j, (c * Q) ^ j / (j.factorial : ℝ) :=
      (Real.summable_pow_div_factorial _).sum_le_tsum _
        (fun j _ => div_nonneg (pow_nonneg (mul_nonneg hc hQ) _) (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end Rhone.MarkovChain
