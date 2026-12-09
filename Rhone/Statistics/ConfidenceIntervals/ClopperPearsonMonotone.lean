/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ConfidenceIntervals.ClopperPearson
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # ClopperPearsonMonotone -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.ClopperPearson
open Finset Polynomial

def cdfPolynomial (n k : Nat) : Real[X] :=
  ∑ j ∈ range (k+1), bernsteinPolynomial Real n j

theorem cdfPolynomial_eval (n k : Nat) (p : Real) :
    (cdfPolynomial n k).eval p = cdf n p k := by
  classical
  unfold cdf Rhone.Probability.FiniteTailPValue.lowerTail
  have hsum : (∑ j ∈ (range (n+1)).filter (fun j => j ≤ k), mass n p j) =
      ∑ j ∈ range (k+1), mass n p j := by
    apply sum_subset
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hj).2)
    · intro j hj hnot
      have hlarge : n < j := by
        have hle := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hn : ¬j < n+1 := by
          intro hn
          exact hnot (mem_filter.mpr ⟨mem_range.mpr hn, hle⟩)
        omega
      simp [mass, Nat.choose_eq_zero_of_lt hlarge]
  rw [← sum_filter, hsum]
  simp [cdfPolynomial, eval_finsetSum, bernsteinPolynomial, mass]

theorem derivative_cdfPolynomial (n k : Nat) :
    derivative (cdfPolynomial n k) = -(n : Real[X]) * bernsteinPolynomial Real (n-1) k := by
  induction k with
  | zero => simp [cdfPolynomial, bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    have hrec : cdfPolynomial n (k+1) = cdfPolynomial n k + bernsteinPolynomial Real n (k+1) := by
      exact sum_range_succ _ _
    rw [hrec, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

theorem cdf_antitone (n k : Nat) : AntitoneOn (fun p => cdf n p k) (Set.Icc 0 1) := by
  have heq : (fun p => cdf n p k) = fun p => (cdfPolynomial n k).eval p := by
    funext p
    exact (cdfPolynomial_eval n k p).symm
  rw [heq]
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (cdfPolynomial n k).differentiable.continuous.continuousOn
    (cdfPolynomial n k).differentiable.differentiableOn
  intro p hp
  rw [Polynomial.deriv, derivative_cdfPolynomial]
  have hmem : p ∈ Set.Icc (0 : Real) 1 := interior_subset hp
  have hmass := mass_nonneg (n := n-1) hmem k
  simpa [bernsteinPolynomial, mass] using mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg n : (0 : Real) ≤ n)) hmass

theorem cdf_add_survival (n k : Nat) (p : Real) : cdf n p k + survival n p (k+1) = 1 := by
  unfold cdf survival Rhone.Probability.FiniteTailPValue.lowerTail
    Rhone.Probability.FiniteTailPValue.upperTail
  rw [← sum_add_distrib]
  convert mass_total n p using 1
  apply sum_congr rfl
  intro j _
  by_cases hj : j ≤ k
  · simp [hj, show ¬k+1 ≤ j by omega]
  · simp [hj, show k+1 ≤ j by omega]

theorem survival_monotone (n k : Nat) : MonotoneOn (fun p => survival n p k) (Set.Icc 0 1) := by
  cases k with
  | zero =>
    have hz : ∀ p, survival n p 0 = 1 := by
      intro p
      simpa [survival, Rhone.Probability.FiniteTailPValue.upperTail] using mass_total n p
    intro x _ y _ _
    change survival n x 0 ≤ survival n y 0
    rw [hz, hz]
  | succ k =>
    intro x hx y hy hxy
    have h := cdf_antitone n k hx hy hxy
    have hx' := cdf_add_survival n k x
    have hy' := cdf_add_survival n k y
    linarith

theorem mass_at_zero (n k : Nat) : mass n 0 k = if k = 0 then 1 else 0 := by
  simpa [mass, bernsteinPolynomial] using bernsteinPolynomial.eval_at_0 Real n k

theorem mass_at_one (n k : Nat) : mass n 1 k = if k = n then 1 else 0 := by
  simpa [mass, bernsteinPolynomial] using bernsteinPolynomial.eval_at_1 Real n k

theorem cdf_at_zero (n k : Nat) : cdf n 0 k = 1 := by
  classical
  unfold cdf Rhone.Probability.FiniteTailPValue.lowerTail
  rw [sum_eq_single 0]
  · simp [mass_at_zero]
  · intro j _ hj
    simp [mass_at_zero, hj]
  · simp

theorem survival_at_one {n k : Nat} (hk : k ≤ n) : survival n 1 k = 1 := by
  classical
  unfold survival Rhone.Probability.FiniteTailPValue.upperTail
  rw [sum_eq_single n]
  · simp [mass_at_one, hk]
  · intro j _ hj
    simp [mass_at_one, hj]
  · simp

theorem lower_endpoint_nonneg {n k : Nat} {alpha : Real} (hk : k ≤ n) (ha : alpha < 1) :
    0 ≤ lowerEndpoint n alpha k := by
  apply le_csInf
  · refine ⟨1, ⟨by constructor <;> norm_num, ?_⟩⟩
    rw [survival_at_one hk]
    linarith
  · exact fun _ hq => hq.1.1

theorem upper_endpoint_le_one {n k : Nat} {alpha : Real} (ha : alpha < 1) :
    upperEndpoint n alpha k ≤ 1 := by
  apply csSup_le
  · refine ⟨0, ⟨by constructor <;> norm_num, ?_⟩⟩
    rw [cdf_at_zero]
    linarith
  · exact fun _ hq => hq.1.2

theorem outward_lower {n k : Nat} {alpha lo : Real} (hk : k ≤ n) (ha : alpha < 1)
    (hlo : lo ∈ Set.Icc 0 1) (htail : survival n lo k < alpha / 2) :
    lo ≤ lowerEndpoint n alpha k := by
  apply le_csInf
  · refine ⟨1, ⟨by constructor <;> norm_num, ?_⟩⟩
    rw [survival_at_one hk]
    linarith
  · intro q hq
    by_contra hnot
    have hmono := survival_monotone n k hq.1 hlo (le_of_lt (lt_of_not_ge hnot))
    linarith [hq.2]

theorem outward_upper {n k : Nat} {alpha hi : Real} (ha : alpha < 1)
    (hhi : hi ∈ Set.Icc 0 1) (htail : cdf n hi k < alpha / 2) :
    upperEndpoint n alpha k ≤ hi := by
  apply csSup_le
  · refine ⟨0, ⟨by constructor <;> norm_num, ?_⟩⟩
    rw [cdf_at_zero]
    linarith
  · intro q hq
    by_contra hnot
    have hmono := cdf_antitone n k hhi hq.1 (le_of_lt (lt_of_not_ge hnot))
    linarith [hq.2]

theorem cdf_strictAnti {n k : Nat} (hk : k < n) :
    StrictAntiOn (fun p => cdf n p k) (Set.Icc 0 1) := by
  have heq : (fun p => cdf n p k) = fun p => (cdfPolynomial n k).eval p := by
    funext p
    exact (cdfPolynomial_eval n k p).symm
  rw [heq]
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (cdfPolynomial n k).differentiable.continuous.continuousOn
  intro p hp
  rw [Polynomial.deriv, derivative_cdfPolynomial]
  have hp' : 0 < p ∧ p < 1 := by simpa only [interior_Icc, Set.mem_Ioo] using hp
  have hc : 0 < ((n-1).choose k : Real) := by
    exact_mod_cast (Nat.choose_pos (show k ≤ n-1 by omega))
  have hq : 0 < 1-p := by linarith [hp'.2]
  have hmass : 0 < mass (n-1) p k := by
    unfold mass
    exact mul_pos (mul_pos hc (pow_pos hp'.1 _)) (pow_pos hq _)
  have hn : 0 < (n : Real) := by exact_mod_cast (show 0 < n by omega)
  simpa [bernsteinPolynomial, mass] using mul_neg_of_neg_of_pos (neg_neg_of_pos hn) hmass

theorem survival_strictMono {n k : Nat} (hk0 : 0 < k) (hkn : k ≤ n) :
    StrictMonoOn (fun p => survival n p k) (Set.Icc 0 1) := by
  cases k with
  | zero => omega
  | succ k =>
    intro x hx y hy hxy
    have h := cdf_strictAnti (show k < n by omega) hx hy hxy
    have hx' := cdf_add_survival n k x
    have hy' := cdf_add_survival n k y
    linarith

theorem cdf_at_top (n : Nat) (p : Real) : cdf n p n = 1 := by
  unfold cdf Rhone.Probability.FiniteTailPValue.lowerTail
  convert mass_total n p using 1
  apply sum_congr rfl
  intro j hj
  exact ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))

theorem outward_lower_le {n k : Nat} {alpha lo : Real} (hk : k ≤ n) (ha : alpha < 1)
    (hlo : lo ∈ Set.Icc 0 1) (htail : survival n lo k ≤ alpha / 2) :
    lo ≤ lowerEndpoint n alpha k := by
  have hk0 : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    have hmass := mass_total n lo
    simp only [survival, Rhone.Probability.FiniteTailPValue.upperTail, hz,
      Nat.zero_le] at htail
    simp only [ite_true] at htail
    linarith
  apply le_csInf
  · refine ⟨1, ⟨by constructor <;> norm_num, ?_⟩⟩
    rw [survival_at_one hk]
    linarith
  · intro q hq
    by_contra hnot
    have hmono := survival_strictMono hk0 hk hq.1 hlo (lt_of_not_ge hnot)
    linarith [hq.2]

theorem outward_upper_le {n k : Nat} {alpha hi : Real} (hk : k ≤ n) (ha : alpha < 1)
    (hhi : hi ∈ Set.Icc 0 1) (htail : cdf n hi k ≤ alpha / 2) :
    upperEndpoint n alpha k ≤ hi := by
  have hkn : k < n := by
    by_contra hn
    have hz : k = n := by omega
    rw [hz, cdf_at_top] at htail
    linarith
  apply csSup_le
  · refine ⟨0, ⟨by constructor <;> norm_num, ?_⟩⟩
    rw [cdf_at_zero]
    linarith
  · intro q hq
    by_contra hnot
    have hmono := cdf_strictAnti hkn hhi hq.1 (lt_of_not_ge hnot)
    linarith [hq.2]

end Rhone.Statistics.ClopperPearson
