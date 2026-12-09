/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SelectionInference.WrightFisherSampleInformation
public import Mathlib.RingTheory.Polynomial.Bernstein

/-! # Exact composition of hypergeometric sample projections -/

@[expose] public section

namespace Rhone.Statistics.WrightFisherSampleInformation

open Finset Polynomial Rhone.MarkovChain

private def hypergeomRat (n m : ℕ) (j : Fin (n + 1)) (i : Fin (m + 1)) : ℚ :=
  ((j.val.choose i.val : ℚ) * ((n - j.val).choose (m - i.val) : ℚ)) / (n.choose m : ℚ)

private theorem cast_hypergeomRat (n m : ℕ) (hm : m ≤ n)
    (j : Fin (n + 1)) (i : Fin (m + 1)) :
    (hypergeomRat n m j i : ℝ) = (hypergeometricObservation n m hm j).mass i := by
  simp [hypergeomRat, hypergeometricObservation]

private theorem hypergeom_comp_apply_binom (n k m : ℕ) (hk : k ≤ n) (hm : m ≤ k)
    (p : ℝ) (i : Fin (m + 1)) :
    (∑ j : Fin (n + 1), binomRow n p j *
      ∑ z : Fin (k + 1), (hypergeometricObservation n k hk j).mass z *
        (hypergeometricObservation k m hm z).mass i) =
      binomRow m p i := by
  calc
    _ = ∑ z : Fin (k + 1), (∑ j : Fin (n + 1), binomRow n p j *
        (hypergeometricObservation n k hk j).mass z) *
        (hypergeometricObservation k m hm z).mass i := by
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [hypergeometric_binomial_comp n k hk p]
      exact hypergeometric_binomial_comp k m hm p i

theorem hypergeometricObservation_comp (n k m : ℕ) (hk : k ≤ n) (hm : m ≤ k)
    (j : Fin (n + 1)) (i : Fin (m + 1)) :
    (∑ z : Fin (k + 1), (hypergeometricObservation n k hk j).mass z *
      (hypergeometricObservation k m hm z).mass i) =
      (hypergeometricObservation n m (hm.trans hk) j).mass i := by
  let d (j : Fin (n + 1)) : ℚ := (∑ z : Fin (k + 1), hypergeomRat n k j z *
    hypergeomRat k m z i) - hypergeomRat n m j i
  have hd (j : Fin (n + 1)) : (d j : ℝ) =
      (∑ z : Fin (k + 1), (hypergeometricObservation n k hk j).mass z *
        (hypergeometricObservation k m hm z).mass i) -
        (hypergeometricObservation n m (hm.trans hk) j).mass i := by
    unfold d
    rw [Rat.cast_sub, Rat.cast_sum]
    simp only [Rat.cast_mul, cast_hypergeomRat _ _ hk, cast_hypergeomRat _ _ hm,
      cast_hypergeomRat _ _ (hm.trans hk)]
  have hr (p : ℝ) : ∑ j : Fin (n + 1), binomRow n p j * (d j : ℝ) = 0 := by
    simp_rw [hd, mul_sub, sum_sub_distrib, hypergeom_comp_apply_binom n k m hk hm p,
      hypergeometric_binomial_comp n m (hm.trans hk) p i, sub_self]
  have hp : ∑ j : Fin (n + 1), d j • bernsteinPolynomial ℚ n j = 0 := by
    apply Polynomial.funext
    intro p
    apply Rat.cast_injective (α := ℝ)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_zero,
      smul_eq_mul, bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub,
      eval_one, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_one, Rat.cast_zero]
    simpa only [binomRow, mul_comm (d _ : ℝ)] using hr (p : ℝ)
  have hz : d j = 0 :=
    (Fintype.linearIndependent_iff.mp (bernsteinPolynomial.linearIndependent n) d hp) j
  have hf := hd j
  rw [hz, Rat.cast_zero] at hf
  exact sub_eq_zero.mp hf.symm

theorem hypergeometricObservation_refl (n : ℕ) (j i : Fin (n + 1)) :
    (hypergeometricObservation n n le_rfl j).mass i = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [hypergeometricObservation]
  · by_cases hj : j.val < i.val
    · simp [hypergeometricObservation, h, Nat.choose_eq_zero_of_lt hj]
    · have h' : i.val < j.val := by
        have he : j.val ≠ i.val := fun he => h (Fin.ext he)
        omega
      have hbad : n - j.val < n - i.val := by have := j.is_le; omega
      simp [hypergeometricObservation, h, Nat.choose_eq_zero_of_lt hbad]

theorem hypergeometricObservation_mass_zero_of_endpoint (n m : ℕ) (hm : m ≤ n)
    (i : Fin (m + 1)) (hi : 0 < i.val) (him : i.val < m)
    (j : Fin (n + 1)) (hj : ¬(0 < j.val ∧ j.val < n)) :
    (hypergeometricObservation n m hm j).mass i = 0 := by
  rcases (show j.val = 0 ∨ j.val = n by have := j.isLt; omega) with h0 | hn
  · simp [hypergeometricObservation, h0, Nat.choose_eq_zero_of_lt hi]
  · have hmi : 0 < m - i.val := Nat.sub_pos_of_lt him
    simp [hypergeometricObservation, hn, Nat.choose_eq_zero_of_lt hmi]

end Rhone.Statistics.WrightFisherSampleInformation
