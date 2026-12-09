/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Rhone.MarkovChain.RateChain

/-! # A coefficient criterion for finite monomial duality -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MvPolynomial Rhone.MarkovChain

variable {ι σ : Type*} [Fintype ι]

noncomputable def monomialRateMatrix (a : ι ↪ (σ →₀ ℕ))
    (L : MvPolynomial σ ℝ → MvPolynomial σ ℝ) : Matrix ι ι ℝ :=
  fun i j => (L (monomial (a i) 1)).coeff (a j)

def IsMonomialGeneratorDual (a : ι ↪ (σ →₀ ℕ))
    (L : MvPolynomial σ ℝ → MvPolynomial σ ℝ) (R : RateChain ι) : Prop :=
  ∀ i, L (monomial (a i) 1) = ∑ j, monomial (a j) (R.Q i j)

private theorem coeff_sum_embedded_monomials (a : ι ↪ (σ →₀ ℕ)) (b : ι → ℝ) (i : ι) :
    (∑ j, (monomial (a j) (b j) : MvPolynomial σ ℝ)).coeff (a i) = b i := by
  classical
  rw [coeff_sum, sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_monomial, ite_eq_right (fun h => hji (a.injective h))]
  · simp

private theorem coeff_sum_embedded_monomials_outside (a : ι ↪ (σ →₀ ℕ)) (b : ι → ℝ)
    (d : σ →₀ ℕ) (hd : d ∉ Set.range a) :
    (∑ j, (monomial (a j) (b j) : MvPolynomial σ ℝ)).coeff d = 0 := by
  classical
  rw [coeff_sum]
  exact sum_eq_zero fun j _ => by
    rw [coeff_monomial, ite_eq_right (fun h => hd ⟨j, h⟩)]

theorem IsMonomialGeneratorDual.rateMatrix {a : ι ↪ (σ →₀ ℕ)}
    {L : MvPolynomial σ ℝ → MvPolynomial σ ℝ} {R : RateChain ι}
    (h : IsMonomialGeneratorDual a L R) : R.Q = monomialRateMatrix a L := by
  ext i j
  change R.Q i j = (L (monomial (a i) 1)).coeff (a j)
  rw [h i, coeff_sum_embedded_monomials]

private theorem rateChain_eq_of_rateMatrix_eq {A B : RateChain ι} (h : A.Q = B.Q) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem existsUnique_monomialGeneratorDual_iff (a : ι ↪ (σ →₀ ℕ))
    (L : MvPolynomial σ ℝ → MvPolynomial σ ℝ) :
    (∃! R : RateChain ι, IsMonomialGeneratorDual a L R) ↔
      (∀ i d, d ∉ Set.range a → (L (monomial (a i) 1)).coeff d = 0) ∧
      (∀ i j, i ≠ j → 0 ≤ monomialRateMatrix a L i j) ∧
      (∀ i, ∑ j, monomialRateMatrix a L i j = 0) := by
  constructor
  · rintro ⟨R, hR, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i d hd
      rw [hR i]
      exact coeff_sum_embedded_monomials_outside a (R.Q i) d hd
    · rw [← hR.rateMatrix]
      exact R.off_diag_nonneg
    · rw [← hR.rateMatrix]
      exact R.row_sum
  · rintro ⟨hclosed, hsign, hsum⟩
    let R : RateChain ι := ⟨monomialRateMatrix a L, hsign, hsum⟩
    refine ⟨R, ?_, ?_⟩
    · intro i
      ext d
      by_cases hd : d ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hd
        rw [coeff_sum_embedded_monomials]
        rfl
      · rw [hclosed i d hd, coeff_sum_embedded_monomials_outside a (R.Q i) d hd]
    · intro R' hR'
      exact rateChain_eq_of_rateMatrix_eq hR'.rateMatrix

end Rhone.Coalescent
