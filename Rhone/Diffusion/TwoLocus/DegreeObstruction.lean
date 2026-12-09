/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusGenerator
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Recombination raises ambient total degree at every positive cap -/

@[expose] public section

noncomputable section
namespace Rhone.Diffusion

open Finset MvPolynomial

private abbrev Hap := Fin 2 × Fin 2
private abbrev Poly := MvPolynomial Hap ℝ

private theorem pderiv_X_pow_succ (g k : Hap) (n : ℕ) :
    pderiv g ((X k : Poly) ^ (n + 1)) =
      if g = k then C (((n : ℝ) + 1)) * X k ^ n else 0 := by
  by_cases h : g = k
  · subst g
    simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

private theorem pderiv_pderiv_X_pow_succ (g h k : Hap) (n : ℕ) :
    pderiv g (pderiv h ((X k : Poly) ^ (n + 1))) =
      if g = k ∧ h = k then C (((n : ℝ) + 1) * n) * X k ^ (n - 1) else 0 := by
  by_cases hh : h = k
  · by_cases hg : g = k
    · subst h
      subst g
      simp [map_mul, mul_assoc]
    · simp [hh, hg, pderiv_X_of_ne (Ne.symm hg)]
  · simp [hh]

private theorem neutralGenerator_X_pow_recombination (ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (k : Hap) (n : ℕ) :
    neutralGenerator 0 0 ρ πA πB ((X k : Poly) ^ (n + 1)) =
      (X k * (1 - X k) * (C (((n : ℝ) + 1) * n) * X k ^ (n - 1)) -
        C (ρ * ((n : ℝ) + 1)) * X k ^ (n + 1)) +
      C (ρ * ((n : ℝ) + 1)) * margA k.1 * margB k.2 * X k ^ n := by
  classical
  simp only [neutralGenerator]
  simp only [pderiv_pderiv_X_pow_succ]
  simp only [pderiv_X_pow_succ]
  simp only [mul_ite, mul_zero, ite_and, sum_ite_eq', mem_univ, ite_true]
  simp [neutralDrift, map_mul, pow_succ]
  ring

private theorem totalDegree_X_add_X_of_ne {τ : Type*} {g h : τ} (hgh : g ≠ h) :
    ((X g : MvPolynomial τ ℝ) + X h).totalDegree = 1 := by
  classical
  apply Nat.le_antisymm ((totalDegree_add _ _).trans_eq (by simp))
  have hsingle : Finsupp.single h 1 ≠ Finsupp.single g (1 : ℕ) := by
    intro he
    have hh := congrArg (fun f : τ →₀ ℕ => f g) he
    simp [Ne.symm hgh] at hh
  have hmem : Finsupp.single g 1 ∈ ((X g : MvPolynomial τ ℝ) + X h).support := by
    rw [mem_support_iff]
    simp [coeff_X, hsingle]
  simpa using le_totalDegree hmem

private theorem totalDegree_margA_two (i : Fin 2) :
    (margA (KB := 2) i).totalDegree = 1 := by
  rw [margA, Fin.sum_univ_two]
  exact totalDegree_X_add_X_of_ne (by simp)

private theorem totalDegree_margB_two (j : Fin 2) :
    (margB (KA := 2) j).totalDegree = 1 := by
  rw [margB, Fin.sum_univ_two]
  exact totalDegree_X_add_X_of_ne (by simp)

private theorem totalDegree_recombination_formula {τ : Type*} (ρ : ℝ) (hρ : ρ ≠ 0)
    (k : τ) (n : ℕ) {u v : MvPolynomial τ ℝ} (hu : u.totalDegree = 1)
    (hv : v.totalDegree = 1) :
    ((X k * (1 - X k) * (C (((n : ℝ) + 1) * n) * X k ^ (n - 1)) -
      C (ρ * ((n : ℝ) + 1)) * X k ^ (n + 1)) +
      C (ρ * ((n : ℝ) + 1)) * u * v * X k ^ n).totalDegree = n + 2 := by
  let A : MvPolynomial τ ℝ := X k * (1 - X k) * (C (((n : ℝ) + 1) * n) * X k ^ (n - 1))
  let B : MvPolynomial τ ℝ := C (ρ * ((n : ℝ) + 1)) * X k ^ (n + 1)
  let H : MvPolynomial τ ℝ := C (ρ * ((n : ℝ) + 1)) * u * v * X k ^ n
  change ((A - B) + H).totalDegree = n + 2
  have hA : A.totalDegree ≤ n + 1 := by
    by_cases hn : n = 0
    · simp [A, hn]
    · have h1 : ((1 : MvPolynomial τ ℝ) - X k).totalDegree ≤ 1 := by
        exact (totalDegree_sub _ _).trans_eq (by simp)
      have hm := totalDegree_mul (X k : MvPolynomial τ ℝ) (1 - X k)
      have hn' := totalDegree_mul (C (((n : ℝ) + 1) * n) : MvPolynomial τ ℝ) (X k ^ (n - 1))
      have h := totalDegree_mul (X k * (1 - X k) : MvPolynomial τ ℝ)
        (C (((n : ℝ) + 1) * n) * X k ^ (n - 1))
      simp only [totalDegree_X, totalDegree_C, totalDegree_X_pow, zero_add] at hm hn'
      change (X k * (1 - X k) * (C (((n : ℝ) + 1) * n) * X k ^ (n - 1)) :
        MvPolynomial τ ℝ).totalDegree ≤ n + 1
      omega
  have hB : B.totalDegree ≤ n + 1 :=
    (totalDegree_mul _ _).trans_eq (by simp only [totalDegree_C, totalDegree_X_pow, zero_add])
  have hAB : (A - B).totalDegree ≤ n + 1 :=
    (totalDegree_sub _ _).trans (max_le hA hB)
  have hC : (C (ρ * ((n : ℝ) + 1)) : MvPolynomial τ ℝ) ≠ 0 := by
    exact C_ne_zero.mpr (mul_ne_zero hρ (by positivity))
  have hA0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hB0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hX : (X k ^ n : MvPolynomial τ ℝ) ≠ 0 := pow_ne_zero _ (X_ne_zero k)
  have hH : H.totalDegree = n + 2 := by
    unfold H
    rw [totalDegree_mul_of_isDomain (mul_ne_zero (mul_ne_zero hC hA0) hB0) hX,
      totalDegree_mul_of_isDomain (mul_ne_zero hC hA0) hB0,
      totalDegree_mul_of_isDomain hC hA0, totalDegree_C, hu, hv, totalDegree_X_pow]
    omega
  have hlt : (A - B).totalDegree < H.totalDegree := by omega
  rw [totalDegree_add_eq_right_of_totalDegree_lt hlt, hH]

theorem neutralGenerator_recombination_X_pow_degree (ρ : ℝ) (hρ : ρ ≠ 0)
    (πA πB : Fin 2 → ℝ) (k : Fin 2 × Fin 2) (n : ℕ) :
    (neutralGenerator 0 0 ρ πA πB (X k ^ (n + 1))).totalDegree = n + 2 := by
  rw [neutralGenerator_X_pow_recombination]
  exact totalDegree_recombination_formula ρ hρ k n
    (totalDegree_margA_two k.1) (totalDegree_margB_two k.2)

theorem neutralGenerator_recombination_not_preserves_degree_cap (ρ : ℝ) (hρ : ρ ≠ 0)
    (πA πB : Fin 2 → ℝ) (d : ℕ) (hd : 0 < d) :
    ∃ f : MvPolynomial (Fin 2 × Fin 2) ℝ, f.totalDegree ≤ d ∧
      d < (neutralGenerator 0 0 ρ πA πB f).totalDegree := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  refine ⟨X (0, 0) ^ (n + 1), by simp, ?_⟩
  rw [neutralGenerator_recombination_X_pow_degree ρ hρ]
  omega

def biallelicSimplexPolynomial :
    MvPolynomial (Fin 2 × Fin 2) ℝ →+* MvPolynomial (Fin 3) ℝ :=
  eval₂Hom C fun k =>
    if k = (0, 0) then X 0 else if k = (0, 1) then X 1 else if k = (1, 0) then X 2
      else 1 - X 0 - X 1 - X 2

theorem neutralGenerator_recombination_affine_X_pow_degree (ρ : ℝ) (hρ : ρ ≠ 0)
    (πA πB : Fin 2 → ℝ) (n : ℕ) :
    (biallelicSimplexPolynomial
      (neutralGenerator 0 0 ρ πA πB (X (0, 0) ^ (n + 1)))).totalDegree = n + 2 := by
  have hx : biallelicSimplexPolynomial (X (0, 0)) = X 0 := by
    simp [biallelicSimplexPolynomial]
  have hA : biallelicSimplexPolynomial (margA (KB := 2) 0) = X 0 + X 1 := by
    simp [margA, Fin.sum_univ_two, biallelicSimplexPolynomial]
  have hB : biallelicSimplexPolynomial (margB (KA := 2) 0) = X 0 + X 2 := by
    simp [margB, Fin.sum_univ_two, biallelicSimplexPolynomial]
  have hC (a : ℝ) : biallelicSimplexPolynomial (C a) = C a := by
    simp [biallelicSimplexPolynomial]
  rw [neutralGenerator_X_pow_recombination]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, hx, hA, hB, hC]
  have hAdeg : ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) + X 1).totalDegree = 1 :=
    totalDegree_X_add_X_of_ne (by decide)
  have hBdeg : ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) + X 2).totalDegree = 1 :=
    totalDegree_X_add_X_of_ne (by decide)
  simpa only [map_add, map_mul, map_one] using
    totalDegree_recombination_formula ρ hρ (0 : Fin 3) n hAdeg hBdeg

theorem neutralGenerator_recombination_not_preserves_affine_degree_cap (ρ : ℝ) (hρ : ρ ≠ 0)
    (πA πB : Fin 2 → ℝ) (d : ℕ) (hd : 0 < d) :
    ∃ f : MvPolynomial (Fin 2 × Fin 2) ℝ, (biallelicSimplexPolynomial f).totalDegree ≤ d ∧
      d < (biallelicSimplexPolynomial (neutralGenerator 0 0 ρ πA πB f)).totalDegree := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  refine ⟨X (0, 0) ^ (n + 1), ?_, ?_⟩
  · simp [biallelicSimplexPolynomial]
  · rw [neutralGenerator_recombination_affine_X_pow_degree ρ hρ]
    omega

end Rhone.Diffusion
