/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.OptimumEffectTransport
public import Rhone.MarkovChain.PerronFrobenius.FiniteRowDefect

/-! # Mass and discrepancy decomposition for optimum-to-effect transport -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Finset Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
private theorem scale_vecMul (v : A → ℝ) (G : Matrix A A ℝ) (s : ℝ) (j : A) :
    ((fun i => s * v i) ᵥ* G) j = s * (v ᵥ* G) j := by
  simp only [vecMul, dotProduct, mul_assoc, mul_sum]

variable (c u x s : ℝ) (ν μ : A → ℝ) (G : Matrix A A ℝ) (t : ℕ)

local notation "W" => optimumEffectMatrix c (fun j => u * ν j) G
local notation "v" => (Option.elim' x (fun j => s * μ j))
local notation "out" => (v ᵥ* (W)^t)
local notation "E" => (fun j => (μ ᵥ* G ^ t) j)
local notation "cohort" k => (fun j => (ν ᵥ* G ^ k) j)

private theorem out_eq_cohort_sum :
    out = (fun j => s * Option.elim' 0 E j) + (fun j => x * c^t * Option.elim' 1 (0 : A → ℝ) j)
      + (fun j => x * u * (∑ k ∈ range t,
          fun l => c ^ (t-1-k) * Option.elim' 0 (cohort k) l) j) := by
  funext j
  cases j with
  | none =>
    rw [optimumEffect_pow_none]
    simp [Finset.sum_apply]
  | some j =>
    rw [optimumEffect_pow_some]
    simp only [Option.elim'_none, Option.elim'_some, scale_vecMul, Pi.add_apply, Pi.zero_apply,
      mul_zero, add_zero, Finset.sum_apply]
    have hsum :
        (∑ k ∈ range t, c ^ (t-1-k) * (u * (ν ᵥ* G ^ k) j)) =
          u * ∑ k ∈ range t, c ^ (t-1-k) * (ν ᵥ* G ^ k) j := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hsum]
    ring

theorem optimumEffect_total_mass :
    (∑ j, out j) =
      s * (∑ j, E j) + x * c ^ t +
        x * u * ∑ k ∈ range t, c ^ (t-1-k) * ∑ j, (cohort k) j := by
  rw [out_eq_cohort_sum c u x s ν μ G t]
  simp only [Pi.add_apply, sum_add_distrib, ← mul_sum, Fintype.sum_option,
    Option.elim'_none, Option.elim'_some, Pi.zero_apply, sum_const_zero, add_zero, zero_add,
    mul_one]
  congr 1
  congr 1
  simp only [Finset.sum_apply, Option.elim'_none, Option.elim'_some, mul_zero, sum_const_zero,
    zero_add]
  rw [sum_comm]
  simp_rw [← mul_sum]

theorem optimumEffect_defect_le (p : A → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    finiteRowDefect (Option.elim' 0 p) out ≤
      s * finiteRowDefect p E + 2 * x * c^t +
        x * u * ∑ k ∈ range t, c ^ (t-1-k) * finiteRowDefect p (cohort k) := by
  let P := Option.elim' 0 p
  have hzero (a : A → ℝ) : finiteRowDefect P (Option.elim' 0 a) = finiteRowDefect p a := by
    unfold finiteRowDefect
    simp only [P, Fintype.sum_option, Option.elim'_none, Option.elim'_some, zero_add,
      mul_zero, sub_self, abs_zero, zero_add]
  have hunit : finiteRowDefect P (Option.elim' 1 (0 : A → ℝ)) = 2 := by
    unfold finiteRowDefect
    simp only [P, Fintype.sum_option, Option.elim'_none, Option.elim'_some, Pi.zero_apply,
      sum_const_zero, add_zero, sub_zero, abs_one, one_mul, zero_sub, abs_neg]
    simp_rw [abs_of_nonneg (hp₀ _)]
    rw [hp]
    norm_num
  rw [out_eq_cohort_sum c u x s ν μ G t]
  apply (finiteRowDefect_add_le _ _ _).trans
  apply add_le_add
  · apply (finiteRowDefect_add_le _ _ _).trans
    rw [finiteRowDefect_mul _ _ _ hs, finiteRowDefect_mul _ _ _ (mul_nonneg hx (pow_nonneg hc _)),
      hzero, hunit]
    ring_nf
    exact le_rfl
  · rw [finiteRowDefect_mul _ _ _ (mul_nonneg hx hu)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx hu)
    apply (finiteRowDefect_sum_le _ _ _).trans
    apply sum_le_sum
    intro k _
    rw [finiteRowDefect_mul _ _ _ (pow_nonneg hc _), hzero]

end Rhone.MarkovChain
