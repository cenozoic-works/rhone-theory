/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Product-moment generator identity for interacting Wright–Fisher diffusions -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.IslandMomentDuality

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def prodMonomial (n : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ l, x l ^ n l

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def coordDeriv (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def interactingWFGen (q : ι → ι → ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, (1 / 2 * x i * (1 - x i) * coordDeriv (coordDeriv f i) i x +
    ∑ j, q i j * (x j - x i) * coordDeriv f i x)

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def spatialKingmanGen (q : ι → ι → ℝ) (u : (ι → ℕ) → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ i, (((n i).choose 2 : ℕ) : ℝ) * (u (Function.update n i (n i - 1)) - u n) +
    ∑ i, ∑ j, if j = i then 0 else
      (n i : ℝ) * q i j *
        (u (Function.update (Function.update n i (n i - 1)) j (n j + 1)) - u n)

theorem prodMonomial_update (n : ι → ℕ) (x : ι → ℝ) (j : ι) (v : ℕ) :
    prodMonomial (Function.update n j v) x = x j ^ v * ∏ l ∈ univ.erase j, x l ^ n l := by
  unfold prodMonomial
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem prodMonomial_eq (n : ι → ℕ) (x : ι → ℝ) (j : ι) :
    prodMonomial n x = x j ^ n j * ∏ l ∈ univ.erase j, x l ^ n l := by
  have := prodMonomial_update n x j (n j)
  rwa [Function.update_eq_self] at this

theorem prodMonomial_update_succ (n : ι → ℕ) (x : ι → ℝ) (j : ι) :
    prodMonomial (Function.update n j (n j + 1)) x = x j * prodMonomial n x := by
  rw [prodMonomial_update, prodMonomial_eq n x j, pow_succ]
  ring

private theorem prod_update_real (x : ι → ℝ) (i : ι) (t : ℝ) :
    ∏ l ∈ univ.erase i, Function.update x i t l ^ (0 : ℕ) = 1 := by simp

theorem prodMonomial_coordUpdate (n : ι → ℕ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    prodMonomial n (Function.update x i t) = t ^ n i * ∏ l ∈ univ.erase i, x l ^ n l := by
  rw [prodMonomial_eq n _ i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

private theorem deriv_pow_real (k : ℕ) (a : ℝ) :
    deriv (fun t : ℝ => t ^ k) a = k * a ^ (k - 1) := by
  simp

theorem coordDeriv_prodMonomial (n : ι → ℕ) (i : ι) (y : ι → ℝ) :
    coordDeriv (prodMonomial n) i y =
      (n i : ℝ) * y i ^ (n i - 1) * ∏ l ∈ univ.erase i, y l ^ n l := by
  unfold coordDeriv
  simp only [prodMonomial_coordUpdate]
  rw [deriv_mul_const_field, deriv_pow_real]

theorem coordDeriv_coordDeriv_prodMonomial (n : ι → ℕ) (i : ι) (x : ι → ℝ) :
    coordDeriv (coordDeriv (prodMonomial n) i) i x =
      (n i : ℝ) * (((n i - 1 : ℕ) : ℝ) * x i ^ (n i - 1 - 1)) *
        ∏ l ∈ univ.erase i, x l ^ n l := by
  unfold coordDeriv
  have h : ∀ t : ℝ, coordDeriv (prodMonomial n) i (Function.update x i t) =
      (n i : ℝ) * t ^ (n i - 1) * ∏ l ∈ univ.erase i, x l ^ n l := by
    intro t
    rw [coordDeriv_prodMonomial, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  simp only [coordDeriv] at h
  simp only [h]
  rw [deriv_mul_const_field, deriv_const_mul_field, deriv_pow_real]

private theorem kernel_second (a : ℕ) (x : ℝ) :
    x * (1 - x) * ((a : ℝ) * (((a - 1 : ℕ) : ℝ) * x ^ (a - 1 - 1))) =
      (a : ℝ) * ((a : ℝ) - 1) * (x ^ (a - 1) - x ^ a) := by
  rcases a with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

private theorem kernel_first (a : ℕ) (x y c : ℝ) :
    (y - x) * ((a : ℝ) * x ^ (a - 1) * c) = (a : ℝ) * (x ^ (a - 1) * y * c - x ^ a * c) := by
  rcases a with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem interactingWFGen_prodMonomial (q : ι → ι → ℝ) (n : ι → ℕ) (x : ι → ℝ) :
    interactingWFGen q (prodMonomial n) x =
      spatialKingmanGen q (fun m => prodMonomial m x) n := by
  unfold interactingWFGen spatialKingmanGen
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [coordDeriv_coordDeriv_prodMonomial, prodMonomial_update, prodMonomial_eq n x i,
      Nat.cast_choose_two]
    have h := kernel_second (n i) (x i)
    set c := ∏ l ∈ univ.erase i, x l ^ n l
    calc 1 / 2 * x i * (1 - x i) * ((n i : ℝ) * (((n i - 1 : ℕ) : ℝ) * x i ^ (n i - 1 - 1)) * c)
        = 1 / 2 * c * (x i * (1 - x i) * ((n i : ℝ) * (((n i - 1 : ℕ) : ℝ) *
            x i ^ (n i - 1 - 1)))) := by ring
      _ = _ := by rw [h]; ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [hji, ↓reduceIte]
      rw [coordDeriv_prodMonomial]
      have hj : Function.update n i (n i - 1) j + 1 = n j + 1 := by
        rw [Function.update_of_ne hji]
      rw [← hj, prodMonomial_update_succ, prodMonomial_update, prodMonomial_eq n x i]
      have h := kernel_first (n i) (x i) (x j) (∏ l ∈ univ.erase i, x l ^ n l)
      have h' : q i j * (x j - x i) * (↑(n i) * x i ^ (n i - 1) * ∏ l ∈ univ.erase i, x l ^ n l) =
          q i j * ((x j - x i) *
            (↑(n i) * x i ^ (n i - 1) * ∏ l ∈ univ.erase i, x l ^ n l)) := by ring
      rw [h', h]
      ring

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
def transposeWitnessQ : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1 / 2, 1 / 7], ![2 / 3, 0, 1 / 5], ![1 / 4, 3 / 5, 0]]

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem interacting_wf_transposed_q_false :
    ∃ (q : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℕ) (x : Fin 3 → ℝ),
      interactingWFGen q (prodMonomial n) x ≠
        spatialKingmanGen (fun i j => q j i) (fun m => prodMonomial m x) n := by
  refine ⟨transposeWitnessQ, ![0, 0, 1], ![1, 0, 0], ?_⟩
  rw [interactingWFGen_prodMonomial]
  unfold spatialKingmanGen prodMonomial
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Function.update_apply, transposeWitnessQ]
  norm_num [Fin.ext_iff]

end Rhone.Coalescent.IslandMomentDuality
