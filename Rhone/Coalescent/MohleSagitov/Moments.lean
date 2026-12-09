/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsAncestral
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Logic.Equiv.Fintype

/-! # General Cannings factorial-moment sampling recursion -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset

theorem prod_descFactorial_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν k : ι → ℕ) (i : ι) :
    (∏ j, (ν j).descFactorial (Function.update k i (k i + 1) j)) =
      (ν i).descFactorial (k i + 1) * ∏ j ∈ univ.erase i, (ν j).descFactorial (k j) := by
  have h : (fun j => (ν j).descFactorial (Function.update k i (k i + 1) j)) =
      Function.update (fun j => (ν j).descFactorial (k j)) i
        ((ν i).descFactorial (k i + 1)) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [h, prod_update_of_mem (mem_univ i)]
  simp only [sdiff_singleton_eq_erase]

theorem sum_mul_prod_descFactorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν k : ι → ℕ) :
    (∑ i, ν i) * (∏ j, (ν j).descFactorial (k j)) =
      (∑ i, k i) * (∏ j, (ν j).descFactorial (k j)) +
        ∑ i, ∏ j, (ν j).descFactorial (Function.update k i (k i + 1) j) := by
  have h (i : ι) : ν i * (∏ j, (ν j).descFactorial (k j)) =
      k i * (∏ j, (ν j).descFactorial (k j)) +
        ∏ j, (ν j).descFactorial (Function.update k i (k i + 1) j) := by
    rw [prod_descFactorial_update,
      ← mul_prod_erase univ (fun j => (ν j).descFactorial (k j)) (mem_univ i)]
    have hi := Nat.descFactorial_mul_self (ν i) (k i)
    nlinarith [congrArg (fun n => n * ∏ j ∈ univ.erase i,
      (ν j).descFactorial (k j)) hi]
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => h i

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset

variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)

/-- Source: mohle_sagitov1999_preprint, eq. (4), (16), pp. 2, 4. -/
noncomputable def labelledFactorialMoment (k : Fin N → ℕ) : ℝ :=
  ∑ ω, M.w ω * ∏ i, ((M.ν ω i).descFactorial (k i) : ℝ)

theorem labelledFactorialMoment_nonneg (k : Fin N → ℕ) :
    0 ≤ M.labelledFactorialMoment k := by
  exact sum_nonneg fun ω _ => mul_nonneg (M.w_nonneg ω)
    (prod_nonneg fun i _ => Nat.cast_nonneg _)

theorem labelledFactorialMoment_recursion (k : Fin N → ℕ) :
    (N : ℝ) * M.labelledFactorialMoment k =
      ((∑ i, k i : ℕ) : ℝ) * M.labelledFactorialMoment k +
        ∑ i, M.labelledFactorialMoment (Function.update k i (k i + 1)) := by
  have hω (ω : Ω) :
      (N : ℝ) * (∏ i, ((M.ν ω i).descFactorial (k i) : ℝ)) =
        ((∑ i, k i : ℕ) : ℝ) * (∏ i, ((M.ν ω i).descFactorial (k i) : ℝ)) +
          ∑ i, ∏ j, ((M.ν ω j).descFactorial
            (Function.update k i (k i + 1) j) : ℝ) := by
    have h := Coalescent.MohleSagitov.sum_mul_prod_descFactorial (M.ν ω) k
    rw [M.sum_ν ω] at h
    exact_mod_cast h
  unfold labelledFactorialMoment
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm (f := fun i ω => _),
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun ω _ => by
    rw [← Finset.mul_sum]
    nlinarith [congrArg (fun z => M.w ω * z) (hω ω)]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def labelledSamplingWeight (k : Fin N → ℕ) : ℝ :=
  M.labelledFactorialMoment k / (N.descFactorial (∑ i, k i) : ℝ)

theorem labelledSamplingWeight_recursion (k : Fin N → ℕ) (hk : ∑ i, k i < N) :
    M.labelledSamplingWeight k =
      ∑ i, M.labelledSamplingWeight (Function.update k i (k i + 1)) := by
  have hsum (i : Fin N) : ∑ j, Function.update k i (k i + 1) j = (∑ j, k j) + 1 := by
    rw [sum_update_of_mem (mem_univ i)]
    simp only [sdiff_singleton_eq_erase]
    have h := sum_erase_add univ k (mem_univ i)
    omega
  have hrec : ∑ i, M.labelledFactorialMoment (Function.update k i (k i + 1)) =
      ((N : ℝ) - ((∑ i, k i : ℕ) : ℝ)) * M.labelledFactorialMoment k := by
    have h := M.labelledFactorialMoment_recursion k
    linarith
  have hpos : (N : ℝ) - ((∑ i, k i : ℕ) : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hk.ne))
  simp only [labelledSamplingWeight, hsum]
  rw [← sum_div, hrec, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk.le]
  exact (mul_div_mul_left _ _ hpos).symm

theorem labelledFactorialMoment_perm (k : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    M.labelledFactorialMoment (fun i => k (σ i)) = M.labelledFactorialMoment k := by
  have h := M.exchangeable σ.symm
    (fun ν => ∏ i, ((ν i).descFactorial (k i) : ℝ))
  have he (ω : Ω) :
      (∏ i, ((M.ν ω (σ.symm i)).descFactorial (k i) : ℝ)) =
        ∏ i, ((M.ν ω i).descFactorial (k (σ i)) : ℝ) := by
    simpa using (Equiv.prod_comp σ
      (fun i => ((M.ν ω (σ.symm i)).descFactorial (k i) : ℝ))).symm
  simpa only [labelledFactorialMoment, he] using h

theorem labelledSamplingWeight_perm (k : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    M.labelledSamplingWeight (fun i => k (σ i)) = M.labelledSamplingWeight k := by
  simp only [labelledSamplingWeight, M.labelledFactorialMoment_perm, Equiv.sum_comp σ k]

theorem labelledSamplingWeight_update_eq (k : Fin N → ℕ) (p q : Fin N)
    (hpq : k p = k q) :
    M.labelledSamplingWeight (Function.update k p (k p + 1)) =
      M.labelledSamplingWeight (Function.update k q (k q + 1)) := by
  have he : (fun i => Function.update k p (k p + 1) (Equiv.swap p q i)) =
      Function.update k q (k q + 1) := by
    funext i
    by_cases hp : i = p
    · subst i
      by_cases h : p = q
      · subst q
        rw [Equiv.swap_apply_left]
      · simp [Equiv.swap_apply_left, h, Ne.symm h, hpq]
    · by_cases hq : i = q
      · subst i
        simp [hpq]
      · simp [Equiv.swap_apply_of_ne_of_ne hp hq, hp, hq]
  rw [← M.labelledSamplingWeight_perm _ (Equiv.swap p q), he]

theorem labelledSamplingWeight_occupied_recursion (k : Fin N → ℕ)
    (hk : ∑ i, k i < N) (s : Finset (Fin N)) (q : Fin N) (hq : q ∉ s)
    (hs : ∀ i, i ∉ s → k i = 0) :
    M.labelledSamplingWeight k =
      (∑ i ∈ s, M.labelledSamplingWeight (Function.update k i (k i + 1))) +
        ((N - s.card : ℕ) : ℝ) *
          M.labelledSamplingWeight (Function.update k q (k q + 1)) := by
  rw [M.labelledSamplingWeight_recursion k hk,
    ← sum_add_sum_compl s]
  congr 1
  have he : ∀ i ∈ sᶜ, M.labelledSamplingWeight (Function.update k i (k i + 1)) =
      M.labelledSamplingWeight (Function.update k q (k q + 1)) := by
    intro i hi
    apply M.labelledSamplingWeight_update_eq
    rw [hs i (mem_compl.mp hi), hs q hq]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin]

theorem labelledSamplingWeight_zero : M.labelledSamplingWeight (fun _ => 0) = 1 := by
  simp [labelledSamplingWeight, labelledFactorialMoment, M.sum_w]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
noncomputable def shapeSamplingWeight (s : Finset (Fin N)) (k : Fin N → ℕ) : ℝ :=
  (N.descFactorial s.card : ℝ) * M.labelledSamplingWeight k

theorem shapeSamplingWeight_recursion (s : Finset (Fin N)) (k : Fin N → ℕ)
    (hk : ∑ i, k i < N) (q : Fin N) (hq : q ∉ s)
    (hs : ∀ i, i ∉ s → k i = 0) :
    M.shapeSamplingWeight s k =
      (∑ i ∈ s, M.shapeSamplingWeight s (Function.update k i (k i + 1))) +
        M.shapeSamplingWeight (insert q s) (Function.update k q (k q + 1)) := by
  unfold shapeSamplingWeight
  rw [M.labelledSamplingWeight_occupied_recursion k hk s q hq hs,
    card_insert_of_notMem hq, Nat.descFactorial_succ, Nat.cast_mul,
    mul_add, Finset.mul_sum]
  ring

theorem shapeSamplingWeight_empty_zero :
    M.shapeSamplingWeight ∅ (fun _ => 0) = 1 := by
  simp [shapeSamplingWeight, M.labelledSamplingWeight_zero]

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem labelledFactorialMoment_eq_injection (s : Finset (Fin N)) (k : Fin N → ℕ)
    (hs : ∀ i, i ∉ s → k i = 0) (e : s ↪ Fin N) :
    M.labelledFactorialMoment k =
      ∑ ω, M.w ω * ∏ i : s, ((M.ν ω (e i)).descFactorial (k i) : ℝ) := by
  classical
  let σ : Equiv.Perm (Fin N) := Equiv.extendSubtype (Equiv.ofInjective e e.injective)
  have he (i : s) : σ i = e i := by
    exact Equiv.extendSubtype_apply_of_mem (Equiv.ofInjective e e.injective) i i.property
  have hp (ν : Fin N → ℕ) :
      (∏ i : s, ((ν i).descFactorial (k i) : ℝ)) =
        ∏ i, ((ν i).descFactorial (k i) : ℝ) := by
    rw [Finset.prod_coe_sort s (fun i : Fin N => ((ν i).descFactorial (k i) : ℝ))]
    apply Finset.prod_subset (subset_univ s)
    intro i _ hi
    rw [hs i hi]
    simp
  have h := M.exchangeable σ (fun ν => ∏ i : s, ((ν i).descFactorial (k i) : ℝ))
  simp only [he, hp] at h
  exact h.symm

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2. -/
theorem shapeSamplingWeight_eq_sum_injections (s : Finset (Fin N)) (k : Fin N → ℕ)
    (hs : ∀ i, i ∉ s → k i = 0) :
    M.shapeSamplingWeight s k =
      (∑ e : s ↪ Fin N,
        ∑ ω, M.w ω * ∏ i : s, ((M.ν ω (e i)).descFactorial (k i) : ℝ)) /
          (N.descFactorial (∑ i, k i) : ℝ) := by
  have he : ∀ e : s ↪ Fin N,
      (∑ ω, M.w ω * ∏ i : s, ((M.ν ω (e i)).descFactorial (k i) : ℝ)) =
        M.labelledFactorialMoment k :=
    fun e => (M.labelledFactorialMoment_eq_injection s k hs e).symm
  rw [sum_congr rfl (fun e _ => he e), sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  unfold shapeSamplingWeight labelledSamplingWeight
  ring

end Rhone.MarkovChain.CanningsModel
