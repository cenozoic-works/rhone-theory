/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.DistinctIdentity
public import Rhone.Coalescent.MohleSagitov.CentralDistinctErrorReal

/-! # Pair moments of an exchangeable offspring model against distinct-index sums -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset
open Rhone.Coalescent Rhone.MarkovChain

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_w_prod_injective (M : CanningsModel N Ω) {r : ℕ} (hr : r ≤ N) (e : Fin r → Fin N)
    (he : Function.Injective e) (b : Fin r → ℕ) :
    ∑ ω, M.w ω * ∏ t, ((M.ν ω (e t)).descFactorial (b t) : ℝ) =
      M.canonicalFactorialMoment b := by
  classical
  let q : Fin r → Fin N := Fin.castLE hr
  have hq : Function.Injective q := Fin.castLE_injective hr
  let eq : Set.range q ≃ Set.range e :=
    (Equiv.ofInjective q hq).symm.trans (Equiv.ofInjective e he)
  let σ : Equiv.Perm (Fin N) := Equiv.extendSubtype eq
  have hσ : ∀ t, σ (q t) = e t := by
    intro t
    have h := Equiv.extendSubtype_apply_of_mem eq (q t) (Set.mem_range_self t)
    rw [h]
    simp [eq]
  have h := M.exchangeable σ (fun ν => ∏ t : Fin r, ((ν (q t)).descFactorial (b t) : ℝ))
  simp only [hσ] at h
  unfold CanningsModel.canonicalFactorialMoment
  simp only [hr, ↓reduceDIte]
  exact h

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_w_pair_eq (M : CanningsModel N Ω) (hN : 2 ≤ N) (a b : ℕ) :
    ∑ ω, M.w ω * ((∑ i, ((M.ν ω i).descFactorial a : ℝ)) * (∑ j, ((M.ν ω j).descFactorial b : ℝ)) -
      ∑ i, ((M.ν ω i).descFactorial a : ℝ) * ((M.ν ω i).descFactorial b : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) * M.canonicalFactorialMoment ![a, b] := by
  classical
  have hpair : ∀ i j : Fin N, i ≠ j →
      ∑ ω, M.w ω * (((M.ν ω i).descFactorial a : ℝ) * ((M.ν ω j).descFactorial b : ℝ)) =
        M.canonicalFactorialMoment ![a, b] := by
    intro i j hij
    have hinj : Function.Injective (![i, j] : Fin 2 → Fin N) := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hij]
    have h := sum_w_prod_injective M hN ![i, j] hinj ![a, b]
    simpa [Fin.prod_univ_two] using h
  have hexp : ∀ ω, (∑ i, ((M.ν ω i).descFactorial a : ℝ)) *
        (∑ j, ((M.ν ω j).descFactorial b : ℝ)) -
      ∑ i, ((M.ν ω i).descFactorial a : ℝ) * ((M.ν ω i).descFactorial b : ℝ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ((M.ν ω i).descFactorial a : ℝ) *
        ((M.ν ω j).descFactorial b : ℝ) := by
    intro ω
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    ring
  have h1 : ∑ ω, M.w ω * ((∑ i, ((M.ν ω i).descFactorial a : ℝ)) *
      (∑ j, ((M.ν ω j).descFactorial b : ℝ)) -
      ∑ i, ((M.ν ω i).descFactorial a : ℝ) * ((M.ν ω i).descFactorial b : ℝ)) =
      ∑ ω, ∑ i, ∑ j ∈ Finset.univ.erase i, M.w ω * (((M.ν ω i).descFactorial a : ℝ) *
        ((M.ν ω j).descFactorial b : ℝ)) :=
    Finset.sum_congr rfl fun ω _ => by
      rw [hexp ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ i : Fin N, ∑ ω, ∑ j ∈ Finset.univ.erase i, M.w ω * (((M.ν ω i).descFactorial a : ℝ) *
      ((M.ν ω j).descFactorial b : ℝ)) = ((N : ℝ) - 1) * M.canonicalFactorialMoment ![a, b] := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => M.canonicalFactorialMoment ![a, b])
      (fun j hj => hpair i j (Finset.ne_of_mem_erase hj).symm)]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [Nat.cast_sub (by omega : 1 ≤ N)]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem offspringDistinct_two (M : CanningsModel N Ω) (ω : Ω) (a b : ℕ) :
    offspringDistinct M ω ![a, b] =
      offP (M.ν ω) a * offP (M.ν ω) b - offP (M.ν ω) (a + b) := by
  classical
  unfold offspringDistinct offP
  let e : (Fin 2 → Fin N) ≃ Fin N × Fin N := finTwoArrowEquiv (Fin N)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinj : ∀ i j : Fin N, Function.Injective (e.symm (i, j)) ↔ i ≠ j := by
    intro i j
    constructor
    · intro h hij
      have := @h 0 1 (by simp [e, finTwoArrowEquiv, hij])
      exact absurd this (by decide)
    · intro hij x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [e, finTwoArrowEquiv, Ne.symm hij]
  have h1 : ∀ i : Fin N, ∑ j : Fin N, (if Function.Injective (e.symm (i, j)) then
      ∏ t, offspringProportion M ω (e.symm (i, j) t) ^ (![a, b] : Fin 2 → ℕ) t else 0) =
      offspringProportion M ω i ^ a * (∑ j, offspringProportion M ω j ^ b -
        offspringProportion M ω i ^ b) := by
    intro i
    have hj : ∀ j : Fin N, (if Function.Injective (e.symm (i, j)) then
        ∏ t, offspringProportion M ω (e.symm (i, j) t) ^ (![a, b] : Fin 2 → ℕ) t else 0) =
        offspringProportion M ω i ^ a * offspringProportion M ω j ^ b -
          if i = j then offspringProportion M ω i ^ a * offspringProportion M ω j ^ b else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp [hinj]
      · simp [hij, Fin.prod_univ_two, e, finTwoArrowEquiv]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [← pow_add]
  rfl

end Rhone.Coalescent.MohleSagitov.XiExpansion
