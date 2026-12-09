/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.MarkovChain.MoranMutationStationary
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

/-! # MoranHahn -/
@[expose] public section

namespace Rhone.MarkovChain

open Polynomial Finset
open scoped BigOperators

noncomputable def hahnFall (k : ℕ) (x : ℝ) : ℝ :=
  (descPochhammer ℝ k).eval x

private theorem fall_succ (k : ℕ) (x : ℝ) :
    hahnFall (k+1) x = hahnFall k x * (x-k) :=
  descPochhammer_succ_eval k x

private theorem fall_zero (x : ℝ) : hahnFall 0 x = 1 := by
  simp [hahnFall]

private theorem fall_forward (k : ℕ) (x : ℝ) :
    hahnFall (k+1) (x+1) - hahnFall (k+1) x = (k+1 : ℝ) * hahnFall k x := by
  induction k with
  | zero => simp [fall_succ, fall_zero]
  | succ k ih =>
    rw [fall_succ (k+1) (x+1), fall_succ (k+1) x, Nat.cast_succ]
    rw [sub_eq_iff_eq_add.mp ih, fall_succ k x]
    ring

private theorem fall_backward_mul (k : ℕ) (x : ℝ) :
    x * hahnFall k (x-1) = hahnFall (k+1) x := by
  induction k with
  | zero => simp [fall_succ, fall_zero]
  | succ k ih =>
    rw [fall_succ (k+1), fall_succ k (x-1), ← mul_assoc, ih, Nat.cast_succ]
    ring

private theorem fall_backward (k : ℕ) (x : ℝ) :
    hahnFall (k+1) (x-1) - hahnFall (k+1) x = -(k+1 : ℝ) * hahnFall k (x-1) := by
  have h := fall_forward k (x-1)
  rw [sub_add_cancel] at h
  linarith

noncomputable def moranHahnOperator (N eta : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (N-x)*(eta+x)*(f (x+1)-f x) + x*(eta+N-x)*(f (x-1)-f x)

noncomputable def moranHahnEigenvalue (eta : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ)-1+2*eta)

noncomputable def moranHahnUpCoeff (N eta : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ)+1)*(N-k)*(eta+k)

theorem moranHahnOperator_fall (N eta x : ℝ) (k : ℕ) :
    moranHahnOperator N eta (hahnFall (k+1)) x =
      moranHahnUpCoeff N eta k * hahnFall k x -
        moranHahnEigenvalue eta (k+1) * hahnFall (k+1) x := by
  rw [moranHahnOperator, fall_forward, fall_backward]
  have hb := fall_backward_mul k x
  have hf := fall_succ k x
  calc
    _ = (N-x)*(eta+x)*((k+1 : ℝ)*hahnFall k x) -
        (eta+N-x)*(k+1 : ℝ)*(x*hahnFall k (x-1)) := by ring
    _ = _ := by
      rw [hb, hf]
      simp only [moranHahnUpCoeff, moranHahnEigenvalue, Nat.cast_succ]
      ring

noncomputable def moranHahnCoeff (N eta : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range k, (moranHahnEigenvalue eta j - moranHahnEigenvalue eta n) /
    moranHahnUpCoeff N eta j

noncomputable def moranHahnPartial (N eta : ℝ) (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k+1), C (moranHahnCoeff N eta n j) * descPochhammer ℝ j

noncomputable def moranHahn (N eta : ℝ) (n : ℕ) : ℝ[X] :=
  moranHahnPartial N eta n n

private theorem hahn_rec (N eta : ℝ) (n k : ℕ) (h : moranHahnUpCoeff N eta k ≠ 0) :
    moranHahnCoeff N eta n (k+1) * moranHahnUpCoeff N eta k =
      moranHahnCoeff N eta n k * (moranHahnEigenvalue eta k - moranHahnEigenvalue eta n) := by
  simp only [moranHahnCoeff, prod_range_succ]
  rw [mul_assoc, div_mul_cancel₀ _ h]

private theorem hahn_partial_succ (N eta x : ℝ) (n k : ℕ) :
    (moranHahnPartial N eta n (k+1)).eval x =
    (moranHahnPartial N eta n k).eval x + moranHahnCoeff N eta n (k+1)*hahnFall (k+1) x := by
  unfold moranHahnPartial
  rw [sum_range_succ, eval_add, eval_mul, eval_C, hahnFall]

private theorem hahn_up_pos {N eta : ℝ} (heta : 0 < eta) (k : ℕ) (hk : (k : ℝ) < N) :
    0 < moranHahnUpCoeff N eta k := by
  unfold moranHahnUpCoeff
  positivity

private theorem hahn_partial_operator (N eta : ℝ) (heta : 0 < eta)
    (n k : ℕ) (hk : (k : ℝ) ≤ N) (x : ℝ) :
    moranHahnOperator N eta (moranHahnPartial N eta n k).eval x =
      -moranHahnEigenvalue eta n * (moranHahnPartial N eta n k).eval x +
      moranHahnCoeff N eta n k * (moranHahnEigenvalue eta n - moranHahnEigenvalue eta k) *
        hahnFall k x := by
  induction k with
  | zero =>
    simp [moranHahnOperator, moranHahnPartial, moranHahnCoeff, moranHahnEigenvalue, fall_zero]
  | succ k ih =>
    have hk' : (k : ℝ) < N := by rw [Nat.cast_succ] at hk; linarith
    have hrec := hahn_rec N eta n k (hahn_up_pos heta k hk').ne'
    have hpart :
        moranHahnOperator N eta (moranHahnPartial N eta n (k+1)).eval x =
          moranHahnOperator N eta (moranHahnPartial N eta n k).eval x +
            moranHahnCoeff N eta n (k+1) * moranHahnOperator N eta (hahnFall (k+1)) x := by
      unfold moranHahnOperator
      simp only [hahn_partial_succ]
      ring
    rw [hpart, ih hk'.le, moranHahnOperator_fall, hahn_partial_succ]
    linear_combination hrec * hahnFall k x

theorem moranHahn_eigen (N eta : ℝ) (heta : 0 < eta)
    (n : ℕ) (hn : (n : ℝ) ≤ N) (x : ℝ) :
    moranHahnOperator N eta (moranHahn N eta n).eval x =
      -moranHahnEigenvalue eta n * (moranHahn N eta n).eval x := by
  simpa [moranHahn] using hahn_partial_operator N eta heta n n hn x

theorem moranHahn_eval_zero (N eta : ℝ) (n : ℕ) :
    (moranHahn N eta n).eval 0 = 1 := by
  classical
  simp only [moranHahn, moranHahnPartial, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_zero]
  rw [sum_eq_single 0]
  · simp [moranHahnCoeff]
  · intro k _ hk
    simp [hk]
  · simp

theorem moranHahnEigenvalue_strictMono (eta : ℝ) (heta : 0 < eta) :
    StrictMono (moranHahnEigenvalue eta) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [moranHahnEigenvalue, Nat.cast_succ]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem moranHahn_natDegree (N eta : ℝ) (heta : 0 < eta) (n : ℕ) (hn : (n : ℝ) ≤ N) :
    (moranHahn N eta n).natDegree = n := by
  unfold moranHahn moranHahnPartial
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_le _ _).trans (by
      rw [descPochhammer_natDegree]; simpa using (Finset.mem_range_succ_iff.mp hk))
  · rw [finsetSum_coeff, sum_eq_single n]
    · have htop := (monic_descPochhammer ℝ n).coeff_natDegree
      rw [descPochhammer_natDegree] at htop
      rw [coeff_C_mul, htop, mul_one]
      unfold moranHahnCoeff
      apply prod_ne_zero_iff.mpr
      intro j hj
      have hlt := mem_range.mp hj
      have hcast : (j : ℝ) < n := by exact_mod_cast hlt
      exact div_ne_zero (sub_ne_zero.mpr (ne_of_lt (moranHahnEigenvalue_strictMono eta heta hlt)))
        (hahn_up_pos heta j (hcast.trans_le hn)).ne'
    · intro j hj hne
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree]
      exact lt_of_le_of_ne (mem_range_succ_iff.mp hj) hne
    · simp

private theorem moranHahnRow_eval (N : ℕ) (u : ℝ) (f : ℝ → ℝ) (i : Fin (N+1)) :
    (∑ j : Fin (N+1), moranMutationRow N u i j * f (j.val : ℝ)) =
      f (i.val : ℝ) +
        moranMutationUp N u i.val * (f ((i.val : ℝ)+1) - f (i.val : ℝ)) +
        moranMutationDown N u i.val * (f ((i.val : ℝ)-1) - f (i.val : ℝ)) := by
  let U := moranMutationUp N u i.val
  let D := moranMutationDown N u i.val
  have hup : (∑ j : Fin (N+1), if j.val = i.val+1 then U * f (j.val : ℝ) else 0) =
      U * f ((i.val : ℝ)+1) := by
    by_cases hi : i.val < N
    · let k : Fin (N+1) := ⟨i.val+1, by omega⟩
      rw [sum_eq_single k]
      · simp [k, Nat.cast_succ]
      · intro j _ hj
        have hv : j.val ≠ i.val+1 := fun h => hj (Fin.ext h)
        simp [hv]
      · simp
    · have he : i.val = N := by omega
      simp [U, moranMutationUp, he]
  have hdown : (∑ j : Fin (N+1), if i.val = j.val+1 then D * f (j.val : ℝ) else 0) =
      D * f ((i.val : ℝ)-1) := by
    by_cases hi : 0 < i.val
    · let k : Fin (N+1) := ⟨i.val-1, by omega⟩
      have he : i.val = k.val+1 := by dsimp [k]; omega
      have hreal : (k.val : ℝ) = (i.val : ℝ)-1 := by
        rw [he, Nat.cast_succ]
        ring
      rw [sum_eq_single k]
      · rw [ite_eq_left he, hreal]
      · intro j _ hj
        have hv : i.val ≠ j.val+1 := by
          intro h
          exact hj (Fin.ext (by omega))
        simp [hv]
      · simp
    · have he : i.val = 0 := by omega
      simp [D, moranMutationDown, he]
  simp only [moranMutationRow, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  change (1-U-D)*f (i.val : ℝ) + _ + _ = _
  rw [hup, hdown]
  ring

theorem moranMutationRow_hahn_eigen (N : ℕ) (u : ℝ) (hN : 0 < N) (hu : 0 < u)
    (hu2 : u < 1/2) (n : ℕ) (hn : n ≤ N) (i : Fin (N+1)) :
    let eta := u * (N : ℝ) / (1-2*u)
    let H := (moranHahn (N : ℝ) eta n).eval
    (∑ j : Fin (N+1), moranMutationRow N u i j * H (j.val : ℝ)) =
      (1 - ((1-2*u)/(N : ℝ)^2) * moranHahnEigenvalue eta n) * H (i.val : ℝ) := by
  intro eta H
  have hpos : 0 < 1-2*u := by linarith
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hN
  have heta : 0 < eta := div_pos (mul_pos hu hnR) hpos
  have hη : (1-2*u)*eta = u*(N : ℝ) := by
    change (1-2*u)*(u*(N : ℝ)/(1-2*u)) = _
    rw [mul_comm (1-2*u), div_mul_cancel₀ _ hpos.ne']
  have hup : moranMutationUp N u i.val =
      ((1-2*u)/(N : ℝ)^2) * ((N : ℝ)-i.val) * (eta+i.val) := by
    unfold moranMutationUp
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    linear_combination -((N : ℝ)-i.val) * hη
  have hdown : moranMutationDown N u i.val =
      ((1-2*u)/(N : ℝ)^2) * (i.val : ℝ) * (eta+(N : ℝ)-i.val) := by
    unfold moranMutationDown
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    linear_combination -(i.val : ℝ) * hη
  have he : moranHahnOperator (N : ℝ) eta H i.val =
      -moranHahnEigenvalue eta n * H i.val :=
    moranHahn_eigen N eta heta n (by exact_mod_cast hn) i.val
  rw [moranHahnRow_eval, hup, hdown]
  unfold moranHahnOperator at he
  linear_combination ((1-2*u)/(N : ℝ)^2) * he

noncomputable def moranHahnKernelEigenvalue (N : ℕ) (u : ℝ) (n : Fin (N+1)) : ℝ :=
  1 - ((1-2*u)/(N : ℝ)^2) *
    moranHahnEigenvalue (u*(N : ℝ)/(1-2*u)) n.val

noncomputable def moranHahnVector (N : ℕ) (u : ℝ) (n : Fin (N+1)) (i : Fin (N+1)) : ℝ :=
  (moranHahn N (u*(N : ℝ)/(1-2*u)) n.val).eval i.val

theorem moranHahnKernelEigenvalue_injective (N : ℕ) (u : ℝ)
    (hN : 0 < N) (hu : 0 < u) (hu2 : u < 1/2) :
    Function.Injective (moranHahnKernelEigenvalue N u) := by
  intro n m h
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < 1-2*u := by linarith
  have heta : 0 < u*(N : ℝ)/(1-2*u) := by positivity
  have hc : (1-2*u)/(N : ℝ)^2 ≠ 0 := by positivity
  apply Fin.ext
  apply (moranHahnEigenvalue_strictMono _ heta).injective
  apply mul_left_cancel₀ hc
  unfold moranHahnKernelEigenvalue at h
  linarith

theorem moranMutationRow_hahn_hasEigenvector (N : ℕ) (u : ℝ)
    (hN : 0 < N) (hu : 0 < u) (hu2 : u < 1/2) (n : Fin (N+1)) :
    Module.End.HasEigenvector (Matrix.mulVecLin (moranMutationRow N u))
      (moranHahnKernelEigenvalue N u n) (moranHahnVector N u n) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    funext i
    change (∑ j : Fin (N+1), moranMutationRow N u i j * moranHahnVector N u n j) =
      moranHahnKernelEigenvalue N u n * moranHahnVector N u n i
    exact moranMutationRow_hahn_eigen N u hN hu hu2 n.val (by omega) i
  · intro h
    have he := congrFun h 0
    simp [moranHahnVector, moranHahn_eval_zero] at he

theorem moranMutationRow_has_hahn_basis (N : ℕ) (u : ℝ)
    (hN : 0 < N) (hu : 0 < u) (hu2 : u < 1/2) :
    ∃ B : Module.Basis (Fin (N+1)) ℝ (Fin (N+1) → ℝ),
      ∀ n, B n = moranHahnVector N u n ∧
        Module.End.HasEigenvector (Matrix.mulVecLin (moranMutationRow N u))
          (moranHahnKernelEigenvalue N u n) (B n) := by
  have hi := Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin (moranMutationRow N u))
    (moranHahnKernelEigenvalue N u)
    (moranHahnKernelEigenvalue_injective N u hN hu hu2) (moranHahnVector N u)
    (moranMutationRow_hahn_hasEigenvector N u hN hu hu2)
  have hc : Fintype.card (Fin (N+1)) = Module.finrank ℝ (Fin (N+1) → ℝ) := by
    simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi hc, fun n => ⟨?_, ?_⟩⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact moranMutationRow_hahn_hasEigenvector N u hN hu hu2 n

theorem moranHahnKernelEigenvalue_top (N : ℕ) (u : ℝ)
    (hN : 0 < N) (hu2 : u < 1/2) :
    moranHahnKernelEigenvalue N u (Fin.last N) = (1-2*u)/(N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hs : 1-2*u ≠ 0 := by linarith
  have hη : (1-2*u)*(u*(N : ℝ)/(1-2*u)) = u*(N : ℝ) := by
    rw [mul_comm (1-2*u), div_mul_cancel₀ _ hs]
  let z : ℝ := (N : ℝ) * ((N : ℝ)-1+2*(u*(N : ℝ)/(1-2*u)))
  have hz : (1-2*u)*z = (N : ℝ)^2-(1-2*u)*(N : ℝ) := by
    unfold z
    linear_combination 2*(N : ℝ)*hη
  change 1 - ((1-2*u)/(N : ℝ)^2)*z = _
  calc
    _ = 1 - ((1-2*u)*z)/(N : ℝ)^2 := by ring
    _ = _ := by
      rw [hz]
      field_simp [hN']
      ring

theorem moranHahnVector_zero (N : ℕ) (u : ℝ) (n : Fin (N+1)) :
    moranHahnVector N u n 0 = 1 := by
  simp [moranHahnVector, moranHahn_eval_zero]

theorem moranHahnVector_orthogonal (N : ℕ) (u : ℝ) (hN : 0 < N)
    (hu : 0 < u) (hu2 : u < 1/2) {n m : Fin (N+1)} (hnm : n ≠ m) :
    (∑ i : Fin (N+1), moranMutationLaw N u i *
      (moranHahnVector N u n i * moranHahnVector N u m i)) = 0 := by
  let W := moranMutationLaw N u
  let P := moranMutationRow N u
  let H := moranHahnVector N u
  let e := moranHahnKernelEigenvalue N u
  have hv (m i : Fin (N+1)) : (∑ j, P i j * H m j) = e m * H m i :=
    moranMutationRow_hahn_eigen N u hN hu hu2 m.val (by omega) i
  have hs : (∑ i, W i * H n i * (∑ j, P i j * H m j)) =
      ∑ i, W i * H m i * (∑ j, P i j * H n j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hr := moran_mutation_reversible hN hu (by linarith : u < 1) j i
    change W j * P j i = W i * P i j at hr
    linear_combination (H n j * H m i) * hr
  simp only [hv] at hs
  let C := ∑ i, W i * (H n i * H m i)
  have hL (i : Fin (N+1)) : W i * H n i * (e m * H m i) =
      e m * (W i * (H n i * H m i)) := by ring
  have hR (i : Fin (N+1)) : W i * H m i * (e n * H n i) =
      e n * (W i * (H n i * H m i)) := by ring
  simp only [hL, hR, ← Finset.mul_sum] at hs
  change e m * C = e n * C at hs
  have hne : e m ≠ e n :=
    (moranHahnKernelEigenvalue_injective N u hN hu hu2).ne hnm.symm
  change C = 0
  exact (mul_eq_zero.mp (show (e m - e n) * C = 0 by rw [sub_mul, hs, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

end Rhone.MarkovChain
