/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.MarkovChain.Moran.Hahn
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Hahn eigenbasis of the biallelic Moran chain with parent-independent mutation

Source: khare_zhou2009_polynomial_chains, §4.1.1, (4.3)–(4.4), Prop. 4.7(1); nist2026dlmf1820,
(18.20.5). -/

@[expose] public section

namespace Rhone.MarkovChain

open Polynomial Finset
open scoped BigOperators

noncomputable def moranHahnPIMOperator (N α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (N - x) * (α + x) * (f (x + 1) - f x) + x * (β + N - x) * (f (x - 1) - f x)

noncomputable def moranHahnPIMEigenvalue (α β : ℝ) (n : ℕ) : ℝ :=
  moranHahnEigenvalue ((α + β) / 2) n

theorem moranHahnPIMEigenvalue_eq (α β : ℝ) (n : ℕ) :
    moranHahnPIMEigenvalue α β n = (n : ℝ) * (n - 1 + α + β) := by
  simp only [moranHahnPIMEigenvalue, moranHahnEigenvalue]
  ring

private theorem hahnPIM_backward (k : ℕ) (x : ℝ) :
    x * (hahnFall (k + 1) (x - 1) - hahnFall (k + 1) x) =
      -((k : ℝ) + 1) * hahnFall (k + 1) x := by
  have hleft : x * hahnFall k (x - 1) = hahnFall (k + 1) x := by
    simp [hahnFall, descPochhammer_succ_left, eval_comp]
  rw [hahnFall, descPochhammer_succ_eval, ← hahnFall, mul_sub, ← mul_assoc, hleft]
  ring

theorem moranHahnPIMOperator_fall (N α β x : ℝ) (k : ℕ) :
    moranHahnPIMOperator N α β (hahnFall (k + 1)) x =
      moranHahnUpCoeff N α k * hahnFall k x -
        moranHahnPIMEigenvalue α β (k + 1) * hahnFall (k + 1) x := by
  calc
    _ = moranHahnOperator N α (hahnFall (k + 1)) x +
        (β - α) * (x * (hahnFall (k + 1) (x - 1) - hahnFall (k + 1) x)) := by
      unfold moranHahnPIMOperator moranHahnOperator
      ring
    _ = _ := by
      rw [moranHahnOperator_fall, hahnPIM_backward, moranHahnPIMEigenvalue_eq]
      simp only [moranHahnEigenvalue, Nat.cast_succ]
      ring

theorem moranHahnPIMEigenvalue_strictMono (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    StrictMono (moranHahnPIMEigenvalue α β) :=
  moranHahnEigenvalue_strictMono _ (by positivity)

noncomputable def moranHahnPIMCoeff (N α β : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range k, (moranHahnPIMEigenvalue α β j - moranHahnPIMEigenvalue α β n) /
    moranHahnUpCoeff N α j

theorem moranHahnPIMCoeff_eq_product (N α β : ℝ) (n k : ℕ) :
    moranHahnPIMCoeff N α β n k =
      ∏ j ∈ range k,
        (((j : ℝ) - n) * ((n : ℝ) + α + β - 1 + j)) /
          (((j : ℝ) + 1) * (N - j) * (α + j)) := by
  unfold moranHahnPIMCoeff
  apply prod_congr rfl
  intro j _
  simp only [moranHahnUpCoeff, moranHahnPIMEigenvalue_eq]
  congr 1
  ring

noncomputable def moranHahnPIMPartial (N α β : ℝ) (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k + 1), C (moranHahnPIMCoeff N α β n j) * descPochhammer ℝ j

noncomputable def moranHahnPIM (N α β : ℝ) (n : ℕ) : ℝ[X] :=
  moranHahnPIMPartial N α β n n

private theorem hahnPIM_rec (N α β : ℝ) (n k : ℕ) (h : moranHahnUpCoeff N α k ≠ 0) :
    moranHahnPIMCoeff N α β n (k + 1) * moranHahnUpCoeff N α k =
      moranHahnPIMCoeff N α β n k * (moranHahnPIMEigenvalue α β k - moranHahnPIMEigenvalue α β n) := by
  simp only [moranHahnPIMCoeff, prod_range_succ]
  rw [mul_assoc, div_mul_cancel₀ _ h]

private theorem hahnPIM_partial_succ (N α β x : ℝ) (n k : ℕ) :
    (moranHahnPIMPartial N α β n (k + 1)).eval x =
    (moranHahnPIMPartial N α β n k).eval x + moranHahnPIMCoeff N α β n (k + 1)*hahnFall (k + 1) x := by
  unfold moranHahnPIMPartial
  rw [sum_range_succ, eval_add, eval_mul, eval_C, hahnFall]

private theorem hahnPIM_up_pos {N α : ℝ} (hα : 0 < α) (k : ℕ) (hk : (k : ℝ) < N) :
    0 < moranHahnUpCoeff N α k := by
  unfold moranHahnUpCoeff
  positivity

private theorem hahnPIM_partial_operator (N α β : ℝ) (hα : 0 < α)
    (n k : ℕ) (hk : (k : ℝ) ≤ N) (x : ℝ) :
    moranHahnPIMOperator N α β (moranHahnPIMPartial N α β n k).eval x =
      -moranHahnPIMEigenvalue α β n * (moranHahnPIMPartial N α β n k).eval x +
      moranHahnPIMCoeff N α β n k * (moranHahnPIMEigenvalue α β n - moranHahnPIMEigenvalue α β k) *
        hahnFall k x := by
  induction k with
  | zero =>
    simp [moranHahnPIMOperator, moranHahnPIMPartial, moranHahnPIMCoeff,
      moranHahnPIMEigenvalue, moranHahnEigenvalue, hahnFall]
  | succ k ih =>
    have hk' : (k : ℝ) < N := by rw [Nat.cast_succ] at hk; linarith
    have hrec := hahnPIM_rec N α β n k (hahnPIM_up_pos hα k hk').ne'
    have hpart :
        moranHahnPIMOperator N α β (moranHahnPIMPartial N α β n (k + 1)).eval x =
          moranHahnPIMOperator N α β (moranHahnPIMPartial N α β n k).eval x +
            moranHahnPIMCoeff N α β n (k + 1) * moranHahnPIMOperator N α β (hahnFall (k + 1)) x := by
      unfold moranHahnPIMOperator
      simp only [hahnPIM_partial_succ]
      ring
    rw [hpart, ih hk'.le, moranHahnPIMOperator_fall, hahnPIM_partial_succ]
    linear_combination hrec * hahnFall k x

theorem moranHahnPIM_eigen (N α β : ℝ) (hα : 0 < α)
    (n : ℕ) (hn : (n : ℝ) ≤ N) (x : ℝ) :
    moranHahnPIMOperator N α β (moranHahnPIM N α β n).eval x =
      -moranHahnPIMEigenvalue α β n * (moranHahnPIM N α β n).eval x := by
  simpa [moranHahnPIM] using hahnPIM_partial_operator N α β hα n n hn x

theorem moranHahnPIM_eval_zero (N α β : ℝ) (n : ℕ) :
    (moranHahnPIM N α β n).eval 0 = 1 := by
  classical
  simp only [moranHahnPIM, moranHahnPIMPartial, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_zero]
  rw [sum_eq_single 0]
  · simp [moranHahnPIMCoeff]
  · intro k _ hk
    simp [hk]
  · simp

theorem moranHahnPIM_natDegree (N α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (n : ℕ) (hn : (n : ℝ) ≤ N) :
    (moranHahnPIM N α β n).natDegree = n := by
  unfold moranHahnPIM moranHahnPIMPartial
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_le _ _).trans (by
      rw [descPochhammer_natDegree]; simpa using (Finset.mem_range_succ_iff.mp hk))
  · rw [finsetSum_coeff, sum_eq_single n]
    · have htop := (monic_descPochhammer ℝ n).coeff_natDegree
      rw [descPochhammer_natDegree] at htop
      rw [coeff_C_mul, htop, mul_one]
      unfold moranHahnPIMCoeff
      apply prod_ne_zero_iff.mpr
      intro j hj
      have hlt := mem_range.mp hj
      have hcast : (j : ℝ) < n := by exact_mod_cast hlt
      exact div_ne_zero (sub_ne_zero.mpr (ne_of_lt (moranHahnPIMEigenvalue_strictMono α β hα hβ hlt)))
        (hahnPIM_up_pos hα j (hcast.trans_le hn)).ne'
    · intro j hj hne
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree]
      exact lt_of_le_of_ne (mem_range_succ_iff.mp hj) hne
    · simp

theorem moranHahnPIM_eq_symmetric (N η : ℝ) (n : ℕ) :
    moranHahnPIM N η η n = moranHahn N η n := by
  have h : (η + η) / 2 = η := by ring
  simp [moranHahnPIM, moranHahnPIMPartial, moranHahnPIMCoeff, moranHahnPIMEigenvalue,
    moranHahn, moranHahnPartial, moranHahnCoeff, h]

noncomputable def moranPIMUp (N : ℕ) (m a : ℝ) (i : ℕ) : ℝ :=
  ((1 - m) * i + m * a * N) * ((N : ℝ) - i) / (N : ℝ) ^ 2

noncomputable def moranPIMDown (N : ℕ) (m a : ℝ) (i : ℕ) : ℝ :=
  ((1 - m) * ((N : ℝ) - i) + m * (1 - a) * N) * i / (N : ℝ) ^ 2

noncomputable def moranPIMRow (N : ℕ) (m a : ℝ) (i j : Fin (N + 1)) : ℝ :=
  (if j = i then 1 - moranPIMUp N m a i - moranPIMDown N m a i else 0) +
  (if j.val = i.val + 1 then moranPIMUp N m a i else 0) +
  (if i.val = j.val + 1 then moranPIMDown N m a i else 0)

theorem moranPIMRow_eq_symmetric (N : ℕ) (m : ℝ) (i j : Fin (N + 1)) :
    moranPIMRow N m (1 / 2) i j = moranMutationRow N (m / 2) i j := by
  have hup : moranPIMUp N m (1 / 2) i = moranMutationUp N (m / 2) i := by
    unfold moranPIMUp moranMutationUp
    ring
  have hdown : moranPIMDown N m (1 / 2) i = moranMutationDown N (m / 2) i := by
    unfold moranPIMDown moranMutationDown
    ring
  simp only [moranPIMRow, moranMutationRow, hup, hdown]
private theorem moranPIMRow_eval (N : ℕ) (m a : ℝ) (f : ℝ → ℝ) (i : Fin (N+1)) :
    (∑ j : Fin (N+1), moranPIMRow N m a i j * f (j.val : ℝ)) =
      f (i.val : ℝ) +
        moranPIMUp N m a i.val * (f ((i.val : ℝ)+1) - f (i.val : ℝ)) +
        moranPIMDown N m a i.val * (f ((i.val : ℝ)-1) - f (i.val : ℝ)) := by
  let U := moranPIMUp N m a i.val
  let D := moranPIMDown N m a i.val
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
      simp [U, moranPIMUp, he]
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
      simp [D, moranPIMDown, he]
  simp only [moranPIMRow, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  change (1-U-D)*f (i.val : ℝ) + _ + _ = _
  rw [hup, hdown]
  ring

theorem moranPIMRow_markov {N : ℕ} {m a : ℝ} (hN : 0 < N) (hm₀ : 0 ≤ m)
    (hm₁ : m ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (∀ i j, 0 ≤ moranPIMRow N m a i j) ∧ (∀ i, ∑ j, moranPIMRow N m a i j = 1) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro i j
    have hi : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi₀ : 0 ≤ (i.val : ℝ) := by positivity
    have hrest : 0 ≤ (N : ℝ) - i := sub_nonneg.mpr hi
    have hm : 0 ≤ 1 - m := sub_nonneg.mpr hm₁
    have ha : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
    let b : ℝ := (1 - m) * i.val + m * a * N
    let c : ℝ := (1 - m) * ((N : ℝ) - i.val) + m * (1 - a) * N
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have htotal : b + c = N := by dsimp [b, c]; ring
    have hU : moranPIMUp N m a i = b * ((N : ℝ) - i) / (N : ℝ) ^ 2 := rfl
    have hD : moranPIMDown N m a i = c * i / (N : ℝ) ^ 2 := rfl
    have hUp : 0 ≤ moranPIMUp N m a i := by rw [hU]; positivity
    have hDown : 0 ≤ moranPIMDown N m a i := by rw [hD]; positivity
    have hsum : moranPIMUp N m a i + moranPIMDown N m a i ≤ 1 := by
      rw [hU, hD, ← add_div, div_le_one (sq_pos_of_pos hNR)]
      nlinarith [mul_le_mul_of_nonneg_right (show b ≤ N by linarith) hrest,
        mul_le_mul_of_nonneg_right (show c ≤ N by linarith) hi₀]
    unfold moranPIMRow
    split_ifs <;> linarith
  · intro i
    simpa using moranPIMRow_eval N m a (fun _ ↦ 1) i

noncomputable def moranPIMParameter (N : ℕ) (m a : ℝ) : ℝ := (N : ℝ) * m * a / (1 - m)

theorem moranPIMParameter_add (N : ℕ) (m a : ℝ) :
    moranPIMParameter N m a + moranPIMParameter N m (1 - a) = (N : ℝ) * m / (1 - m) := by
  simp only [moranPIMParameter, ← add_div]
  congr 1
  ring

theorem moranPIMUp_eq (N i : ℕ) (m a : ℝ) (hm : m < 1) :
    moranPIMUp N m a i = ((1 - m) / (N : ℝ) ^ 2) *
      ((N : ℝ) - i) * (moranPIMParameter N m a + i) := by
  have hm' : 1 - m ≠ 0 := by linarith
  have h : (1 - m) * moranPIMParameter N m a = (N : ℝ) * m * a := by
    unfold moranPIMParameter
    rw [mul_comm (1 - m), div_mul_cancel₀ _ hm']
  unfold moranPIMUp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  linear_combination -((N : ℝ) - i) * h

theorem moranPIMDown_eq (N i : ℕ) (m a : ℝ) (hm : m < 1) :
    moranPIMDown N m a i = ((1 - m) / (N : ℝ) ^ 2) *
      (i : ℝ) * (moranPIMParameter N m (1 - a) + N - i) := by
  have hm' : 1 - m ≠ 0 := by linarith
  have h : (1 - m) * moranPIMParameter N m (1 - a) = (N : ℝ) * m * (1 - a) := by
    unfold moranPIMParameter
    rw [mul_comm (1 - m), div_mul_cancel₀ _ hm']
  unfold moranPIMDown
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  linear_combination -(i : ℝ) * h

noncomputable def moranPIMKernelEigenvalue (N : ℕ) (m a : ℝ) (n : Fin (N + 1)) : ℝ :=
  1 - ((1 - m) / (N : ℝ) ^ 2) *
    moranHahnPIMEigenvalue (moranPIMParameter N m a) (moranPIMParameter N m (1 - a)) n.val

noncomputable def moranPIMHahnVector (N : ℕ) (m a : ℝ) (n i : Fin (N + 1)) : ℝ :=
  (moranHahnPIM N (moranPIMParameter N m a) (moranPIMParameter N m (1 - a)) n.val).eval i.val

theorem moranPIMKernelEigenvalue_eq (N : ℕ) (m a : ℝ) (n : Fin (N + 1)) :
    moranPIMKernelEigenvalue N m a n =
      1 - ((1 - m) / (N : ℝ) ^ 2) *
        ((n.val : ℝ) * (n.val - 1 + (N : ℝ) * m / (1 - m))) := by
  rw [moranPIMKernelEigenvalue, moranHahnPIMEigenvalue_eq, add_assoc,
    moranPIMParameter_add]

theorem moranPIMKernelEigenvalue_eq_urn (N : ℕ) (m a : ℝ) (hN : 0 < N) (hm : m < 1)
    (n : Fin (N + 1)) :
    let total := moranPIMParameter N m a + moranPIMParameter N m (1 - a)
    moranPIMKernelEigenvalue N m a n =
      1 - (n.val : ℝ) * (total + n.val - 1) / ((N : ℝ) * (N + total)) := by
  intro total
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm' : 1 - m ≠ 0 := (sub_pos.mpr hm).ne'
  have htotal : total = (N : ℝ) * m / (1 - m) := moranPIMParameter_add N m a
  have hscale : 1 / ((N : ℝ) * (N + total)) = (1 - m) / (N : ℝ) ^ 2 := by
    have hs : (N : ℝ) + total = (N : ℝ) / (1 - m) := by
      rw [htotal]
      field_simp
      ring
    rw [hs]
    field_simp
  calc
    _ = 1 - ((n.val : ℝ) * (total + n.val - 1)) * (1 / ((N : ℝ) * (N + total))) := by
      rw [moranPIMKernelEigenvalue_eq, ← htotal, hscale]
      ring
    _ = _ := by ring

theorem moranPIMRow_hahn_eigen (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (n i : Fin (N + 1)) :
    (∑ j, moranPIMRow N m a i j * moranPIMHahnVector N m a n j) =
      moranPIMKernelEigenvalue N m a n * moranPIMHahnVector N m a n i := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < 1 - m := sub_pos.mpr hm₁
  let α := moranPIMParameter N m a
  let β := moranPIMParameter N m (1 - a)
  have hα : 0 < α := by dsimp [α, moranPIMParameter]; positivity
  let H := (moranHahnPIM N α β n.val).eval
  have hn : (n.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ n.isLt
  have he := moranHahnPIM_eigen N α β hα n.val hn (i.val : ℝ)
  change (∑ j : Fin (N + 1), moranPIMRow N m a i j * H j.val) =
    (1 - ((1 - m) / (N : ℝ) ^ 2) * moranHahnPIMEigenvalue α β n.val) * H i.val
  rw [moranPIMRow_eval, moranPIMUp_eq N _ m a hm₁, moranPIMDown_eq N _ m a hm₁]
  change H i.val + _ * ((N : ℝ) - i.val) * (α + i.val) * (H (i.val + 1) - H i.val) +
    _ * (i.val : ℝ) * (β + N - i.val) * (H (i.val - 1) - H i.val) = _
  unfold moranHahnPIMOperator at he
  linear_combination ((1 - m) / (N : ℝ) ^ 2) * he

theorem moranPIMKernelEigenvalue_injective (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    Function.Injective (moranPIMKernelEigenvalue N m a) := by
  intro n j h
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < 1 - m := sub_pos.mpr hm₁
  have ha : 0 < 1 - a := sub_pos.mpr ha₁
  have hα : 0 < moranPIMParameter N m a := by unfold moranPIMParameter; positivity
  have hβ : 0 < moranPIMParameter N m (1 - a) := by unfold moranPIMParameter; positivity
  have hc : (1 - m) / (N : ℝ) ^ 2 ≠ 0 := by positivity
  apply Fin.ext
  apply (moranHahnPIMEigenvalue_strictMono _ _ hα hβ).injective
  apply mul_left_cancel₀ hc
  unfold moranPIMKernelEigenvalue at h
  linarith

theorem moranPIMHahnVector_zero (N : ℕ) (m a : ℝ) (n : Fin (N + 1)) :
    moranPIMHahnVector N m a n 0 = 1 := by
  simp [moranPIMHahnVector, moranHahnPIM_eval_zero]

theorem moranPIMRow_hahn_hasEigenvector (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (n : Fin (N + 1)) :
    Module.End.HasEigenvector (Matrix.mulVecLin (moranPIMRow N m a))
      (moranPIMKernelEigenvalue N m a n) (moranPIMHahnVector N m a n) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    funext i
    exact moranPIMRow_hahn_eigen N m a hN hm₀ hm₁ ha₀ n i
  · intro h
    have he := congrFun h 0
    simp [moranPIMHahnVector_zero] at he

theorem moranPIMRow_has_hahn_basis (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ B : Module.Basis (Fin (N + 1)) ℝ (Fin (N + 1) → ℝ),
      ∀ n, B n = moranPIMHahnVector N m a n ∧
        Module.End.HasEigenvector (Matrix.mulVecLin (moranPIMRow N m a))
          (moranPIMKernelEigenvalue N m a n) (B n) := by
  have hi := Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin (moranPIMRow N m a))
    (moranPIMKernelEigenvalue N m a)
    (moranPIMKernelEigenvalue_injective N m a hN hm₀ hm₁ ha₀ ha₁) (moranPIMHahnVector N m a)
    (moranPIMRow_hahn_hasEigenvector N m a hN hm₀ hm₁ ha₀)
  have hc : Fintype.card (Fin (N + 1)) = Module.finrank ℝ (Fin (N + 1) → ℝ) := by simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi hc, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact moranPIMRow_hahn_hasEigenvector N m a hN hm₀ hm₁ ha₀ n

theorem moranPIMRow_hasEigenvalue_iff (N : ℕ) (m a μ : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    Module.End.HasEigenvalue (Matrix.mulVecLin (moranPIMRow N m a)) μ ↔
      ∃ n, moranPIMKernelEigenvalue N m a n = μ := by
  classical
  obtain ⟨B, hB⟩ := moranPIMRow_has_hahn_basis N m a hN hm₀ hm₁ ha₀ ha₁
  let eig := moranPIMKernelEigenvalue N m a
  have hdiag : Matrix.mulVecLin (moranPIMRow N m a) =
      Matrix.toLin B B (Matrix.diagonal eig) := by
    apply B.ext
    intro i
    rw [(hB i).2.apply_eq_smul]
    exact (hasEigenvector_toLin_diagonal eig i B).apply_eq_smul.symm
  rw [hdiag]
  exact hasEigenvalue_toLin_diagonal_iff eig B

end Rhone.MarkovChain
