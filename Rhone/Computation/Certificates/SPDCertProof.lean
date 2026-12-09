/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.LinearCertProof
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # SPDCertProof -/

@[expose] public section
namespace Rhone.Computation.LinearCert
open Matrix Finset

theorem checkGramLower_iff {m n : Nat} (A : Matrix (Fin n) (Fin n) Rat)
    (C : Matrix (Fin m) (Fin n) Rat) (lambda : Rat) :
    checkGramLower A C lambda = true ↔
      0 < lambda ∧ A = lambda • (1 : Matrix (Fin n) (Fin n) Rat) + Cᵀ * C := by
  simp only [checkGramLower, Bool.and_eq_true_iff, allFin_iff, decide_eq_true_eq, dot_eq]
  constructor
  · rintro ⟨hlambda, hentries⟩
    refine ⟨hlambda, ?_⟩
    funext i j
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mul_ite] using hentries i j
  · rintro ⟨hlambda, hfactor⟩
    refine ⟨hlambda, ?_⟩
    intro i j
    simp [hfactor, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mul_ite]

theorem gram_energy {m n : Nat} (C : Matrix (Fin m) (Fin n) Real) (v : Fin n → Real) :
    v ⬝ᵥ ((Cᵀ * C) *ᵥ v) = ∑ k, ((C *ᵥ v) k) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, pow_two]

theorem gram_lower_coercive {m n : Nat} {A : Matrix (Fin n) (Fin n) Real}
    {C : Matrix (Fin m) (Fin n) Real} {lambda : Real}
    (hfactor : A = lambda • (1 : Matrix (Fin n) (Fin n) Real) + Cᵀ * C)
    (v : Fin n → Real) : lambda * (∑ i, (v i) ^ 2) ≤ v ⬝ᵥ (A *ᵥ v) := by
  rw [hfactor, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hdiag : v ⬝ᵥ (lambda • v) = lambda * (∑ i, (v i) ^ 2) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hdiag, gram_energy]
  exact le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg _))

theorem sum_squares_pos {n : Nat} {v : Fin n → Real} (hv : v ≠ 0) :
    0 < ∑ i, (v i) ^ 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    contrapose! hv
    funext i
    exact hv i
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩

theorem gram_lower_posDef {m n : Nat} {A : Matrix (Fin n) (Fin n) Real}
    {C : Matrix (Fin m) (Fin n) Real} {lambda : Real} (hlambda : 0 < lambda)
    (hfactor : A = lambda • (1 : Matrix (Fin n) (Fin n) Real) + Cᵀ * C) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [hfactor]
    apply Matrix.IsHermitian.add
    · exact Matrix.isHermitian_one.smul (IsSelfAdjoint.all lambda)
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self C
  · intro v hv
    simpa only [star_trivial] using
      (mul_pos hlambda (sum_squares_pos hv)).trans_le (gram_lower_coercive hfactor v)

theorem gram_eigenvalue_lower {m n : Nat} {A : Matrix (Fin n) (Fin n) Real}
    {C : Matrix (Fin m) (Fin n) Real} {lambda mu : Real} {v : Fin n → Real}
    (hfactor : A = lambda • (1 : Matrix (Fin n) (Fin n) Real) + Cᵀ * C)
    (hv : v ≠ 0) (heigen : A *ᵥ v = mu • v) : lambda ≤ mu := by
  have h := gram_lower_coercive hfactor v
  have hnorm := sum_squares_pos hv
  rw [heigen] at h
  have hdot : v ⬝ᵥ (mu • v) = mu * (∑ i, (v i) ^ 2) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hdot] at h
  exact le_of_mul_le_mul_right h hnorm

theorem coercive_residual_squared {n : Nat} {A : Matrix (Fin n) (Fin n) Real}
    {lambda : Real} {e r : Fin n → Real} (hlambda : 0 < lambda)
    (hcoercive : lambda * (∑ i, (e i) ^ 2) ≤ e ⬝ᵥ (A *ᵥ e))
    (hres : A *ᵥ e = r) : lambda ^ 2 * (∑ i, (e i) ^ 2) ≤ ∑ i, (r i) ^ 2 := by
  let E := ∑ i, (e i) ^ 2
  let R := ∑ i, (r i) ^ 2
  have hE0 : 0 ≤ E := sum_nonneg (fun i _ => sq_nonneg _)
  have hR0 : 0 ≤ R := sum_nonneg (fun i _ => sq_nonneg _)
  rw [hres] at hcoercive
  by_cases hzero : E = 0
  · change lambda ^ 2 * E ≤ R
    rw [hzero, mul_zero]
    exact hR0
  · have hE : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hzero)
    have hleft : 0 ≤ lambda * E := mul_nonneg hlambda.le hE0
    have hdot : 0 ≤ e ⬝ᵥ r := hleft.trans hcoercive
    have hsquare : (lambda * E) ^ 2 ≤ (e ⬝ᵥ r) ^ 2 := by nlinarith
    have hcs := sum_mul_sq_le_sq_mul_sq univ e r
    have hmul : E * (lambda ^ 2 * E) ≤ E * R := by
      calc
        E * (lambda ^ 2 * E) = (lambda * E) ^ 2 := by ring
        _ ≤ (e ⬝ᵥ r) ^ 2 := hsquare
        _ ≤ E * R := hcs
    exact le_of_mul_le_mul_left hmul hE

theorem checkGramLower_real_factorization {m n : Nat}
    {A : Matrix (Fin n) (Fin n) Rat} {C : Matrix (Fin m) (Fin n) Rat} {lambda : Rat}
    (hcheck : checkGramLower A C lambda = true) :
    0 < (lambda : Real) ∧
      (fun i j => (A i j : Real)) =
        (lambda : Real) • (1 : Matrix (Fin n) (Fin n) Real) +
          (Matrix.of (fun i j => (C i j : Real)))ᵀ * (Matrix.of (fun i j => (C i j : Real))) := by
  have h := (checkGramLower_iff A C lambda).mp hcheck
  refine ⟨by exact_mod_cast h.1, ?_⟩
  funext i j
  have hij := congrFun (congrFun h.2 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul] at hij ⊢
  have hcast := congrArg (Rat.castHom Real) hij
  simpa only [map_add, map_mul, map_sum, Rat.coe_castHom, apply_ite,
    Rat.cast_zero, Rat.cast_one] using hcast

theorem checkGramLower_posDef {m n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {C : Matrix (Fin m) (Fin n) Rat} {lambda : Rat}
    (hcheck : checkGramLower A C lambda = true) :
    (Matrix.of (fun i j => (A i j : Real))).PosDef := by
  have h := checkGramLower_real_factorization hcheck
  exact gram_lower_posDef h.1 h.2

theorem checkSPDResidual_enclosure {m n : Nat}
    {A : Matrix (Fin n) (Fin n) Rat} {C : Matrix (Fin m) (Fin n) Rat}
    {lambda radius : Rat} {b x : Vector n} {y : Fin n → Real}
    (hcheck : checkSPDResidual A C lambda b x radius = true)
    (hy : (fun i j => (A i j : Real)) *ᵥ y = fun i => (b i : Real)) :
    ∀ i, |y i - (x i : Real)| ≤ (radius : Real) := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hprefix := Bool.and_eq_true_iff.mp hparts.1
  have hfactor := checkGramLower_real_factorization hprefix.1
  have hradius : 0 ≤ (radius : Real) := by
    exact_mod_cast of_decide_eq_true hprefix.2
  let Ar : Matrix (Fin n) (Fin n) Real := fun i j => (A i j : Real)
  let xr : Fin n → Real := fun i => (x i : Real)
  let br : Fin n → Real := fun i => (b i : Real)
  let e := y - xr
  let r := br - Ar *ᵥ xr
  have herr : Ar *ᵥ e = r := by
    rw [Matrix.mulVec_sub, hy]
  have hsquared := coercive_residual_squared hfactor.1 (gram_lower_coercive hfactor.2 e) herr
  have hbound : (∑ i, (r i) ^ 2) ≤ (lambda : Real) ^ 2 * (radius : Real) ^ 2 := by
    have hb := of_decide_eq_true hparts.2
    simp only [dot_eq, dotProduct, mulVec_eq] at hb
    have hbq : (∑ i, (b i - (A *ᵥ x) i) ^ 2) ≤ lambda ^ 2 * radius ^ 2 := by
      simpa only [pow_two, mul_assoc] using hb
    have hcast : (∑ i, ((b i - (A *ᵥ x) i : Rat) : Real) ^ 2) ≤
        (lambda : Real) ^ 2 * (radius : Real) ^ 2 := by exact_mod_cast hbq
    simpa [r, br, Ar, xr, Matrix.mulVec, dotProduct] using hcast
  intro i
  have hcoord : (e i) ^ 2 ≤ ∑ j, (e j) ^ 2 := single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
  have hscaled := mul_le_mul_of_nonneg_left hcoord (sq_nonneg (lambda : Real))
  have hrad2 : (e i) ^ 2 ≤ (radius : Real) ^ 2 := by
    have hlambda2 : 0 < (lambda : Real) ^ 2 := sq_pos_of_pos hfactor.1
    apply fun bound => le_of_mul_le_mul_left bound hlambda2
    exact hscaled.trans (hsquared.trans hbound)
  have habs : |e i| ≤ (radius : Real) :=
    (sq_le_sq₀ (abs_nonneg _) hradius).mp (by simpa using hrad2)
  exact habs

end Rhone.Computation.LinearCert
