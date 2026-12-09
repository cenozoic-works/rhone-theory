/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Certificates.LinearCertProof
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-! # Exact inverse-positive and scaled M-matrix supersolution certificates -/

@[expose] public section
namespace Rhone.Computation.LinearCert
open Matrix Finset

theorem rational_abs_eq (q : Rat) : q.abs = |q| := by
  by_cases h : 0 ≤ q
  · rw [Rat.abs_of_nonneg h, abs_of_nonneg h]
  · have hneg : q ≤ 0 := le_of_lt (lt_of_not_ge h)
    rw [Rat.abs_of_nonpos hneg, abs_of_nonpos hneg]

theorem checkMMatrix_iff {n : Nat} (A B : Matrix (Fin n) (Fin n) Rat) :
    checkMMatrix A B = true ↔ B * A = 1 ∧ (∀ i j, 0 ≤ B i j) ∧
      (∀ i j, i ≠ j → A i j ≤ 0) := by
  simp only [checkMMatrix, Bool.and_eq_true_iff, allFin_iff, decide_eq_true_eq]
  rw [checkLeftInverse_iff]
  exact and_assoc

theorem mulVec_mono_nonneg {m n : Nat} {B : Matrix (Fin m) (Fin n) Rat}
    (hB : ∀ i j, 0 ≤ B i j) {x y : Vector n} (hxy : ∀ i, x i ≤ y i) :
    ∀ i, (B *ᵥ x) i ≤ (B *ᵥ y) i := by
  intro i
  change (∑ j, B i j * x j) ≤ ∑ j, B i j * y j
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hxy j) (hB i j)

theorem inverse_residual_eq {n : Nat} {A B : Matrix (Fin n) (Fin n) Rat}
    {b x y : Vector n} (hleft : B * A = 1) (hy : A *ᵥ y = b) :
    B *ᵥ (b - A *ᵥ x) = y - x := by
  rw [← hy, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]

theorem inverse_positive_enclosure {n : Nat} {A B : Matrix (Fin n) (Fin n) Rat}
    {b x y u : Vector n} (hleft : B * A = 1) (hB : ∀ i j, 0 ≤ B i j)
    (hy : A *ᵥ y = b) (hres : ∀ i, |b i - (A *ᵥ x) i| ≤ (A *ᵥ u) i) :
    ∀ i, |y i - x i| ≤ u i := by
  have hupper := mulVec_mono_nonneg hB
    (fun i => (le_abs_self (b i - (A *ᵥ x) i)).trans (hres i))
  have hlower := mulVec_mono_nonneg hB
    (fun i => (neg_le_abs (b i - (A *ᵥ x) i)).trans (hres i))
  change ∀ i, (B *ᵥ (b - A *ᵥ x)) i ≤ (B *ᵥ (A *ᵥ u)) i at hupper
  change ∀ i, (B *ᵥ (-(b - A *ᵥ x))) i ≤ (B *ᵥ (A *ᵥ u)) i at hlower
  rw [inverse_residual_eq hleft hy, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] at hupper
  rw [Matrix.mulVec_neg, inverse_residual_eq hleft hy, Matrix.mulVec_mulVec,
    hleft, Matrix.one_mulVec] at hlower
  intro i
  apply abs_le.mpr
  constructor
  · have hi := hlower i
    change -(y i - x i) ≤ u i at hi
    linarith
  · exact hupper i

theorem checkSupersolution_enclosure {n : Nat} {A B : Matrix (Fin n) (Fin n) Rat}
    {b x u y : Vector n} (hcheck : checkSupersolution A B b x u = true)
    (hy : A *ᵥ y = b) : ∀ i, |y i - x i| ≤ u i := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hprefix := Bool.and_eq_true_iff.mp hparts.1
  have hmat := (checkMMatrix_iff A B).mp hprefix.1
  have hres : ∀ i, |b i - (A *ᵥ x) i| ≤ (A *ᵥ u) i := by
    simpa only [allFin_iff, decide_eq_true_eq, mulVec_eq, rational_abs_eq] using hparts.2
  exact inverse_positive_enclosure hmat.1 hmat.2.1 hy hres

theorem scaled_mmatrix_order_reflecting {n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {w x : Vector n} (hw : ∀ i, 0 < w i) (hAw : ∀ i, 0 < (A *ᵥ w) i)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hAx : ∀ i, 0 ≤ (A *ᵥ x) i) :
    ∀ i, 0 ≤ x i := by
  classical
  by_contra hnot
  obtain ⟨j, hj⟩ : ∃ j, x j < 0 := by
    simpa only [not_forall, not_le] using hnot
  obtain ⟨i, _, hmin⟩ := exists_min_image univ (fun k => x k / w k) ⟨j, mem_univ j⟩
  let t := x i / w i
  have hratio : ∀ k, t * w k ≤ x k := by
    intro k
    exact (le_div_iff₀ (hw k)).mp (hmin k (mem_univ k))
  have hxi : x i = t * w i := (div_mul_cancel₀ (x i) (ne_of_gt (hw i))).symm
  have ht : t < 0 := (hmin j (mem_univ j)).trans_lt ((div_lt_iff₀ (hw j)).mpr (by simpa using hj))
  have hterm : ∀ k, A i k * x k ≤ A i k * (t * w k) := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [hxi]
    · exact mul_le_mul_of_nonpos_left (hratio k) (hoff i k (Ne.symm hki))
  have hsum : (A *ᵥ x) i ≤ t * (A *ᵥ w) i := by
    change (∑ k, A i k * x k) ≤ t * ∑ k, A i k * w k
    calc
      (∑ k, A i k * x k) ≤ ∑ k, A i k * (t * w k) := sum_le_sum (fun k _ => hterm k)
      _ = t * ∑ k, A i k * w k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
  exact (not_lt_of_ge (hAx i)) (hsum.trans_lt (mul_neg_of_neg_of_pos ht (hAw i)))

theorem checkScaledMMatrix_iff {n : Nat} (A : Matrix (Fin n) (Fin n) Rat) (w : Vector n) :
    checkScaledMMatrix A w = true ↔ (∀ i, 0 < w i) ∧
      (∀ i, 0 < (A *ᵥ w) i) ∧ (∀ i j, i ≠ j → A i j ≤ 0) := by
  simp only [checkScaledMMatrix, Bool.and_eq_true_iff, allFin_iff,
    decide_eq_true_eq, mulVec_eq]
  exact and_assoc

theorem checkScaledMMatrix_injective {n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {w : Vector n} (hcheck : checkScaledMMatrix A w = true) :
    Function.Injective (fun x : Vector n => A *ᵥ x) := by
  have h := (checkScaledMMatrix_iff A w).mp hcheck
  intro x y hxy
  change A *ᵥ x = A *ᵥ y at hxy
  have hsub : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hrev : A *ᵥ (y - x) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hp := scaled_mmatrix_order_reflecting h.1 h.2.1 h.2.2
    (x := x - y) (fun i => by rw [hsub]; simp)
  have hn := scaled_mmatrix_order_reflecting h.1 h.2.1 h.2.2
    (x := y - x) (fun i => by rw [hrev]; simp)
  funext i
  have hpi := hp i
  have hni := hn i
  change 0 ≤ x i - y i at hpi
  change 0 ≤ y i - x i at hni
  linarith

theorem checkScaledMMatrix_exists_unique {n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {w : Vector n} (hcheck : checkScaledMMatrix A w = true) (b : Vector n) :
    ∃! y : Vector n, A *ᵥ y = b := by
  have hinj := checkScaledMMatrix_injective hcheck
  have hunit := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hsur := Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  obtain ⟨x, hx⟩ := hsur b
  refine ⟨x, hx, ?_⟩
  intro y hy
  apply hinj
  change A *ᵥ y = A *ᵥ x
  exact hy.trans hx.symm

theorem checkScaledExact_solution {n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {w b x : Vector n} (hcheck : checkScaledExact A w b x = true) : A *ᵥ x = b := by
  exact (checkResidual_iff A b x).mp (Bool.and_eq_true_iff.mp hcheck).2

theorem checkScaledExact_unique {n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {w b x y : Vector n} (hcheck : checkScaledExact A w b x = true)
    (hy : A *ᵥ y = b) : y = x := by
  have hinj := checkScaledMMatrix_injective (Bool.and_eq_true_iff.mp hcheck).1
  apply hinj
  change A *ᵥ y = A *ᵥ x
  rw [hy, checkScaledExact_solution hcheck]

theorem checkScaledSupersolution_enclosure {n : Nat} {A : Matrix (Fin n) (Fin n) Rat}
    {w b x u y : Vector n} (hcheck : checkScaledSupersolution A w b x u = true)
    (hy : A *ᵥ y = b) : ∀ i, |y i - x i| ≤ u i := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hprefix := Bool.and_eq_true_iff.mp hparts.1
  have hmat := (checkScaledMMatrix_iff A w).mp hprefix.1
  have hres : ∀ i, |b i - (A *ᵥ x) i| ≤ (A *ᵥ u) i := by
    simpa only [allFin_iff, decide_eq_true_eq, mulVec_eq, rational_abs_eq] using hparts.2
  have he : A *ᵥ (y - x) = b - A *ᵥ x := by rw [Matrix.mulVec_sub, hy]
  have hp := scaled_mmatrix_order_reflecting hmat.1 hmat.2.1 hmat.2.2
    (x := u - (y - x)) (fun i => by
      rw [Matrix.mulVec_sub, he]
      change 0 ≤ (A *ᵥ u) i - (b i - (A *ᵥ x) i)
      linarith [hres i, le_abs_self (b i - (A *ᵥ x) i)])
  have hn := scaled_mmatrix_order_reflecting hmat.1 hmat.2.1 hmat.2.2
    (x := u + (y - x)) (fun i => by
      rw [Matrix.mulVec_add, he]
      change 0 ≤ (A *ᵥ u) i + (b i - (A *ᵥ x) i)
      linarith [hres i, neg_le_abs (b i - (A *ᵥ x) i)])
  intro i
  apply abs_le.mpr
  have hpi := hp i
  have hni := hn i
  change 0 ≤ u i - (y i - x i) at hpi
  change 0 ≤ u i + (y i - x i) at hni
  constructor <;> linarith

end Rhone.Computation.LinearCert
