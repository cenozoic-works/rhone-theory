/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs

/-! # Class-resolved survival and the spectrum of a finite killed kernel

For a time-homogeneous pair genealogy with d transient classes, observe survival
from every starting class after each of the first d generations. Cayley–Hamilton
propagates these observations to all dates. Nonnegativity identifies the spectral
radius through the maximum row survival of each matrix power. -/

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.SurvivalSpectrum

open Matrix Finset Polynomial Filter Topology
open scoped Matrix.Norms.Operator BigOperators NNReal ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Probability that a pair is still unmerged, indexed by its initial transient class. -/
def survival (A : Matrix I I ℝ) (k : ℕ) : I → ℝ := A^k *ᵥ fun _ => 1

theorem survival_succ (A : Matrix I I ℝ) (k : ℕ) :
    survival A (k+1) = A *ᵥ survival A k := by
  simp only [survival, pow_succ', mulVec_mulVec]

/-- If the two kernels agree on the d observed transitions of the survival vector,
they agree on every vector in its orbit. The remainder depends only on A. -/
private theorem action_on_orbit [Nonempty I] (A B : Matrix I I ℝ)
    (hs : ∀ k ≤ Fintype.card I, survival A k = survival B k) (t : ℕ) :
    A *ᵥ survival A t = B *ᵥ survival A t := by
  have same (k : ℕ) (hk : k < Fintype.card I) :
      A *ᵥ survival A k = B *ᵥ survival A k := by
    rw [← survival_succ, hs (k+1) hk, survival_succ, hs k hk.le]
  have hne : A.charpoly ≠ 1 := by
    intro h
    have hh := A.charpoly_natDegree_eq_dim
    rw [h, natDegree_one] at hh
    exact (Fintype.card_pos (α := I)).ne' hh.symm
  let p : ℝ[X] := X^t %ₘ A.charpoly
  have hp : p.natDegree < Fintype.card I := by
    simpa only [charpoly_natDegree_eq_dim] using
      natDegree_modByMonic_lt (X^t) A.charpoly_monic hne
  have expand : survival A t =
      ∑ k ∈ range (Fintype.card I), p.coeff k • survival A k := by
    unfold survival
    conv_lhs => rw [Matrix.pow_eq_aeval_mod_charpoly A t, aeval_eq_sum_range' hp A]
    simp only [sum_mulVec, smul_mulVec]
  rw [expand, mulVec_sum, mulVec_sum]
  apply sum_congr rfl
  intro k hk
  rw [mulVec_smul, mulVec_smul, same k (mem_range.mp hk)]

theorem all_dates_identified [Nonempty I] (A B : Matrix I I ℝ)
    (hs : ∀ k ≤ Fintype.card I, survival A k = survival B k) (t : ℕ) :
    survival A t = survival B t := by
  induction t with
  | zero => simp [survival]
  | succ t ih => rw [survival_succ, survival_succ, action_on_orbit A B hs t, ih]

private theorem pow_entry_nonneg (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (t : ℕ) (i j : I) : 0 ≤ (A^t) i j := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

/-- The spectral radius is taken on the complexification, so periodic or
reducible transient dynamics need no extra eigenvalue hypothesis. -/
def radius (A : Matrix I I ℝ) : ℝ≥0∞ := spectralRadius ℂ (Complex.ofRealHom.mapMatrix A)

theorem radius_identified [Nonempty I] (A B : Matrix I I ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hs : ∀ k ≤ Fintype.card I, survival A k = survival B k) :
    radius A = radius B := by
  have norms (k : ℕ) : ‖(Complex.ofRealHom.mapMatrix A)^k‖₊ =
      ‖(Complex.ofRealHom.mapMatrix B)^k‖₊ := by
    rw [← map_pow, ← map_pow, linfty_opNNNorm_def, linfty_opNNNorm_def]
    congr 1
    funext i
    apply Subtype.ext
    change ((∑ j, ‖(((A^k) i j : ℝ):ℂ)‖₊ : ℝ≥0) : ℝ) =
      ((∑ j, ‖(((B^k) i j : ℝ):ℂ)‖₊ : ℝ≥0) : ℝ)
    push_cast
    simpa [survival, mulVec, dotProduct, Real.norm_eq_abs,
      abs_of_nonneg (pow_entry_nonneg A hA k i _),
      abs_of_nonneg (pow_entry_nonneg B hB k i _)] using
        congrFun (all_dates_identified A B hs k) i
  have l := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius
    (Complex.ofRealHom.mapMatrix A)
  simp_rw [norms] at l
  exact tendsto_nhds_unique l (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius _)

/-- Restrict the transition law to distinct-pair classes. The cemetery state is
the event that the two labels have acquired the same ancestor. -/
def killed (C : FinChain (Option I)) : Matrix I I ℝ := fun i j => C.P (some i) (some j)

theorem survival_of_chain (C : FinChain (Option I)) (hc : C.IsAbsorbing none)
    (k : ℕ) (i : I) : C.survival {none} k (some i) = survival (killed C) k i := by
  have hclosed : C.IsAbsorbingSet {none} := by
    intro x hx
    simpa only [mem_singleton.mp hx] using hc
  induction k generalizing i with
  | zero => simp [FinChain.survival, FinChain.stepN_zero, survival, Matrix.one_apply]
  | succ k ih =>
    rw [Rhone.MarkovChain.survival_succ_eq hclosed, survival_succ, Fintype.sum_option]
    simp only [FinChain.survival_of_mem hclosed (mem_singleton_self none), mul_zero, zero_add]
    simp only [ih, killed, mulVec, dotProduct]

theorem chain_radius_identified [Nonempty I] (C D : FinChain (Option I))
    (hc : C.IsAbsorbing none) (hd : D.IsAbsorbing none)
    (obs : ∀ k ≤ Fintype.card I, ∀ i : I,
      C.survival {none} k (some i) = D.survival {none} k (some i)) :
    radius (killed C) = radius (killed D) := by
  apply radius_identified (killed C) (killed D) (fun i j => C.nonneg _ _) (fun i j => D.nonneg _ _)
  intro k hk
  funext i
  simpa only [survival_of_chain C hc, survival_of_chain D hd] using obs k hk i

/-- Consecutive survival columns also identify the entire matrix if they form a basis. -/
def columns {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (offset : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => survival A (offset+j.val) i

theorem columns_shift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    A * columns A 0 = columns A 1 := by
  ext i j
  simpa [columns, Matrix.mul_apply, Matrix.mulVec, dotProduct, Nat.add_comm] using
    (congrFun (survival_succ A j.val) i).symm

theorem recover_matrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : IsUnit (columns A 0).det) : columns A 1 * (columns A 0)⁻¹ = A := by
  rw [← columns_shift, Matrix.mul_nonsing_inv_cancel_right _ _ h]

end Rhone.MarkovChain.SurvivalSpectrum
