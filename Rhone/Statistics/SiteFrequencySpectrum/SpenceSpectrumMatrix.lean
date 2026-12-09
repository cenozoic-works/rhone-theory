/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.RepeatedExitRates
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # The Spence eigenvector recurrence with repeated exit rates -/

@[expose] public section

namespace Rhone.Statistics.SpenceSpectrumMatrix

open Finset Matrix NormedSpace MeasureTheory
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain
open scoped Matrix

def priorIndex {n : ℕ} (i : Fin n) (k : Fin i.val) : Fin n :=
  ⟨k.val, k.isLt.trans i.isLt⟩

private theorem priorIndex_lt {n : ℕ} (i : Fin n) (k : Fin i.val) : priorIndex i k < i :=
  k.isLt

noncomputable def eigenvectorEntry {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : ℝ :=
  if i < j then 0 else if i = j then 1 else if Q j j - Q i i = 0 then 0 else
    (∑ k : Fin i.val, Q i (priorIndex i k) * eigenvectorEntry Q j (priorIndex i k)) /
      (Q j j - Q i i)
termination_by i.val
decreasing_by exact k.isLt

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.5, p. 5. -/
noncomputable def eigenvectors {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => eigenvectorEntry Q j i

private theorem entry_of_lt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i < j) : eigenvectorEntry Q j i = 0 := by
  rw [eigenvectorEntry, ite_eq_left hij]

@[simp]
theorem eigenvectors_diag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    eigenvectors Q i i = 1 := by
  change eigenvectorEntry Q i i = 1
  rw [eigenvectorEntry, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

theorem eigenvectors_of_lt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i < j) : eigenvectors Q i j = 0 :=
  entry_of_lt Q hij

theorem eigenvectors_of_tie {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hji : j < i) (hdiag : Q i i = Q j j) : eigenvectors Q i j = 0 := by
  change eigenvectorEntry Q j i = 0
  rw [eigenvectorEntry, ite_eq_right (not_lt_of_ge hji.le), ite_eq_right (ne_of_gt hji),
    hdiag, sub_self, ite_eq_left rfl]

private theorem entry_mul_gap {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hTie : ∀ i j k, j ≤ k → k < i → Q i i = Q j j → Q i k = 0) (i j : Fin n) :
    (Q j j - Q i i) * eigenvectorEntry Q j i =
      ∑ k : Fin i.val, Q i (priorIndex i k) * eigenvectorEntry Q j (priorIndex i k) := by
  by_cases hij : i ≤ j
  · have hzero :
        ∑ k : Fin i.val, Q i (priorIndex i k) * eigenvectorEntry Q j (priorIndex i k) = 0 := by
      apply sum_eq_zero
      intro k _
      rw [entry_of_lt Q ((priorIndex_lt i k).trans_le hij), mul_zero]
    rw [hzero]
    rcases hij.lt_or_eq with hij | rfl
    · rw [entry_of_lt Q hij, mul_zero]
    · rw [sub_self, zero_mul]
  · have hji : j < i := lt_of_not_ge hij
    by_cases hgap : Q j j - Q i i = 0
    · rw [hgap, zero_mul]
      symm
      apply sum_eq_zero
      intro k _
      by_cases hkj : priorIndex i k < j
      · rw [entry_of_lt Q hkj, mul_zero]
      · rw [hTie i j (priorIndex i k) (le_of_not_gt hkj) (priorIndex_lt i k)
          (sub_eq_zero.mp hgap).symm, zero_mul]
    · rw [eigenvectorEntry, ite_eq_right (not_lt_of_ge hji.le), ite_eq_right (ne_of_gt hji),
        ite_eq_right hgap, mul_comm, div_mul_cancel₀ _ hgap]

private theorem sum_lt_add_diag {n : ℕ} (i : Fin n) (f : Fin n → ℝ)
    (hf : ∀ k, i < k → f k = 0) :
    (∑ k, f k) = (∑ k : Fin i.val, f (priorIndex i k)) + f i := by
  let e : Fin i.val ↪ Fin n :=
    ⟨priorIndex i, fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  have he : (univ : Finset (Fin i.val)).map e ⊆ univ.erase i := by
    intro k hk
    obtain ⟨a, -, rfl⟩ := mem_map.1 hk
    exact mem_erase.2 ⟨ne_of_lt (priorIndex_lt i a), mem_univ _⟩
  have hsum : (∑ k ∈ (univ : Finset (Fin i.val)).map e, f k) = ∑ k ∈ univ.erase i, f k := by
    apply sum_subset he
    intro k hk hno
    apply hf
    have hne := ne_of_mem_erase hk
    by_contra! hki
    have hlt : k < i := lt_of_le_of_ne hki hne
    let a : Fin i.val := ⟨k.val, hlt⟩
    apply hno
    exact mem_map.2 ⟨a, mem_univ _, Fin.ext rfl⟩
  rw [← sum_erase_add univ f (mem_univ i), ← hsum, sum_map]
  rfl

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.5, p. 5. -/
theorem mul_eigenvectors_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsLowerTriangular)
    (hTie : ∀ i j k, j ≤ k → k < i → Q i i = Q j j → Q i k = 0) :
    Q * eigenvectors Q = eigenvectors Q * diagonal (fun i => Q i i) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  change (∑ k, Q i k * eigenvectorEntry Q j k) = eigenvectorEntry Q j i * Q j j
  rw [sum_lt_add_diag i _ (fun k hk => by rw [hQ hk, zero_mul])]
  nlinarith only [entry_mul_gap Q hTie i j]

theorem eigenvectors_det {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (eigenvectors Q).det = 1 := by
  have h : (eigenvectors Q).IsLowerTriangular := fun _ _ hij => eigenvectors_of_lt Q hij
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.5, p. 5. -/
theorem eq_eigenvectors_mul_diagonal_mul_inv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsLowerTriangular)
    (hTie : ∀ i j k, j ≤ k → k < i → Q i i = Q j j → Q i k = 0) :
    Q = eigenvectors Q * diagonal (fun i => Q i i) * (eigenvectors Q)⁻¹ := by
  have hu : IsUnit (eigenvectors Q).det := by rw [eigenvectors_det]; exact isUnit_one
  rw [← mul_eigenvectors_eq Q hQ hTie, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one]

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.6, pp. 5–6. -/
theorem exp_smul_eq_eigenvectors {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsLowerTriangular)
    (hTie : ∀ i j k, j ≤ k → k < i → Q i i = Q j j → Q i k = 0) (t : ℝ) :
    exp (t • Q) =
      eigenvectors Q * diagonal (fun i => Real.exp (t * Q i i)) * (eigenvectors Q)⁻¹ := by
  have hu : IsUnit (eigenvectors Q) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [eigenvectors_det]
    exact isUnit_one)
  have hs : t • Q =
      eigenvectors Q * diagonal (fun i => t * Q i i) * (eigenvectors Q)⁻¹ := by
    have hd : (t • diagonal (fun i => Q i i)) = diagonal (fun i => t * Q i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.smul_apply, smul_eq_mul]
      · simp [Matrix.smul_apply, hij]
    rw [← hd, mul_smul_comm, smul_mul_assoc, ← eq_eigenvectors_mul_diagonal_mul_inv Q hQ hTie]
  rw [hs, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, Pi.exp_def]
  simp only [Real.exp_eq_exp_ℝ]

/-- Source: spence_kamm_song2016, arXiv v2, Lemmas 2.5–2.6, pp. 5–6. -/
theorem xiBlockChain_semigroup_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (t : ℝ) :
    (xiBlockChain Ξ n).semigroup t =
      eigenvectors (xiBlockChain Ξ n).Q *
        diagonal (fun i => Real.exp (t * (xiBlockChain Ξ n).Q i i)) *
        (eigenvectors (xiBlockChain Ξ n).Q)⁻¹ := by
  apply exp_smul_eq_eigenvectors
  · exact fun _ _ hij => xiBlockChain_Q_eq_zero_of_lt Ξ hij
  · intro i j k hjk hki hdiag
    exact xiBlockChain_Q_eq_zero_of_rate_eq Ξ hjk hki (congrArg Neg.neg hdiag)


/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.6, pp. 5–6. -/
noncomputable def exposureWeights {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (reward : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => eigenvectors Q i j * ((eigenvectors Q)⁻¹ *ᵥ reward) j

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.6, pp. 5–6. -/
theorem exposureWeights_eq_source_column {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (root i j : Fin n) (hcol : ∀ k, eigenvectors Q k root = 1) (hj : j ≠ root) :
    exposureWeights Q (fun k => if k = root then 0 else 1) i j =
      -(eigenvectors Q i j * (eigenvectors Q)⁻¹ j root) := by
  have hu : IsUnit (eigenvectors Q).det := by rw [eigenvectors_det]; exact isUnit_one
  have hcol' : eigenvectors Q *ᵥ Pi.single root (1 : ℝ) = 1 := by
    funext k
    rw [Matrix.mulVec_single_one]
    exact hcol k
  have hinv : (eigenvectors Q)⁻¹ *ᵥ (1 : Fin n → ℝ) = Pi.single root 1 := by
    rw [← hcol', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hreward : (fun k : Fin n => if k = root then (0 : ℝ) else 1) = 1 - Pi.single root 1 := by
    funext k
    by_cases hk : k = root <;> simp [hk]
  rw [hreward]
  unfold exposureWeights
  rw [Matrix.mulVec_sub, Pi.sub_apply, hinv, Matrix.mulVec_single_one]
  simp [hj, Matrix.col]

private theorem semigroup_mulVec_apply_eq_sum {n : ℕ} (R : RateChain (Fin n))
    (reward : Fin n → ℝ) (t : ℝ) (i : Fin n)
    (h : R.semigroup t =
      eigenvectors R.Q * diagonal (fun j => Real.exp (t * R.Q j j)) * (eigenvectors R.Q)⁻¹) :
    (R.semigroup t *ᵥ reward) i =
      ∑ j, exposureWeights R.Q reward i j * Real.exp (t * R.Q j j) := by
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_apply_eq_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mulVec_diagonal]
  unfold exposureWeights
  ring

/-- Source: spence_kamm_song2016, arXiv v2, Lemma 2.6, pp. 5–6. -/
theorem integral_xiBlockChain_semigroup_mulVec {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (clock : T → ℝ) (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (reward : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (hc : ∀ j, exposureWeights (xiBlockChain Ξ n).Q reward i j ≠ 0 →
      Integrable (fun t => Real.exp (clock t * (xiBlockChain Ξ n).Q j j)) μ) :
    (∫ t, ((xiBlockChain Ξ n).semigroup (clock t) *ᵥ reward) i ∂μ) =
      ∑ j, exposureWeights (xiBlockChain Ξ n).Q reward i j *
        (∫ t, Real.exp (clock t * (xiBlockChain Ξ n).Q j j) ∂μ) := by
  simp_rw [fun t => semigroup_mulVec_apply_eq_sum (xiBlockChain Ξ n) reward (clock t) i
    (xiBlockChain_semigroup_eq Ξ n (clock t))]
  have hint (j : Fin (n + 1)) : Integrable (fun t =>
      exposureWeights (xiBlockChain Ξ n).Q reward i j *
        Real.exp (clock t * (xiBlockChain Ξ n).Q j j)) μ := by
    by_cases h : exposureWeights (xiBlockChain Ξ n).Q reward i j = 0
    · simp [h]
    · exact (hc j h).const_mul _
  rw [integral_finsetSum _ (fun j _ => hint j)]
  simp_rw [integral_const_mul]

noncomputable def fourTipA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![12, -12, 4; -6, 12, -6; 0, -4, 4]

noncomputable def fourTipTwoFamilyL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 3/2, -1/2, 0; 7/4, 0, -3/4]

/-- Source: spence_kamm_song2016, arXiv v2, Theorem 2.1, p. 3 (four-tip matrix check). -/
theorem fourTipTwoFamily_matrix_check :
    fourTipA *ᵥ (fourTipTwoFamilyL *ᵥ ![3/4, 7/16, 7/16]) = ![33/16, 15/32, 5/16] := by
  ext i
  fin_cases i <;> norm_num [fourTipA, fourTipTwoFamilyL, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_three, Matrix.cons_val_two]

end Rhone.Statistics.SpenceSpectrumMatrix
