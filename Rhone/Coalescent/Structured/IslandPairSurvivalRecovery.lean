/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Structured.IslandTaggedPairSpectrum

/-! # Identifying the killed pair kernel from two generations of survival
Start a pair in either of two transient classes. Observe only whether it is
still unmerged after one and two generations. All results use exact law
probabilities and a time-homogeneous killed kernel. -/

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.IslandPairSurvivalRecovery

open Matrix Finset IslandTaggedPairSpectrum

abbrev Kernel2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Conditional survival probabilities, indexed by the starting pair class. -/
def survival (A : Kernel2) : ℕ → Fin 2 → ℝ
  | 0 => fun _ => 1
  | n+1 => A *ᵥ survival A n

theorem survival_one (A : Kernel2) (i : Fin 2) :
    survival A 1 i = A i 0 + A i 1 := by
  simp [survival, mulVec, dotProduct, Fin.sum_univ_two]

theorem survival_two (A : Kernel2) (i : Fin 2) :
    survival A 2 i = A i 0 * survival A 1 0 + A i 1 * survival A 1 1 := by
  change (A *ᵥ survival A 1) i = _
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- In each row, two observations give two linear equations. -/
def recover (p q : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  if j = 0 then (q i - p i * p 1)/(p 0-p 1)
  else (p i * p 0 - q i)/(p 0-p 1)

theorem recover_eq (A : Kernel2) (h : survival A 1 0 ≠ survival A 1 1) :
    recover (survival A 1) (survival A 2) = A := by
  ext i j
  have hd := sub_ne_zero.mpr h
  fin_cases j
  · change (survival A 2 i - survival A 1 i * survival A 1 1) /
      (survival A 1 0 - survival A 1 1) = A i 0
    rw [div_eq_iff hd, survival_two, survival_one A i]
    ring
  · change (survival A 1 i * survival A 1 0 - survival A 2 i) /
      (survival A 1 0 - survival A 1 1) = A i 1
    rw [div_eq_iff hd, survival_two, survival_one A i]
    ring

theorem unique_kernel (A B : Kernel2) (h : survival A 1 0 ≠ survival A 1 1)
    (h₁ : survival A 1 = survival B 1) (h₂ : survival A 2 = survival B 2) : A = B := by
  have hB : survival B 1 0 ≠ survival B 1 1 := by rwa [← h₁]
  rw [← recover_eq A h, h₁, h₂, recover_eq B hB]

/-- If the first-day survival is homogeneous, even observing all dates returns
only its powers. -/
theorem equal_rows_survival (A : Kernel2) (p : ℝ) (h : ∀ i, survival A 1 i = p)
    (n : ℕ) (i : Fin 2) : survival A n i = p^n := by
  induction n generalizing i with
  | zero => simp [survival]
  | succ n ih =>
    change (A *ᵥ survival A n) i = _
    simp only [mulVec, dotProduct, Fin.sum_univ_two, ih]
    rw [← add_mul, ← survival_one, h, pow_succ, mul_comm]

private def diagonalHalf : Kernel2 := ![![1/2,0],![0,1/2]]
private def uniformHalf : Kernel2 := ![![1/4,1/4],![1/4,1/4]]

/-- Two substochastic kernels with different within-class transitions yield
identical survival observations at every generation. -/
theorem identical_survival_distinct_kernels :
    ∃ A B : Kernel2, A ≠ B ∧ (∀ i j, 0 ≤ A i j ∧ 0 ≤ B i j) ∧
      (∀ i, survival A 1 i = 1/2 ∧ survival B 1 i = 1/2) ∧
      ∀ n, survival A n = survival B n := by
  have hrow (j : Fin 2) : survival diagonalHalf 1 j = 1/2 ∧ survival uniformHalf 1 j = 1/2 := by
    rw [survival_one, survival_one]
    fin_cases j <;> norm_num [diagonalHalf, uniformHalf]
  refine ⟨diagonalHalf, uniformHalf, ?_, ?_, hrow, ?_⟩
  · intro h
    have e := congrFun (congrFun h 0) 0
    norm_num [diagonalHalf, uniformHalf] at e
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonalHalf, uniformHalf]
  · intro n
    funext i
    exact (equal_rows_survival _ _ (fun j => (hrow j).1) n i).trans
      (equal_rows_survival _ _ (fun j => (hrow j).2) n i).symm

/-- With homogeneous survival, the other characteristic root is A00 − A10.
Nonnegative entries bound it above by the observed common survival. -/
theorem homogeneous_leading_root (A : Kernel2) (p : ℝ) (h : ∀ i, survival A 1 i = p)
    (hn : ∀ i j, 0 ≤ A i j) : IsGreatest {r | characteristic A r = 0} p := by
  have h₀ := h 0
  have h₁ := h 1
  rw [survival_one] at h₀ h₁
  have factor (r : ℝ) : characteristic A r = (r-p)*(r-(A 0 0-A 1 0)) := by
    unfold characteristic
    rw [show A 0 1 = p-A 0 0 by linarith, show A 1 1 = p-A 1 0 by linarith]
    ring
  constructor
  · change characteristic A p = 0
    simp [factor]
  · intro r hr
    change characteristic A r = 0 at hr
    rw [factor, mul_eq_zero] at hr
    rcases hr with hr | hr
    · linarith
    · linarith [hn 0 1, hn 1 0]

/-- Whether or not rows can be recovered, identical exact observations in the
two starting classes identify the largest real multiplier for nonnegative kernels. -/
theorem leading_root_identified (A B : Kernel2) (ha : ∀ i j, 0 ≤ A i j)
    (hb : ∀ i j, 0 ≤ B i j) (h₁ : survival A 1 = survival B 1)
    (h₂ : survival A 2 = survival B 2) (r : ℝ) :
    IsGreatest {u | characteristic A u = 0} r ↔ IsGreatest {u | characteristic B u = 0} r := by
  by_cases he : survival A 1 0 = survival A 1 1
  · have hs (i : Fin 2) : survival A 1 i = survival A 1 0 := by fin_cases i <;> simp [he]
    have ht (i : Fin 2) : survival B 1 i = survival A 1 0 := by rw [← h₁]; exact hs i
    have hA := homogeneous_leading_root A _ hs ha
    have hB := homogeneous_leading_root B _ ht hb
    constructor
    · intro h
      simpa [h.unique hA] using hB
    · intro h
      simpa [h.unique hB] using hA
  · rw [unique_kernel A B he h₁ h₂]

/-- Both physically derived matrices from the tagged-lineage counterexample
are in the identifiable region for the pair-survival observation. -/
theorem physical_pair_recovery :
    recover (survival wfMatrix 1) (survival wfMatrix 2) = wfMatrix ∧
    recover (survival mixedMatrix 1) (survival mixedMatrix 2) = mixedMatrix := by
  constructor <;> apply recover_eq <;> rw [survival_one, survival_one] <;>
    norm_num [wfMatrix, mixedMatrix]

open Rhone.MarkovChain WrightFisherIslandIbd IslandTaggedParentNonidentifiability

/-- Extending class functions by zero on the absorbed diagonal preserves the
physical label pair and discards a lineage pair only after coalescence. -/
def extend (f : Fin 2 → ℝ) (z : Copy × Copy) : ℝ :=
  if z.1 = z.2 then 0 else f (demeClass z.1 z.2)

private theorem extend_sum (f : Fin 2 → ℝ) (x y : Copy) :
    extend f (x,y) = ∑ j : Fin 2, inClass j x y * f j := by
  by_cases h : x = y
  · simp [extend, inClass, h]
  · simp [extend, inClass, h, ite_mul]

private theorem physical_step (K : FinChain (Copy × Copy)) (A : Kernel2)
    (hd : ∀ x p q : Copy, p ≠ q → K.P (x,x) (p,q) = 0)
    (hc : ∀ x y : Copy, x ≠ y → ∀ j, classMass K x y j = A (demeClass x y) j)
    (f : Fin 2 → ℝ) : K.expect (extend f) = extend (A *ᵥ f) := by
  funext z
  rcases z with ⟨x,y⟩
  rw [FinChain.expect_apply, Fintype.sum_prod_type]
  by_cases he : x = y
  · subst y
    simp only [extend, ↓reduceIte]
    apply sum_eq_zero
    intro p _
    apply sum_eq_zero
    intro q _
    by_cases hp : p = q
    · simp [hp]
    · simp [hp, hd x p q hp]
  · simp only [extend, ite_eq_right he, mulVec, dotProduct]
    simp_rw [← hc x y he]
    change (∑ p : Copy, ∑ q : Copy, K.P (x,y) (p,q) * extend f (p,q)) =
      ∑ j : Fin 2, classMass K x y j * f j
    simp_rw [extend_sum, mul_sum, ← mul_assoc]
    simp only [classMass, sum_mul]
    conv_lhs => enter [2,p]; rw [sum_comm]
    rw [sum_comm]

theorem physical_survival (K : FinChain (Copy × Copy)) (A : Kernel2)
    (hd : ∀ x p q : Copy, p ≠ q → K.P (x,x) (p,q) = 0)
    (hc : ∀ x y : Copy, x ≠ y → ∀ j, classMass K x y j = A (demeClass x y) j)
    (n : ℕ) :
    K.expectN n (extend (fun _ => 1)) = extend (survival A n) := by
  induction n with
  | zero => rw [FinChain.expectN_zero]; rfl
  | succ n ih => rw [FinChain.expectN_succ, ih, physical_step K A hd hc]; rfl

private theorem mixed_diagonal (x p q : Copy) (h : p ≠ q) :
    pairMixture.P (x,x) (p,q) = 0 := by
  change ((∑ b : Copy, if ancestralPair (permute b) (x,x) = (p,q) then (1:ℝ)/4 else 0) +
    (backwardChain activeParent).P (x,x) (p,q)) / 2 = 0
  have hn (b : Copy) : ancestralPair (permute b) (x,x) ≠ (p,q) := by
    intro he
    exact h ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
  simp [hn, coalesced_stays_coalesced activeParent x p q h]

/-- The survival used for inversion is the observed probability of distinct
physical ancestors, for all generations in each of the two reproduction laws. -/
theorem labelled_pair_survival (n : ℕ) :
    (backwardChain independentParent).expectN n (extend (fun _ => 1)) =
      extend (survival wfMatrix n) ∧
    pairMixture.expectN n (extend (fun _ => 1)) = extend (survival mixedMatrix n) :=
  ⟨physical_survival _ _ (coalesced_stays_coalesced independentParent)
     (fun _ _ h j => (killed_pair_matrices h j).1) n,
   physical_survival _ _ mixed_diagonal (fun _ _ h j => (killed_pair_matrices h j).2) n⟩

end Rhone.Coalescent.IslandPairSurvivalRecovery
