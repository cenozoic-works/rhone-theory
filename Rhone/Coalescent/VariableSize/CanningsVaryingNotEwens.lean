/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.FiniteNotEwens
public import Rhone.Coalescent.VariableSize.VariableCanningsIbd

/-! # A changing finite Cannings census with non-Ewens sampling -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsVaryingEwens

open Finset VariableCanningsIbd CanningsFiniteEwens

def variableSweep (P C : ℕ) (hP : 0 < P) : OffspringLaw P C (Fin P) where
  w _ := (P : ℝ)⁻¹
  ν e a := if a = e then C else 0
  w_nonneg _ := by positivity
  sum_w := by
    simp [nsmul_eq_mul, Nat.cast_ne_zero.mpr hP.ne']
  sum_ν e := by simp
  exchangeable τ f := by
    apply Fintype.sum_equiv τ.symm
    intro parent
    have he : (fun i => if τ i = parent then C else 0) =
        (fun i => if i = τ.symm parent then C else 0) := by
      funext i
      simp [τ.eq_symm_apply]
    rw [he]

abbrev PastState := Finpartition (univ : Finset (Fin 4))

def presentLabels (p : PastState) (parent : Fin 4) (m : Marks) (j : Fin 3) :
    Finset (Fin 4) ⊕ Fin 3 :=
  if m j = true then Sum.inr j else Sum.inl (p.part parent)

def presentUpdate (p : PastState) (parent : Fin 4) (m : Marks) : State :=
  finitePartitionOfSetoid (Setoid.ker (presentLabels p parent m))

theorem presentUpdate_eq (p : PastState) (parent : Fin 4) (m : Marks) :
    presentUpdate p parent m = freshPartition m := by
  unfold presentUpdate freshPartition
  congr 1
  apply Setoid.ext
  intro i j
  change presentLabels p parent m i = presentLabels p parent m j ↔ freshLabels m i = freshLabels m j
  by_cases hi : m i = true <;> by_cases hj : m j = true <;>
    simp [presentLabels, freshLabels, hi, hj]

def presentKernel (p : PastState) (q : State) : ℝ :=
  ∑ parent : Fin 4, (variableSweep 4 3 (by decide)).w parent *
    ((1 / 2 : ℝ) ^ 3 * ∑ m : Marks, if presentUpdate p parent m = q then 1 else 0)

theorem presentKernel_eq (p : PastState) (q : State) :
    presentKernel p q = equilibrium q := by
  classical
  unfold presentKernel equilibrium
  simp_rw [presentUpdate_eq, eventMass_factorizes]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, variableSweep, CanningsFiniteEwens.sweepModel, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (∑ _ : Fin 3, ∑ m : Marks, if freshPartition m = q then (1 : ℝ) else 0) =
      3 * ∑ m : Marks, if freshPartition m = q then (1 : ℝ) else 0 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [h]
  norm_num
  ring

def presentLaw (μ : PastState → ℝ) (q : State) : ℝ :=
  ∑ p, μ p * presentKernel p q

theorem presentLaw_eq (μ : PastState → ℝ) (hμ : ∑ p, μ p = 1) : presentLaw μ = equilibrium := by
  funext q
  simp only [presentLaw, presentKernel_eq, ← sum_mul, hμ, one_mul]

theorem no_varyingCensusFiniteCanningsEwens (μ : PastState → ℝ) (hμ : ∑ p, μ p = 1) :
    ¬ ∃ θ : ℝ, 0 < θ ∧
      (∑ p, presentLaw μ p * if samePair p then 1 else 0) = ewensOneBlockMass θ 2 ∧
      (∑ p, presentLaw μ p * if sameTriple p then 1 else 0) = ewensOneBlockMass θ 3 := by
  rw [presentLaw_eq μ hμ]
  exact no_exactFiniteCanningsEwens

end Rhone.Coalescent.CanningsVaryingEwens
