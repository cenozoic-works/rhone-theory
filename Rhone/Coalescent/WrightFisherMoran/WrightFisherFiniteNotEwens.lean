/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Cannings.FiniteNotEwens

/-! # A finite haploid Wright–Fisher counterexample to exact Ewens sampling -/

@[expose] public section

namespace Rhone.Coalescent.WrightFisherFiniteEwens

open Finset Matrix Rhone.MarkovChain CanningsFiniteEwens

abbrev Copy := Fin 3
abbrev PartitionCode := Fin 5
abbrev Birth := Copy × Bool
abbrev Generation := Birth × Birth × Birth

def representative (p : PartitionCode) : Copy → Copy :=
  ![![0, 0, 0], ![0, 0, 2], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2]] p

def partitionCode {L : Type*} [DecidableEq L] (label : Copy → L) : PartitionCode :=
  if label 0 = label 1 then
    if label 0 = label 2 then 0 else 1
  else if label 0 = label 2 then 2 else if label 1 = label 2 then 3 else 4

theorem partitionCode_eq_iff {L : Type*} [DecidableEq L] (label : Copy → L) (i j : Copy) :
    representative (partitionCode label) i = representative (partitionCode label) j ↔
      label i = label j := by
  by_cases h01 : label 0 = label 1 <;> by_cases h02 : label 0 = label 2 <;>
    by_cases h12 : label 1 = label 2 <;> fin_cases i <;> fin_cases j <;>
    simp_all [partitionCode, representative, eq_comm]
  all_goals exact Ne.symm h01

def birthAt (e : Generation) : Copy → Birth := ![e.1, e.2.1, e.2.2]

def childLabel (p : PartitionCode) (e : Generation) (i : Copy) : Copy ⊕ Copy :=
  if (birthAt e i).2 then Sum.inr i else Sum.inl (representative p (birthAt e i).1)

def update (p : PartitionCode) (e : Generation) : PartitionCode :=
  partitionCode (childLabel p e)

noncomputable def eventMass (_ : Generation) : ℝ := 1 / 216

theorem eventMass_independent (e : Generation) :
    eventMass e = ((1 / 3 : ℝ) * (1 / 2)) ^ 3 := by
  norm_num [eventMass]

theorem eventMass_sum : ∑ e, eventMass e = 1 := by
  norm_num [eventMass, Fintype.card_prod]

noncomputable def chain : FinChain PartitionCode :=
  FinChain.ofWeightedUpdate eventMass (by intro e; norm_num [eventMass])
    eventMass_sum update

def transitionCount (p q : PartitionCode) : ℕ :=
  ∑ e : Generation, if update p e = q then 1 else 0

private def countTable (p q : PartitionCode) : ℕ :=
  ![![27, 27, 27, 27, 108], ![9, 21, 21, 21, 144], ![9, 21, 21, 21, 144],
    ![9, 21, 21, 21, 144], ![3, 15, 15, 15, 168]] p q

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private theorem transitionCount_eq (p q : PartitionCode) :
    transitionCount p q = countTable p q := by
  fin_cases p <;> fin_cases q <;> decide

theorem chain_P (p q : PartitionCode) : chain.P p q = (transitionCount p q : ℝ) / 216 := by
  classical
  let test (z : PartitionCode) : ℝ := if z = q then 1 else 0
  have h := FinChain.expect_ofWeightedUpdate eventMass
    (by intro e; norm_num [eventMass]) eventMass_sum update test p
  change chain.expect test p = _ at h
  rw [FinChain.expect_apply] at h
  simp only [test, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  rw [h, transitionCount]
  push_cast
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro e _
  split_ifs <;> norm_num [eventMass]

noncomputable def equilibrium (p : PartitionCode) : ℝ :=
  ![(8 : ℝ) / 350, 27 / 350, 27 / 350, 27 / 350, 261 / 350] p

theorem equilibrium_stationary :
    (∀ p, 0 ≤ equilibrium p) ∧ (∑ p, equilibrium p = 1) ∧
      equilibrium ᵥ* chain.P = equilibrium := by
  constructor
  · intro p
    fin_cases p <;> norm_num [equilibrium]
  constructor
  · norm_num [equilibrium, Fin.sum_univ_five]
  · funext p
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five]
    simp only [chain_P, transitionCount_eq]
    fin_cases p <;> norm_num [equilibrium, countTable]

theorem equilibrium_pair_any (i j : Copy) (hij : i ≠ j) :
    (∑ p, equilibrium p * if representative p i = representative p j then 1 else 0) =
      1 / 10 := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [Fin.sum_univ_five, representative, equilibrium]

theorem equilibrium_triple :
    (∑ p, equilibrium p *
      if representative p 0 = representative p 1 ∧ representative p 0 = representative p 2
      then 1 else 0) = 4 / 175 := by
  norm_num [Fin.sum_univ_five, representative, equilibrium]

/-- Source: ewens1972, eq. (23), p. 95. -/
theorem no_exactFiniteWrightFisherEwens :
    ¬ ∃ θ : ℝ, 0 < θ ∧
      (∑ p, equilibrium p * if representative p 0 = representative p 1 then 1 else 0) =
        ewensOneBlockMass θ 2 ∧
      (∑ p, equilibrium p *
        if representative p 0 = representative p 1 ∧ representative p 0 = representative p 2
        then 1 else 0) = ewensOneBlockMass θ 3 := by
  rintro ⟨θ, hθ, hp, ht⟩
  rw [equilibrium_pair_any 0 1 (by decide), ewensOneBlockMass_pair θ hθ] at hp
  rw [equilibrium_triple, ewensOneBlockMass_triple θ hθ] at ht
  have hn : 1 + θ ≠ 0 := by positivity
  have he : θ = 9 := by
    field_simp at hp
    linarith
  norm_num [he] at ht

end Rhone.Coalescent.WrightFisherFiniteEwens
