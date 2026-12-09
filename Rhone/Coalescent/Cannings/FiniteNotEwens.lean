/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates
public import Rhone.Coalescent.CanningsInbreedingEffective
public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit
public import Rhone.Probability.Ewens

/-! # A finite Cannings counterexample to exact Ewens sampling -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsFiniteEwens

open Finset Matrix Rhone.MarkovChain Rhone.Probability

abbrev State := Finpartition (univ : Finset (Fin 3))
abbrev Marks := Fin 3 → Bool
abbrev Event := Fin 3 × Marks

def freshLabels (m : Marks) (j : Fin 3) : Option (Fin 3) :=
  if m j = true then some j else none

def freshPartition (m : Marks) : State :=
  finitePartitionOfSetoid (Setoid.ker (freshLabels m))

def physicalLabels (p : State) (e : Event) (j : Fin 3) : Finset (Fin 3) ⊕ Fin 3 :=
  if e.2 j = true then Sum.inr j else Sum.inl (p.part e.1)

def physicalUpdate (p : State) (e : Event) : State :=
  finitePartitionOfSetoid (Setoid.ker (physicalLabels p e))

theorem physicalUpdate_eq (p : State) (e : Event) : physicalUpdate p e = freshPartition e.2 := by
  unfold physicalUpdate freshPartition
  congr 1
  apply Setoid.ext
  intro i j
  change physicalLabels p e i = physicalLabels p e j ↔ freshLabels e.2 i = freshLabels e.2 j
  by_cases hi : e.2 i = true <;> by_cases hj : e.2 j = true <;>
    simp [physicalLabels, freshLabels, hi, hj]

def sweepModel : CanningsModel 3 (Fin 3) where
  w _ := 1 / 3
  ν parent i := if i = parent then 3 else 0
  w_nonneg _ := by norm_num
  sum_w := by norm_num
  sum_ν parent := by simp
  exchangeable τ f := by
    apply Fintype.sum_equiv τ.symm
    intro parent
    have he : (fun i => if τ i = parent then (3 : ℕ) else 0) =
        (fun i => if i = τ.symm parent then 3 else 0) := by
      funext i
      simp [τ.eq_symm_apply]
    rw [he]

def eventMass (_ : Event) : ℝ := 1 / 24

theorem eventMass_sum : ∑ e, eventMass e = 1 := by
  norm_num [eventMass, Fintype.card_prod, Fintype.card_fun]

theorem eventMass_factorizes (e : Event) :
    eventMass e = sweepModel.w e.1 * (1 / 2 : ℝ) ^ 3 := by
  norm_num [eventMass, sweepModel]

def chain : FinChain State :=
  FinChain.ofWeightedUpdate eventMass (by intro e; unfold eventMass; norm_num)
    eventMass_sum physicalUpdate

def equilibrium (p : State) : ℝ := ∑ e, eventMass e * if freshPartition e.2 = p then 1 else 0

theorem chain_P_eq (p q : State) : chain.P p q = equilibrium q := by
  classical
  let test (z : State) : ℝ := if z = q then 1 else 0
  have h := FinChain.expect_ofWeightedUpdate eventMass
    (by intro e; unfold eventMass; norm_num) eventMass_sum physicalUpdate test p
  change chain.expect test p = _ at h
  rw [FinChain.expect_apply] at h
  simp only [test, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    physicalUpdate_eq] at h
  simpa only [equilibrium, mul_ite, mul_one, mul_zero] using h

theorem any_normalized_law_after_one (p : State → ℝ) (hp : ∑ q, p q = 1) :
    p ᵥ* chain.P = equilibrium := by
  funext q
  simp only [vecMul, dotProduct, chain_P_eq, ← sum_mul, hp, one_mul]

theorem equilibrium_stationary :
    (∀ p, 0 ≤ equilibrium p) ∧ (∑ p, equilibrium p = 1) ∧ equilibrium ᵥ* chain.P = equilibrium := by
  let p : State := freshPartition (fun _ => false)
  have hsum : ∑ q, equilibrium q = 1 := by
    simp_rw [← chain_P_eq p]
    exact chain.row_sum p
  exact ⟨fun q => by rw [← chain_P_eq p]; exact chain.nonneg p q, hsum,
    any_normalized_law_after_one equilibrium hsum⟩

def samePair (p : State) : Prop := (1 : Fin 3) ∈ p.part 0

def sameTriple (p : State) : Prop := samePair p ∧ (2 : Fin 3) ∈ p.part 0

instance (p : State) : Decidable (samePair p) := by unfold samePair; infer_instance

instance (p : State) : Decidable (sameTriple p) := by unfold sameTriple; infer_instance

theorem freshPartition_pair_iff (m : Marks) :
    samePair (freshPartition m) ↔ m 0 = false ∧ m 1 = false := by
  unfold samePair freshPartition
  rw [finitePartitionOfSetoid_mem_part]
  change freshLabels m 0 = freshLabels m 1 ↔ _
  cases h0 : m 0 <;> cases h1 : m 1 <;> simp [freshLabels, h0, h1]

theorem freshPartition_triple_iff (m : Marks) :
    sameTriple (freshPartition m) ↔ m 0 = false ∧ m 1 = false ∧ m 2 = false := by
  unfold sameTriple
  rw [freshPartition_pair_iff]
  have h : (2 : Fin 3) ∈ (freshPartition m).part 0 ↔ m 0 = false ∧ m 2 = false := by
    unfold freshPartition
    rw [finitePartitionOfSetoid_mem_part]
    change freshLabels m 0 = freshLabels m 2 ↔ _
    cases h0 : m 0 <;> cases h2 : m 2 <;> simp [freshLabels, h0, h2]
  rw [h]
  tauto

theorem equilibrium_observation (test : State → ℝ) :
    ∑ p, equilibrium p * test p = ∑ e, eventMass e * test (freshPartition e.2) := by
  let p : State := freshPartition (fun _ => false)
  simp_rw [← chain_P_eq p]
  rw [← FinChain.expect_apply, chain, FinChain.expect_ofWeightedUpdate]
  simp_rw [physicalUpdate_eq]

theorem equilibrium_pair_any (i j : Fin 3) (hij : i ≠ j) :
    (∑ p, equilibrium p * if j ∈ p.part i then 1 else 0) = 1 / 4 := by
  have hn (a b : Fin 3) :
      a ≠ b → (∑ m : Marks, if m a = false ∧ m b = false then (1 : ℕ) else 0) = 2 := by
    fin_cases a <;> fin_cases b <;> decide
  have hr : (∑ m : Marks, if m i = false ∧ m j = false then (1 : ℝ) else 0) = 2 := by
    exact_mod_cast hn i j hij
  have he (m : Marks) : j ∈ (freshPartition m).part i ↔ m i = false ∧ m j = false := by
    unfold freshPartition
    rw [finitePartitionOfSetoid_mem_part]
    change freshLabels m i = freshLabels m j ↔ _
    cases hi : m i <;> cases hj : m j <;> simp [freshLabels, hi, hj, hij]
  rw [show (∑ p, equilibrium p * if j ∈ p.part i then 1 else 0) =
    ∑ e, eventMass e * if j ∈ (freshPartition e.2).part i then 1 else 0 from
      equilibrium_observation _]
  simp_rw [he]
  simp only [Fintype.sum_prod_type, eventMass, ← mul_sum, hr, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem equilibrium_pair_triple :
    (∑ p, equilibrium p * if samePair p then 1 else 0) = 1 / 4 ∧
    (∑ p, equilibrium p * if sameTriple p then 1 else 0) = 1 / 8 := by
  classical
  have ht : (∑ m : Marks, if m 0 = false ∧ m 1 = false ∧ m 2 = false then (1 : ℕ) else 0) = 1 := by
    decide
  have htr : (∑ m : Marks, if m 0 = false ∧ m 1 = false ∧ m 2 = false then (1 : ℝ) else 0) = 1 := by
    exact_mod_cast ht
  constructor
  · exact equilibrium_pair_any 0 1 (by decide)
  · rw [show (∑ p, equilibrium p * if sameTriple p then 1 else 0) =
      ∑ e, eventMass e * if sameTriple (freshPartition e.2) then 1 else 0 from
        equilibrium_observation _]
    simp_rw [freshPartition_triple_iff]
    simp only [Fintype.sum_prod_type, eventMass, ← mul_sum, htr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num

def ewensOneBlockMass (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = 1), esf θ p

theorem ewensOneBlockMass_pair (θ : ℝ) (hθ : 0 < θ) :
    ewensOneBlockMass θ 2 = 1 / (1 + θ) := by
  have hs : Nat.stirlingFirst 2 1 = 1 := by decide
  have hn : θ ≠ 0 := hθ.ne'
  have h1 : 1 + θ ≠ 0 := by positivity
  unfold ewensOneBlockMass
  rw [sum_esf_card, hs]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one,
    Nat.cast_one, Nat.cast_zero, add_zero, pow_one]
  field_simp
  ring

theorem ewensOneBlockMass_triple (θ : ℝ) (hθ : 0 < θ) :
    ewensOneBlockMass θ 3 = 2 / ((1 + θ) * (2 + θ)) := by
  have hs : Nat.stirlingFirst 3 1 = 2 := by decide
  have hn : θ ≠ 0 := hθ.ne'
  have h1 : 1 + θ ≠ 0 := by positivity
  have h2 : 2 + θ ≠ 0 := by positivity
  unfold ewensOneBlockMass
  rw [sum_esf_card, hs]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, pow_one]
  field_simp
  ring

theorem no_exactFiniteCanningsEwens :
    ¬ ∃ θ : ℝ, 0 < θ ∧
      (∑ p, equilibrium p * if samePair p then 1 else 0) = ewensOneBlockMass θ 2 ∧
      (∑ p, equilibrium p * if sameTriple p then 1 else 0) = ewensOneBlockMass θ 3 := by
  classical
  rintro ⟨θ, hθ, hp, ht⟩
  rw [equilibrium_pair_triple.1, ewensOneBlockMass_pair θ hθ] at hp
  rw [equilibrium_pair_triple.2, ewensOneBlockMass_triple θ hθ] at ht
  have hn : 1 + θ ≠ 0 := by positivity
  have he : θ = 3 := by
    field_simp at hp
    linarith
  norm_num [he] at ht

end Rhone.Coalescent.CanningsFiniteEwens
