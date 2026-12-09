/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.SelectedLabelMarginal
public import Rhone.Coalescent.TypedSampling.SelectedLabelCounts
public import Rhone.Coalescent.TypedSampling.SmcPrimeTwoProbeRecursion
public import Rhone.Coalescent.TypedSampling.BiallelicThreeSampleCriterion

/-! # Joint moments for two selected pairs in the finite sampling recursion -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset TwoLocusGenealogy TypedAncestralChain SmcPrime IntervalCounts
  Rhone.MarkovChain.ClosedForms Rhone.LinearAlgebra.Recursion

variable {n : ℕ}

private abbrev AllelePair := Fin 2 × Fin 2

private abbrev Pattern (n : ℕ) := (Fin n → Fin 2) × (Fin n → Fin 2)

private def pairSign (p : AllelePair) : ℝ := alleleSign p.1 * alleleSign p.2

private def observedPairs (i j k l : Fin n) (w : Pattern n) : AllelePair × AllelePair :=
  ((w.1 i,w.1 j),(w.2 k,w.2 l))

private theorem pair_register (i j : Fin n) (hij : i ≠ j) (s : Fin n → Fin 2) :
    (fun u => ∑ x ∈ ({i,j} : Finset (Fin n)), if s x = u then 1 else 0) =
      incf (incf (fun _ => 0) (s i)) (s j) := by
  funext u
  rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
  rw [incf_eq_add, incf_eq_add]
  simp [eV, eq_comm, add_comm]

private theorem selected_joint_atom {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (v : AllelePair × AllelePair) :
    (∑ w : Pattern n, (if observedPairs i j k l w = v then 1 else 0) *
      qProbBiallelicMass a b ρ w) =
    pimPairWeight (fun _ => 1/2) (1 + a)⁻¹ v.1.1 v.1.2 *
      pimPairWeight (fun _ => 1/2) (1 + b)⁻¹ v.2.1 v.2.2 +
      kappa a b ρ (({i,j} : Finset (Fin n)) ∩ {k,l}).card *
        (Uval (fun _ => 1/2) v.1.1 v.1.2 * Uval (fun _ => 1/2) v.2.1 v.2.2) := by
  classical
  let π : Fin 2 → ℝ := fun _ => 1/2
  let A : Finset (Fin n) := {i,j}
  let B : Finset (Fin n) := {k,l}
  let σ := fun x : Fin n => if x = i then v.1.1 else v.1.2
  let τ := fun x : Fin n => if x = k then v.2.1 else v.2.2
  let ξ := cfg σ τ (restrictState A B (fullState n))
  have hsum : ∑ u, π u = 1 := by norm_num [π, Fin.sum_univ_two]
  have h : Adm a b ρ π π :=
    ⟨ha.le, hb.le, hρ, fun _ => by norm_num [π], fun _ => by norm_num [π], hsum, hsum⟩
  have hcond (w : Pattern n) :
      observedPairs i j k l w = v ↔ (∀ x ∈ A, w.1 x = σ x) ∧ (∀ x ∈ B, w.2 x = τ x) := by
    rcases v with ⟨⟨u,v⟩, ⟨x,y⟩⟩
    simp [observedPairs, A, B, σ, τ, Ne.symm hij, Ne.symm hkl, Prod.mk.injEq]
  simp only [hcond, qProbBiallelicMass]
  change (∑ w : Pattern n, (if (∀ x ∈ A, w.1 x = σ x) ∧ (∀ x ∈ B, w.2 x = τ x)
    then 1 else 0) * qProb a b ρ π π (cSample w.1 w.2)) = _
  rw [sum_qProb_restrict_pattern_eq_cfg h ha hb A B σ τ]
  change qProb a b ρ π π ξ = _
  obtain ⟨hnA,hnB,ht⟩ := cfg_restrictState_full_sizes σ τ A B
  change ξ.nA = A.card at hnA
  change ξ.nB = B.card at hnB
  change ξ.t = (A ∩ B).card at ht
  have hA : A.card = 2 := by simp [A, hij, Finset.card_insert_of_notMem]
  have hB : B.card = 2 := by simp [B, hkl, Finset.card_insert_of_notMem]
  have hmA : ξ.mA = incf (incf (fun _ => 0) v.1.1) v.1.2 := by
    have hf : ξ.mA = (fun u => ∑ x ∈ A, if σ x = u then 1 else 0) :=
      funext (cfg_restrictState_full_mA σ τ A B)
    rw [hf, pair_register i j hij σ]
    simp [σ, Ne.symm hij]
  have hmB : ξ.mB = incf (incf (fun _ => 0) v.2.1) v.2.2 := by
    have hf : ξ.mB = (fun u => ∑ x ∈ B, if τ x = u then 1 else 0) :=
      funext (cfg_restrictState_full_mB σ τ A B)
    rw [hf, pair_register k l hkl τ]
    simp [τ, Ne.symm hkl]
  rw [qProb_twoObservedEach_eq_pairWeights ha hb hρ h.piA h.piB hsum hsum ξ
    v.1.1 v.1.2 v.2.1 v.2.2 (hnA.trans hA) (hnB.trans hB) hmA hmB, ht]

theorem qProbBiallelicMass_joint_pair_moment {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    twoSiteMoment (qProbBiallelicMass a b ρ) {i,j} {k,l} =
      (1 + a)⁻¹ * (1 + b)⁻¹ + kappa a b ρ (({i,j} : Finset (Fin n)) ∩ {k,l}).card := by
  classical
  let p := observedPairs i j k l
  let f (v : AllelePair × AllelePair) := pairSign v.1 * pairSign v.2
  have hL : twoSiteMoment (qProbBiallelicMass a b ρ) {i,j} {k,l} =
      ∑ w, qProbBiallelicMass a b ρ w * f (p w) := by
    unfold twoSiteMoment
    exact Finset.sum_congr rfl (fun w _ => by
      simp [subsetSign, Finset.prod_insert, hij, hkl, f, p, observedPairs, pairSign])
  rw [hL]
  have hsum :
      (∑ w, qProbBiallelicMass a b ρ w * f (p w)) =
      ∑ v, (∑ w : Pattern n, (if p w = v then 1 else 0) * qProbBiallelicMass a b ρ w) * f v := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (p w)]
    · simp
    · intro v _ hv
      exact ite_eq_right (Ne.symm hv)
    · simp
  rw [hsum]
  dsimp only [p]
  simp_rw [selected_joint_atom ha hb hρ hij hkl]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, f, pairSign, alleleSign, pimPairWeight, Uval]
  ring

end Rhone.Coalescent.BiallelicObservation
