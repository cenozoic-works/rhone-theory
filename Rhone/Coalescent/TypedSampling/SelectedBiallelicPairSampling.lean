/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.SelectedLabelSampling
public import Rhone.Coalescent.TypedSampling.TypedSamplingLocusSwap
public import Rhone.Coalescent.TypedSampling.BiallelicThreeSampleCriterion

/-! # One-site pair moments of the finite sampling recursion -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset TwoLocusGenealogy TypedAncestralChain

variable {n : ℕ}

private theorem wf_A_singleton (S : Finset (Fin n)) (hS : S.Nonempty) :
    WF ({(S, ∅)} : Finset (Lin n)) := by
  constructor
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact Or.inl hS
  · simp
  · simp

theorem qProbBiallelicMass_left_pair_moment {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) {i j : Fin n} (hij : i ≠ j) :
    twoSiteMoment (qProbBiallelicMass a b ρ) {i,j} ∅ = (1 + a)⁻¹ := by
  classical
  let π : Fin 2 → ℝ := fun _ => 1 / 2
  let sig (u : Option (Fin 2)) : ℝ := u.elim 0 alleleSign
  let F (s : TSt n 2 2) := sig (s.2.1 i) * sig (s.2.1 j)
  have hπ : ∑ k, π k = 1 := by norm_num [π, Fin.sum_univ_two]
  have h : Adm a b ρ π π := ⟨ha.le, hb.le, hρ, fun _ => by norm_num [π],
    fun _ => by norm_num [π], hπ, hπ⟩
  obtain ⟨U, h0, hcen, hQ⟩ := weighted_qProb_eq_restricted_terminal h ha hb
    ({i,j} : Finset (Fin n)) ∅ F
  let p : Lin n := ({i}, ∅)
  let q : Lin n := ({j}, ∅)
  let r : Lin n := ({i,j}, ∅)
  let I : Fin n → Option (Fin 2) := fun _ => none
  have hne : p ≠ q := by
    intro he
    exact hij (by simpa [p, q] using congrArg Prod.fst he)
  have hπs : ∑ k, π k * alleleSign k = 0 := by norm_num [π, Fin.sum_univ_two, alleleSign]
  have hπss : ∑ k, π k * (alleleSign k * alleleSign k) = 1 := by
    norm_num [π, Fin.sum_univ_two, alleleSign]
  have hone (S : Finset (Fin n)) (hS : S.Nonempty)
      (τ υ : Fin n → Option (Fin 2)) :
      U ({(S, ∅)}, τ, υ) = ∑ k, π k * F (∅, setT τ S k, υ) := by
    let s : TSt n 2 2 := ({(S, ∅)}, τ, υ)
    have hh := hcen s (wf_A_singleton S hS)
    have hstep : stepT a b ρ π π (fun t => U t - U s) s =
        a * ∑ k, π k * (U (∅, setT τ S k, υ) - U s) := by
      simp [s, stepT, carA, carB, carC, mutAL, Finset.filter_singleton, hS]
    rw [hstep, mul_eq_zero] at hh
    have hz := hh.resolve_left ha.ne'
    have hterm (k : Fin 2) := h0 (∅, setT τ S k, υ) rfl
    simp only [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  have hi : i ∈ ({i,j} : Finset (Fin n)) := by simp
  have hj : j ∈ ({i,j} : Finset (Fin n)) := by simp
  have hr : U ({r}, I, I) = 1 := by
    rw [hone {i,j} ⟨i,hi⟩ I I]
    simpa [r, F, sig, setT_of_mem hi, setT_of_mem hj] using hπss
  have hp (z : Fin 2) : U ({p}, setT I {j} z, I) = 0 := by
    rw [hone {i} (Finset.singleton_nonempty _) (setT I {j} z) I]
    have he : (∑ k, π k * F (∅, setT (setT I {j} z) {i} k, I)) =
        (∑ k, π k * alleleSign k) * alleleSign z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp [F, sig, setT, hij.symm, mul_assoc]
    rw [he, hπs, zero_mul]
  have hq (z : Fin 2) : U ({q}, setT I {i} z, I) = 0 := by
    rw [hone {j} (Finset.singleton_nonempty _) (setT I {i} z) I]
    have he : (∑ k, π k * F (∅, setT (setT I {i} z) {j} k, I)) =
        alleleSign z * (∑ k, π k * alleleSign k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [F, sig, setT, hij]
      ring
    rw [he, hπs, mul_zero]
  have hs : restrictTypedState {i,j} ∅ (initT n 2 2) = ({p,q}, I, I) := by
    have hset : restrictState {i,j} ∅ (fullState n) = {p,q} := by
      ext v
      simp only [mem_restrictState, mem_fullState, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, -, ⟨k,rfl⟩, rfl⟩
        by_cases hk : k ∈ ({i,j} : Finset (Fin n))
        · rcases Finset.mem_insert.mp hk with rfl | hjk
          · exact Or.inl (by simp [p, restrictLin, Finset.singleton_inter_of_mem hi])
          · obtain rfl := Finset.mem_singleton.mp hjk
            exact Or.inr (by simp [q, restrictLin, Finset.singleton_inter_of_mem hj])
        · exact False.elim (hv (by simp [restrictLin, Finset.singleton_inter_of_notMem hk]))
      · rintro (rfl | rfl)
        · exact ⟨by simp [p], ({i}, {i}), ⟨i,rfl⟩,
            by simp [p, restrictLin, Finset.singleton_inter_of_mem hi]⟩
        · exact ⟨by simp [q], ({j}, {j}), ⟨j,rfl⟩,
            by simp [q, restrictLin, Finset.singleton_inter_of_mem hj]⟩
    have hI (S : Finset (Fin n)) : restrictAssignment S (noneT n 2) = I := by
      funext k
      by_cases hk : k ∈ S <;> simp [restrictAssignment, hk, noneT, I]
    simp [restrictTypedState, initT, hset, hI]
  have hw : WF ({p,q} : Finset (Lin n)) := by
    have he : restrictState {i,j} ∅ (fullState n) = {p,q} := congrArg Prod.fst hs
    rw [← he]
    exact fullState_wf.restrictState {i,j} ∅
  let s : TSt n 2 2 := ({p,q}, I, I)
  have hzero := hcen s hw
  have hcoal : coalL ({p,q} : Finset (Lin n)) p q = {r} := by
    simp [coalL, p, q, r, hne]
  have hcoal' := hcoal
  rw [coalL_comm _ p q] at hcoal'
  have hstep : stepT a b ρ π π (fun t => U t - U s) s =
      (1 - U s) + (1 - U s) + a * ((0 - U s) + (0 - U s)) := by
    have hA : carA ({p,q} : Finset (Lin n)) = {p,q} := by
      ext k
      simp only [mem_carA, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl) <;> simp [p, q]
    have hB : carB ({p,q} : Finset (Lin n)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hm, hn⟩ := mem_carB.mp hk
      rcases Finset.mem_insert.mp hm with rfl | hm
      · simp [p] at hn
      · obtain rfl := Finset.mem_singleton.mp hm
        simp [q] at hn
    have hC : carC ({p,q} : Finset (Lin n)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hm, _, hb⟩ := mem_carC.mp hk
      exact Finset.notMem_empty k (hB ▸ mem_carB.mpr ⟨hm,hb⟩)
    have hEp : ({p,q} : Finset (Lin n)).erase p = {q} := by
      simp [hne]
    have hEq : ({p,q} : Finset (Lin n)).erase q = {p} := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, hp | hq⟩
        · exact hp
        · exact False.elim (hn hq)
      · rintro rfl
        exact ⟨hne, Or.inl rfl⟩
    have hmP (z : Fin 2) :
        U (mutAL ({p,q} : Finset (Lin n)) p, setT I p.1 z, I) = 0 := by
      simpa only [mutAL, show p.2 = ∅ from rfl, ite_true, hEp] using hq z
    have hmQ (z : Fin 2) :
        U (mutAL ({p,q} : Finset (Lin n)) q, setT I q.1 z, I) = 0 := by
      simpa only [mutAL, show q.2 = ∅ from rfl, ite_true, hEq] using hp z
    simp only [stepT, s, hA, hB, hC, Finset.sum_empty, mul_zero, add_zero, Finset.sum_insert
      (show p ∉ ({q} : Finset (Lin n)) by simpa using hne), Finset.sum_singleton,
      hEp, hEq, hcoal, hcoal', hr, hmP, hmQ, ← Finset.sum_mul, hπ, one_mul]
  have hu : U s = (1 + a)⁻¹ := by
    rw [hstep] at hzero
    rw [← one_div]
    apply (eq_div_iff (show (1 + a : ℝ) ≠ 0 by positivity)).mpr
    nlinarith only [hzero]
  rw [hs] at hQ
  unfold twoSiteMoment qProbBiallelicMass
  rw [← hu, ← hQ]
  apply Finset.sum_congr rfl
  intro w _
  simp [F, sig, restrictTypedState, restrictAssignment, hi, hj, π,
    subsetSign, Finset.prod_insert, hij, mul_comm]

theorem qProbBiallelicMass_right_pair_moment {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) {i j : Fin n} (hij : i ≠ j) :
    twoSiteMoment (qProbBiallelicMass a b ρ) ∅ {i,j} = (1 + b)⁻¹ := by
  rw [← qProbBiallelicMass_left_pair_moment hb ha hρ hij]
  unfold twoSiteMoment
  refine Fintype.sum_equiv (Equiv.prodComm (Fin n → Fin 2) (Fin n → Fin 2)) _ _ ?_
  intro w
  simp only [Equiv.prodComm_apply, Prod.swap, subsetSign, Finset.prod_empty, one_mul, mul_one,
    qProbBiallelicMass, qProb_cSample_swap ha hb hρ w.1 w.2]

end Rhone.Coalescent.BiallelicObservation
