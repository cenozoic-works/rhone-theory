/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.WrightFisherMomentDuality
public import Rhone.Coalescent.WrightFisherMoran.WrightFisherIndependentParents
public import Rhone.Coalescent.MohleSagitov.Shape
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The first two single-pair exits of a finite Wright–Fisher quartet -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory Rhone.MarkovChain MohleSagitov
open scoped ENNReal

private theorem parentAtom {N : ℕ} {I : Type*} [Fintype I] (hN : 0 < N)
    (f : I → Fin N) :
    (Measure.pi (fun _ : I => TwoTypeCapture.uniformParent N hN)).real {f} =
      (1 / (N : ℝ)) ^ Fintype.card I := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp [TwoTypeCapture.uniformParent_singleton, one_div]

theorem wfAncestralMatrix_entry_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 0 < N) {π σ : Finpartition (univ : Finset α)}
    (hπ : π.parts.card ≤ N) (hπσ : π ≤ σ) :
    (wfModel N).ancestralMatrix α π σ =
      (N.descFactorial σ.parts.card : ℝ) / (N : ℝ) ^ π.parts.card := by
  classical
  rw [wfModel_ancestralMatrix_independentParents hN π σ hπ]
  let I := {B // B ∈ π.parts}
  let F : Finset (I → Fin N) := univ.filter fun f =>
    kerPartition (fun a => f (blockOf π a)) = σ
  have hF : (F : Set (I → Fin N)) = {f | kerPartition (fun a => f (blockOf π a)) = σ} := by
    ext f
    simp [F]
  have hcounts : F.card = N.descFactorial σ.parts.card := by
    let g := refinementBlockMap hπσ
    have hpred (f : I → Fin N) :
        kerPartition (fun a => f (blockOf π a)) = σ ↔
          ∀ i j, f i = f j ↔ g i = g j := by
      let G := {C // C ∈ σ.parts}
      have hk : kerPartition (fun a => g (blockOf π a)) = σ :=
        kerPartition_refinementBlockMap hπσ (Function.Embedding.refl G)
      constructor
      · intro hf B C
        obtain ⟨a, _, ha⟩ := exists_blockOf_eq B
        obtain ⟨b, _, hb⟩ := exists_blockOf_eq C
        have hm := congrArg (fun P : Finpartition (univ : Finset α) => b ∈ P.part a)
          (hf.trans hk.symm)
        simpa only [mem_part_kerPartition, ha, hb, eq_iff_iff] using hm
      · intro hf
        rw [← hk]
        apply finpartition_eq_of_mem_part_iff
        intro a b
        simpa only [mem_part_kerPartition] using hf (blockOf π a) (blockOf π b)
    have hcard := card_parentMaps_sameKernel g (refinementBlockMap_surjective hπσ) (ι := Fin N)
    simp only [F, hpred]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe]
  rw [← hF, ← sum_measureReal_singleton F]
  simp only [parentAtom hN, sum_const, nsmul_eq_mul, Fintype.card_coe, hcounts, div_eq_mul_inv,
    one_mul, inv_pow]

noncomputable def holdThenTransitionMass {S : Type*} [Fintype S] (K : FinChain S) (i j : S) : ℝ :=
  ∑' t : ℕ, K.P i i ^ t * K.P i j

theorem holdThenTransitionMass_eq {S : Type*} [Fintype S] (K : FinChain S) (i j : S)
    (hi : K.P i i < 1) :
    holdThenTransitionMass K i j = K.P i j / (1 - K.P i i) := by
  rw [holdThenTransitionMass, tsum_mul_right, tsum_geometric_of_lt_one (K.nonneg i i) hi]
  ring

noncomputable def wfQuartetQualifyingMass (N : ℕ) (hN : 4 ≤ N) : ℝ :=
  let K := wfAncestralChain N
  let four : Fin (N + 1) := ⟨4, by omega⟩
  let three : Fin (N + 1) := ⟨3, by omega⟩
  let two : Fin (N + 1) := ⟨2, by omega⟩
  holdThenTransitionMass K four three * holdThenTransitionMass K three two

private theorem diag_lt_one_of_pos {S : Type*} [Fintype S] (K : FinChain S)
    {i j : S} (hij : i ≠ j) (hpos : 0 < K.P i j) : K.P i i < 1 := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg
    (by simp : ({i, j} : Finset S) ⊆ univ) (fun s _ _ => K.nonneg i s)
  rw [sum_pair hij, K.row_sum] at h
  linarith

theorem wfQuartetQualifyingMass_eq (N : ℕ) (hN : 4 ≤ N) :
    wfQuartetQualifyingMass N hN =
      (6 * (N.descFactorial 3 : ℝ) / ((N : ℝ)^4 - N.descFactorial 4)) *
      (3 * (N.descFactorial 2 : ℝ) / ((N : ℝ)^3 - N.descFactorial 3)) := by
  let K := wfAncestralChain N
  let i : Fin (N + 1) := ⟨4, by omega⟩
  let j : Fin (N + 1) := ⟨3, by omega⟩
  let k : Fin (N + 1) := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hjk : j ≠ k := by simp [j, k]
  have d2 : (0 : ℝ) < N.descFactorial 2 := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2 ≤ N)
  have d3 : (0 : ℝ) < N.descFactorial 3 := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 3 ≤ N)
  have npos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h43 : K.P i j = 6 * (N.descFactorial 3 : ℝ) / (N : ℝ)^4 := by
    change ((Nat.stirlingSecond 4 3 : ℕ) : ℝ) * _ / _ = _
    norm_num [Nat.stirlingSecond]
  have h32 : K.P j k = 3 * (N.descFactorial 2 : ℝ) / (N : ℝ)^3 := by
    change ((Nat.stirlingSecond 3 2 : ℕ) : ℝ) * _ / _ = _
    norm_num [Nat.stirlingSecond]
  have h44 : K.P i i = (N.descFactorial 4 : ℝ) / (N : ℝ)^4 := by
    change ((Nat.stirlingSecond 4 4 : ℕ) : ℝ) * (N.descFactorial 4 : ℝ) / (N : ℝ)^4 = _
    simp only [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
  have h33 : K.P j j = (N.descFactorial 3 : ℝ) / (N : ℝ)^3 := by
    change ((Nat.stirlingSecond 3 3 : ℕ) : ℝ) * (N.descFactorial 3 : ℝ) / (N : ℝ)^3 = _
    simp only [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
  have hi := diag_lt_one_of_pos K hij (by rw [h43]; positivity)
  have hj := diag_lt_one_of_pos K hjk (by rw [h32]; positivity)
  change holdThenTransitionMass K i j * holdThenTransitionMass K j k = _
  rw [holdThenTransitionMass_eq K i j hi, holdThenTransitionMass_eq K j k hj, h43, h32, h44, h33]
  have hi' : (N.descFactorial 4 : ℝ) < (N : ℝ)^4 :=
    (div_lt_one (by positivity)).mp (h44 ▸ hi)
  have hj' : (N.descFactorial 3 : ℝ) < (N : ℝ)^3 :=
    (div_lt_one (by positivity)).mp (h33 ▸ hj)
  field_simp

theorem wfQuartetQualifyingMass_closed_form (N : ℕ) (hN : 4 ≤ N) :
    wfQuartetQualifyingMass N hN =
      (6 * ((N : ℝ)-1) * ((N : ℝ)-2) / (6*(N : ℝ)^2-11*(N : ℝ)+6)) *
      (3 * ((N : ℝ)-1) / (3*(N : ℝ)-2)) := by
  rw [wfQuartetQualifyingMass_eq]
  have hn0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) < N := by exact_mod_cast (show 3 < N by omega)
  have hf : (N.descFactorial 4 : ℝ) = (N : ℝ) * (N-1) * (N-2) * (N-3) := by
    rw [show 4 = 3+1 by decide, Nat.descFactorial_succ, Nat.cast_mul,
      CanningsModel.cast_descFactorial_three, Nat.cast_sub (by omega : 3 ≤ N)]
    push_cast
    ring
  rw [hf, CanningsModel.cast_descFactorial_three, Nat.cast_descFactorial_two]
  have h2 : (N : ℝ)^3 - N * (N-1) * (N-2) = N * (3*N-2) := by ring
  have h3 : (N : ℝ)^4 - N * (N-1) * (N-2) * (N-3) =
      N * (6 * N^2 - 11*N + 6) := by ring
  rw [h2, h3]
  have h2pos : (0 : ℝ) < 3*N-2 := by linarith
  have h3pos : (0 : ℝ) < 6*(N : ℝ)^2-11*N+6 := by
    have h : (0 : ℝ) < 6*N-11 := by linarith
    nlinarith [mul_pos hn0 h]
  field_simp

theorem wfQuartetQualifyingMass_pos (N : ℕ) (hN : 4 ≤ N) :
    0 < wfQuartetQualifyingMass N hN := by
  rw [wfQuartetQualifyingMass_closed_form]
  have hn3 : (3 : ℝ) < N := by exact_mod_cast (show 3 < N by omega)
  have hn0 : (0 : ℝ) < N := by linarith
  have h : (0 : ℝ) < 6*N-11 := by linarith
  have : (0 : ℝ) < 6*(N : ℝ)^2-11*N+6 := by nlinarith [mul_pos hn0 h]
  have : (0 : ℝ) < 3*N-2 := by linarith
  have : (0 : ℝ) < N-1 := by linarith
  have : (0 : ℝ) < N-2 := by linarith
  positivity

theorem wfQuartetQualifyingMass_four :
    wfQuartetQualifyingMass 4 (by decide) = 81 / 145 := by
  rw [wfQuartetQualifyingMass_eq]
  norm_num [Nat.descFactorial]

theorem wfThreeBlockFirstExit_targetMass {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 3 ≤ N) {π σ : Finpartition (univ : Finset α)}
    (hπ : π.parts.card = 3) (hσ : σ.parts.card = 2) (hπσ : π ≤ σ) :
    (∑' t : ℕ, ((wfModel N).ancestralMatrix α π π)^t *
      (wfModel N).ancestralMatrix α π σ) =
    holdThenTransitionMass (wfAncestralChain N) ⟨3, by omega⟩ ⟨2, by omega⟩ / 3 := by
  have hpos : 0 < N := by omega
  have hcard : π.parts.card ≤ N := by omega
  rw [wfAncestralMatrix_entry_of_le hpos hcard hπσ,
    wfAncestralMatrix_entry_of_le hpos hcard le_rfl, hπ, hσ, holdThenTransitionMass]
  have h3 : (Nat.stirlingSecond 3 3 : ℝ) = 1 := by rw [Nat.stirlingSecond_self, Nat.cast_one]
  have h2 : (Nat.stirlingSecond 3 2 : ℝ) = 3 := by norm_num [Nat.stirlingSecond]
  simp only [wfAncestralChain_apply, h3, h2, one_mul]
  rw [← tsum_div_const]
  apply tsum_congr
  intro t
  ring

theorem wfQuartetDesignated_given_qualifying {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 4 ≤ N) {π σ : Finpartition (univ : Finset α)}
    (hπ : π.parts.card = 3) (hσ : σ.parts.card = 2) (hπσ : π ≤ σ) :
    (holdThenTransitionMass (wfAncestralChain N) ⟨4, by omega⟩ ⟨3, by omega⟩ *
      (∑' t : ℕ, ((wfModel N).ancestralMatrix α π π)^t *
        (wfModel N).ancestralMatrix α π σ)) /
      wfQuartetQualifyingMass N hN = 1 / 3 := by
  rw [wfThreeBlockFirstExit_targetMass N (by omega) hπ hσ hπσ]
  rw [← mul_div_assoc]
  change (wfQuartetQualifyingMass N hN / 3) / wfQuartetQualifyingMass N hN = 1 / 3
  field_simp [(wfQuartetQualifyingMass_pos N hN).ne']

def wfQuartetAfterFirstPair : Finpartition (univ : Finset (Fin 4)) :=
  kerPartition (![0, 0, 1, 2] : Fin 4 → Fin 3)

def wfQuartetBalancedCoarsening : Finpartition (univ : Finset (Fin 4)) :=
  kerPartition (![0, 0, 1, 1] : Fin 4 → Fin 2)

noncomputable def wfQuartetBalancedMass (N : ℕ) (hN : 4 ≤ N) : ℝ :=
  holdThenTransitionMass (wfAncestralChain N) ⟨4, by omega⟩ ⟨3, by omega⟩ *
    (∑' t : ℕ, ((wfModel N).ancestralMatrix (Fin 4) wfQuartetAfterFirstPair
      wfQuartetAfterFirstPair)^t *
      (wfModel N).ancestralMatrix (Fin 4) wfQuartetAfterFirstPair wfQuartetBalancedCoarsening)

private theorem wfQuartetAfterFirstPair_le_balanced :
    wfQuartetAfterFirstPair ≤ wfQuartetBalancedCoarsening := by
  intro B hB
  obtain ⟨a, ha⟩ := wfQuartetAfterFirstPair.nonempty_of_mem_parts hB
  refine ⟨wfQuartetBalancedCoarsening.part a,
    wfQuartetBalancedCoarsening.part_mem.2 (mem_univ a), ?_⟩
  intro b hb
  have hab : b ∈ wfQuartetAfterFirstPair.part a := by
    rw [wfQuartetAfterFirstPair.part_eq_of_mem hB ha]
    exact hb
  rw [wfQuartetAfterFirstPair, mem_part_kerPartition] at hab
  rw [wfQuartetBalancedCoarsening, mem_part_kerPartition]
  revert hab
  fin_cases a <;> fin_cases b <;> decide

theorem wfQuartetBalanced_given_qualifying (N : ℕ) (hN : 4 ≤ N) :
    wfQuartetBalancedMass N hN / wfQuartetQualifyingMass N hN = 1 / 3 := by
  exact wfQuartetDesignated_given_qualifying N hN (by decide) (by decide)
    wfQuartetAfterFirstPair_le_balanced

theorem wfQuartetBalancedMass_four :
    wfQuartetBalancedMass 4 (by decide) = 27 / 145 := by
  have h := wfQuartetBalanced_given_qualifying 4 (by decide)
  rw [wfQuartetQualifyingMass_four] at h
  linarith

end Rhone.Coalescent
