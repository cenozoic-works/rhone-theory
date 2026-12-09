/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocusWFDuality
public import Rhone.MarkovChain.WFAllocationLD

/-! # Two-site test functions and sampling matrix for the haploid Wright-Fisher chain -/

@[expose] public section

namespace Rhone.Coalescent.WFTwoLocusDual

open Finset Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
noncomputable def twoSiteHL {M : ℕ} (z : AlleleCounts M 4) : ℝ := (z.val 0 : ℝ)

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
noncomputable def twoSiteHS {M : ℕ} (z : AlleleCounts M 4) : ℝ :=
  ((M : ℝ) * (((z.val 0 : ℝ) + z.val 1) / M) * (((z.val 0 : ℝ) + z.val 2) / M) - z.val 0) /
    ((M : ℝ) - 1)

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
noncomputable def twoSiteH {M : ℕ} : Fin 2 → AlleleCounts M 4 → ℝ := ![twoSiteHL, twoSiteHS]

/-- Source: durrett2008, sec. 8.2, Lemma 8.1, Thm 8.6, pp. 322–323. -/
noncomputable def twoSiteT (M : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - r + r / M, r * (1 - 1 / (M : ℝ)); 1 / (M : ℝ), 1 - 1 / (M : ℝ)]

theorem samplingKernel_first_moment (M : ℕ) (g : Rhone.Dynamics.Gametes ℝ)
    (hv : ∑ i, Rhone.Dynamics.TwoLocusSelection.vector g i = 1) :
    ∑ b : AlleleCounts M 4, samplingKernel M g b * ((b.val 0 : ℕ) : ℝ) =
      M * Rhone.Dynamics.TwoLocusSelection.vector g 0 := by
  classical
  set v := Rhone.Dynamics.TwoLocusSelection.vector g with hvdef
  have h1 : ∑ b : AlleleCounts M 4, samplingKernel M g b * ((b.val 0 : ℕ) : ℝ) =
      samplingExpectation M g (fun b => ((b.val 0 : ℕ) : ℝ)) := rfl
  rw [h1, sampling_expectation_allocation]
  have h2 : ∀ ω : Fin M → Fin 4, allocationWeight M g ω *
      (((wfAlleleAllocationCounts M 4 ω).val 0 : ℕ) : ℝ) =
      ∑ t : Fin M, (∏ s, v (ω s)) * (if ω t = 0 then 1 else 0) := by
    intro ω
    simp only [allocationWeight, wfAlleleAllocationCounts, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ t : Fin M,
      ∑ ω : Fin M → Fin 4, (∏ s, v (ω s)) * (if ω t = 0 then 1 else 0) = v 0 := by
    intro t
    have h4 : ∀ ω : Fin M → Fin 4, (∏ s, v (ω s)) * (if ω t = 0 then 1 else 0) =
        ∏ s, (if s = t then (if ω s = 0 then v (ω s) else 0) else v (ω s)) := by
      intro ω
      rw [← Finset.mul_prod_erase univ _ (mem_univ t), ← Finset.mul_prod_erase univ _ (mem_univ t)]
      have : ∏ s ∈ univ.erase t, (if s = t then (if ω s = 0 then v (ω s) else 0) else v (ω s)) =
          ∏ s ∈ univ.erase t, v (ω s) :=
        Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
      rw [this]
      by_cases h : ω t = 0 <;> simp [h]
    simp_rw [h4]
    rw [← Fintype.prod_sum (fun (s : Fin M) (i : Fin 4) =>
      if s = t then (if i = 0 then v i else 0) else v i)]
    rw [← Finset.mul_prod_erase univ _ (mem_univ t)]
    have : ∏ s ∈ univ.erase t,
        ∑ i : Fin 4, (if s = t then (if i = 0 then v i else 0) else v i) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      simp [Finset.ne_of_mem_erase hs, hv]
    rw [this]
    simp
  simp_rw [h3]
  simp

/-- The allele-count state with one copy of each of the four gametes when `M = 4`. -/
def witnessZ : AlleleCounts 4 4 :=
  ⟨![1, 1, 1, 1], by simp [Finset.mem_piAntidiag, Fin.sum_univ_four]⟩

theorem witness_forced_vector :
    Rhone.Dynamics.TwoLocusSelection.vector
      (Rhone.MarkovChain.WFAllocationLD.forcedGametes (1 / 3) 0 (countGametes 4 witnessZ)) =
      fun _ => 1 / 4 := by
  funext j
  fin_cases j <;>
  simp [Rhone.MarkovChain.WFAllocationLD.forcedGametes,
    Rhone.MarkovChain.WFAllocationLD.independentMutation, countGametes, witnessZ,
    Rhone.Dynamics.TwoLocusSelection.vector, Rhone.Dynamics.TwoLocusSelection.fromVector,
    Rhone.Dynamics.Gametes.recombine, Rhone.Dynamics.Gametes.pA, Rhone.Dynamics.Gametes.pB,
    Rhone.Dynamics.Gametes.pA', Rhone.Dynamics.Gametes.pB',
    Rhone.Dynamics.MutationModels.pimTransition,
    Rhone.MarkovChain.WFAllocationLD.firstIndex, Rhone.MarkovChain.WFAllocationLD.secondIndex,
    Fin.sum_univ_four] <;> norm_num

end Rhone.Coalescent.WFTwoLocusDual
