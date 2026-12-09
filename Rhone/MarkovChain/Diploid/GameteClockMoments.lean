/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.SamplingLaws.FiniteIIDCountCovariance
public import Rhone.MarkovChain.WFSamplingLDMoments

/-! # The finite four-gamete drift on the diploid Wright–Fisher census clock -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidGameteClock

open Finset Dynamics Dynamics.TwoLocusSelection WFAllocationLD

private theorem allocation_count_eq_drawCount (M : ℕ) (i : Fin 4) (ω : Fin M → Fin 4) :
    ((wfAlleleAllocationCounts M 4 ω).val i : ℝ) = drawCount i ω := by
  rw [wfAlleleAllocationCounts_apply, Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split <;> norm_num

private theorem gameteVector_sum (g : Gametes ℝ) : ∑ i, vector g i = g.total := by
  simp [vector, Gametes.total, Fin.sum_univ_succ, add_assoc]

/-- Expected count in the actual multinomial allocation row for an arbitrary gamete. -/
theorem samplingExpectedCount (M : ℕ) (g : Gametes ℝ) (hg : g.total = 1) (i : Fin 4) :
    samplingExpectation M g (fun b => (b.val i : ℝ)) = (M : ℝ) * vector g i := by
  rw [sampling_expectation_allocation]
  simp_rw [allocation_count_eq_drawCount]
  change iidExpect (vector g) (drawCount (I := Fin M) i) = _
  simpa only [Fintype.card_fin] using
    (iidExpect_drawCount (I := Fin M) (vector g) ((gameteVector_sum g).trans hg) i)

private theorem recombine_coordinate (r : ℝ) (g : Gametes ℝ) (hg : g.total = 1) (i : Fin 4) :
    vector (g.recombine r) i - vector g i = -sign i * r * g.D := by
  have hx : g.x22 = 1 - g.x11 - g.x12 - g.x21 := by
    unfold Gametes.total at hg
    linarith
  fin_cases i <;>
    norm_num [vector, sign, Gametes.recombine, Gametes.pA, Gametes.pA', Gametes.pB,
      Gametes.pB', Gametes.D, hx] <;> ring

/-- Source: durrett2008, sec. 8.2, Thm. 8.6, pp. 322–323.
The drift of each frequency on the gene-copy clock is exactly the one-generation
change in expected count, since the census is fixed at two copies per diploid. -/
theorem diploidScaledDrift (N : ℕ) (hN : 0 < N) (r : ℝ)
    (a : AlleleCounts (N * 2) 4) (i : Fin 4) :
    samplingExpectation (N * 2) ((countGametes (N * 2) a).recombine r)
      (fun b => (b.val i : ℝ)) - (a.val i : ℝ) =
      -sign i * ((N * 2 : ℕ) : ℝ) * r * (countGametes (N * 2) a).D := by
  let g := countGametes (N * 2) a
  have hM : 0 < N * 2 := by omega
  have hmr : ((N * 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hg := count_gametes_total (N * 2) hM a
  change samplingExpectation (N * 2) (g.recombine r) _ - _ = _
  have ha : (a.val i : ℝ) = ((N * 2 : ℕ) : ℝ) * vector g i := by
    have hv : vector g i = (a.val i : ℝ) / (N * 2 : ℕ) := by
      fin_cases i <;> rfl
    rw [hv]
    exact (mul_div_cancel₀ _ hmr).symm
  rw [samplingExpectedCount _ _ (Gametes.total_recombine r hg), ha, ← mul_sub_left_distrib,
    recombine_coordinate r g hg]
  ring

end Rhone.MarkovChain.DiploidGameteClock
