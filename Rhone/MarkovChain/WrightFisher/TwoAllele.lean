/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisherMultialleleSubset

/-!
# The haploid Wright–Fisher chain as the two-allele multinomial chain

Source: ewens2004, secs. 3.2, 3.5. -/

@[expose] public section
namespace Rhone.MarkovChain

open Finset

/-- Source: ewens2004, secs. 3.2, 3.5. -/
theorem wf_eq_wfMultiallele_two (N : ℕ) (i j : Fin (N + 1)) (a b : AlleleCounts N 2)
    (ha : a.val 0 = i) (hb : b.val 0 = j) :
    wf N i j = wfMultiallele N 2 a b := by
  classical
  have hfirst : ∀ b' : AlleleCounts N 2, b'.val 0 = b.val 0 → b' = b := by
    intro b' h0
    have hs' := b'.sum
    have hs := b.sum
    rw [Fin.sum_univ_two] at hs' hs
    apply Subtype.ext
    funext l
    fin_cases l
    · exact h0
    · change b'.val 1 = b.val 1
      omega
  have hsub := wfMultiallele_subset_count N 2 a {0} j
  simp only [Finset.sum_singleton, ha] at hsub
  rw [wf_apply, wfRow, ← hsub, Finset.sum_eq_single b]
  · simp [hb]
  · intro b' _ hb'
    rw [ite_eq_right_iff]
    intro h
    exact absurd (hfirst b' (h.trans hb.symm)) hb'
  · intro h
    exact absurd (Finset.mem_univ b) h

end Rhone.MarkovChain
