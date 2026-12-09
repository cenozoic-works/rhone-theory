/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.FluctuatingSizeHeterozygosity

/-!
# Wright–Fisher heterozygosity decay as the constant schedule of sizes

Source: wright1931, pp. 97–159; ewens2004, secs. 3.2, 3.7. -/

@[expose] public section
namespace Rhone.MarkovChain

open Finset

/-- Source: wright1931, pp. 97–159; ewens2004, sec. 3.2. -/
theorem wf_expectIter_het_of_constant_schedule (N t : ℕ) (i : Fin (N + 1)) :
    (wf N).expectIter t (fun j => het N j) i = (1 - 1 / (N : ℝ)) ^ t * het N i := by
  rw [← wfVarExpect_const]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : (fun j : Fin (0 + 1) => het 0 (j : ℕ)) =
        fun j : Fin (0 + 1) => (0 : ℝ) * het 0 (j : ℕ) := by
      funext j
      simp [het]
    rw [h0, wfVarExpect_const_mul]
    simp [het]
  · rw [wfVarExpect_het (fun _ => N) t (fun _ _ => hN) i, prod_const, card_range]

end Rhone.MarkovChain
