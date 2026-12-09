/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.IdentityByDescent.CanningsPartialReplacementIbd

/-! # Haploid inbreeding under partial Wright–Fisher replacement -/

@[expose] public section

namespace Rhone.MarkovChain.GlobalPartialReplacement

open EffectiveSize

variable {M B : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- Source: etheridge2009_orsay, 1, Definition 1.8, pp. 7–8. -/
theorem wf_haploid_partial_replacement_founder_ibd (hM : 2 ≤ M) (hB : B ≤ M)
    (g : Fin M → A) (t : ℕ) :
    let C := physicalFounderChain (by omega : 0 < M) hB
    let c := EffectiveSpectrum.prC M B
    C.expectN t (distinctCopyIbd M) g = 1 - (1 - c) ^ t * (1 - distinctCopyIbd M g) := by
  intro C c
  have step : C.expect (distinctCopyIbd M) =
      (fun _ => c) + (1 - c) • distinctCopyIbd (A := A) M := by
    funext x
    exact physicalFounderChain_expect_ibd hM hB x
  induction t with
  | zero => simp
  | succ t ih =>
    rw [C.expectN_succ', step, C.expectN_add_fun, C.expectN_const, C.expectN_smul]
    change c + (1 - c) * C.expectN t (distinctCopyIbd M) g = _
    rw [ih, pow_succ]
    ring

/-- Source: etheridge2009_orsay, 1, Definition 1.8, pp. 7–8. -/
theorem wf_haploid_partial_replacement_inbreeding_size
    (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    let m := model (by omega : 0 < M) hB.2
    m.pairCoalProb = (B : ℝ) * (2 * M - B - 1) / ((M : ℝ) ^ 2 * (M - 1)) ∧
      1 / m.pairCoalProb = (M : ℝ) ^ 2 * (M - 1) / (B * (2 * M - B - 1)) ∧
      (model (by omega : 0 < M) (le_refl M)).pairCoalProb = 1 / (M : ℝ) ∧
      (model (by omega : 0 < M) (show 1 ≤ M by omega)).pairCoalProb = 2 / (M : ℝ) ^ 2 := by
  intro m
  exact ⟨pair_clock hM hB.2, partialReplacement_inbreeding_clock hM hB,
    partialReplacement_pairClock_endpoints hM⟩

end Rhone.MarkovChain.GlobalPartialReplacement
