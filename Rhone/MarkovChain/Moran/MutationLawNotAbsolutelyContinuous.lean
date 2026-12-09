/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.MoranMutationStationary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The invariant law of the Moran mutation chain has no Lebesgue density -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory
open scoped ENNReal

theorem moranMutationLaw_zero_pos {N : ℕ} {u : ℝ} (hN : 0 < N) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < moranMutationLaw N u 0 := by
  unfold moranMutationLaw
  have hpos : ∀ j : Fin (N + 1), 0 < moranMutationWeight N u j := fun j =>
    moran_mutation_weight_pos hN hu0 hu1 (by omega)
  have hsum : 0 < ∑ j : Fin (N + 1), moranMutationWeight N u j :=
    Finset.sum_pos (fun j _ => hpos j) ⟨0, Finset.mem_univ _⟩
  exact div_pos (hpos 0) hsum

/-- Source: durrett2008, sec. 1.2, eq. (1.1), p. 6; durrett2008, sec. 7.5, eq. (7.27)–(7.28), pp.
270–271. -/
theorem moranMutationLaw_not_withDensity {N : ℕ} {u : ℝ} (hN : 0 < N) (hu0 : 0 < u)
    (hu1 : u < 1) :
    ¬ ∃ f : ℝ → ℝ≥0∞,
      (∑ i : Fin (N + 1),
        ENNReal.ofReal (moranMutationLaw N u i) • Measure.dirac ((i : ℝ) / N)) =
        volume.withDensity f := by
  rintro ⟨f, hf⟩
  have h0 : (volume.withDensity f) {0} = 0 :=
    (withDensity_absolutelyContinuous volume f) (by simp)
  rw [← hf] at h0
  have hge : ENNReal.ofReal (moranMutationLaw N u 0) ≤
      (∑ i : Fin (N + 1),
        ENNReal.ofReal (moranMutationLaw N u i) • Measure.dirac ((i : ℝ) / N)) {0} := by
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin (N + 1) =>
      (ENNReal.ofReal (moranMutationLaw N u i) • Measure.dirac ((i : ℝ) / N)) {0})
      (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin (N + 1))))
    simp
  rw [h0] at hge
  have := ENNReal.ofReal_pos.mpr (moranMutationLaw_zero_pos hN hu0 hu1)
  exact absurd hge (not_le.mpr this)

end Rhone.MarkovChain
