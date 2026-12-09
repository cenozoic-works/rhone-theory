/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ARG.CalendarARGPairwise
public import Rhone.Statistics.Watterson

/-!
# Watterson bias in the marked two-epoch ARG

Source: griffiths_tavare1994, sec. 2; watterson1975, p. 258, eq. (1.4a). -/

@[expose] public section

namespace Rhone.Statistics.CalendarARGWatterson
open MeasureTheory CalendarARGPairwise

noncomputable def segregatingMarkerCount (counts : MarkerBranches → ℕ) : ℝ :=
  Fintype.card (Site counts)

theorem site_segregates {counts : MarkerBranches → ℕ} (site : Site counts) :
    derivedAllele 0 site ≠ derivedAllele 1 site := by
  obtain ⟨⟨l,i⟩,j⟩ := site
  fin_cases i <;> simp [derivedAllele]

theorem segregatingMarkerCount_eq_pairwise (counts : MarkerBranches → ℕ) :
    segregatingMarkerCount counts = pairwiseDifferences counts := by
  simp [segregatingMarkerCount, pairwiseDifferences, Fintype.card_sigma, Nat.cast_sum]

noncomputable def estimator (counts : MarkerBranches → ℕ) : ℝ :=
  segregatingMarkerCount counts / (tajimaA1 2 : ℝ)

theorem estimator_eq_pairwise (counts : MarkerBranches → ℕ) :
    estimator counts = pairwiseDifferences counts := by
  rw [estimator, segregatingMarkerCount_eq_pairwise]
  norm_num [tajimaA1, harmonic]

theorem linked_calendar_watterson_bias :
    exampleProbe 0 ≠ exampleProbe 1 ∧
      (∫ z, estimator z.2 ∂calendarTwoMarkerLaw exampleProbe) < 1 := by
  simp_rw [estimator_eq_pairwise]
  exact distinct_marker_calendar_counterexample

end Rhone.Statistics.CalendarARGWatterson
