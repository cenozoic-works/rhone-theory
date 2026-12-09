/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.DiffusionLineageCountDuality

/-! # Wright–Fisher and Kingman observation laws on a common deterministic clock -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Diffusion
open scoped NNReal

noncomputable def wfCalendarObservationLaw (R : ℝ≥0 →o ℝ≥0)
    (P : Measure C(ℝ≥0, ℝ)) : Measure (ℝ≥0 → ℝ) :=
  P.map (fun w t => w (R t))

private theorem measurable_wfCalendarObservation (R : ℝ≥0 →o ℝ≥0) :
    Measurable (fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) => w (R t)) :=
  Measurable.of_eval fun t => ContinuousMap.measurable_eval (R t)

/-- Source: berestycki2009, Thm. 2.7, eq. (34), pp. 50–51. -/
theorem wf_calendar_observation_moment_duality {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (R : ℝ≥0 →o ℝ≥0)
    (n : ℕ) (k : Fin (n + 1)) (t : ℝ≥0) :
    (∫ w : ℝ≥0 → ℝ, w t ^ (k : ℕ) ∂wfCalendarObservationLaw R P) =
      ∑ j : Fin (n + 1), (blockChain n).semigroup (R t) k j * x ^ (j : ℕ) := by
  rw [wfCalendarObservationLaw, integral_map (measurable_wfCalendarObservation R).aemeasurable
    ((measurable_pi_apply t).pow_const (k : ℕ)).aestronglyMeasurable]
  exact integral_pow_eq_blockChain_semigroup hP n k (R t)

private theorem measurable_calendarLineageCountAt (n : ℕ) (u : ℝ) :
    Measurable (lineageCountAt n u) := by
  classical
  have heq : coalescenceCount n u = fun p => ∑ i ∈ Finset.Ico 1 n,
      if (partitionChain (Fin n)).jumpTime p i ≤ u then (1 : ℕ) else 0 := by
    funext p
    exact (Finset.sum_boole (R := ℕ) (fun i => (partitionChain (Fin n)).jumpTime p i ≤ u)
      (Finset.Ico 1 n)).symm
  have hcount : Measurable (coalescenceCount n u) := by
    rw [heq]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_le (measurable_partition_jumpTime n i) measurable_const)
        measurable_const measurable_const
  have hsize : Measurable (fun p : Finpartition (Finset.univ : Finset (Fin n)) => p.parts.card) :=
    Measurable.of_discrete
  have hselect : Measurable (fun y : VariableSizePath n × ℕ => (y.1.1 y.2).parts.card) :=
    measurable_from_prod_countable_left fun j =>
      hsize.comp ((measurable_pi_apply j).comp measurable_fst)
  exact hselect.comp (measurable_id.prodMk hcount)

noncomputable def kingmanCalendarLineageLaw (R : ℝ≥0 →o ℝ≥0) (n : ℕ) :
    Measure (ℝ≥0 → ℕ) :=
  ((partitionChain (Fin n)).jumpHoldLaw ⊥).map (fun p t => lineageCountAt n (R t) p)

/-- Source: berestycki2009, Thm. 2.7, eq. (34), pp. 50–51. -/
theorem kingman_calendar_lineage_moment_duality {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (R : ℝ≥0 →o ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    (∫ w : ℝ≥0 → ℝ, w t ^ n ∂wfCalendarObservationLaw R P) =
      ∫ b : ℝ≥0 → ℕ, x ^ b t ∂kingmanCalendarLineageLaw R n := by
  have hK : Measurable (fun (p : VariableSizePath n) (s : ℝ≥0) => lineageCountAt n (R s) p) :=
    Measurable.of_eval fun s => measurable_calendarLineageCountAt n (R s)
  have hpow : Measurable (fun b : ℝ≥0 → ℕ => x ^ b t) :=
    (Measurable.of_discrete (f := fun k : ℕ => x ^ k)).comp (measurable_pi_apply t)
  rw [wfCalendarObservationLaw, integral_map (measurable_wfCalendarObservation R).aemeasurable
    ((measurable_pi_apply t).pow_const n).aestronglyMeasurable,
    kingmanCalendarLineageLaw, integral_map hK.aemeasurable hpow.aestronglyMeasurable]
  exact wf_lineageCount_duality hP n (R t)

end Rhone.Coalescent
