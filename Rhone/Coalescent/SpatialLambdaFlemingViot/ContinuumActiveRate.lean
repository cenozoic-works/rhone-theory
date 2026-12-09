/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumDuality

/-!
# Finite affected-event intensity for finite spatial samples

Source: barton_etheridge_veber2010_spatial, 2.4, Remark 2.6. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]

noncomputable def activeHitProbability (e : EventSpec X) (s : AncestorState L X) : ℝ :=
  1 - activeMarkMass e s ∅

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem activeHitProbability_eq_sum (e : EventSpec X) (s : AncestorState L X) :
    activeHitProbability e s = ∑ A ∈ (Finset.univ : Finset (Finset L)).erase ∅, activeMarkMass e s A := by
  have h := Finset.sum_erase_add (f := activeMarkMass e s) Finset.univ
    (Finset.mem_univ (∅ : Finset L))
  rw [activeMarkMass_sum] at h
  unfold activeHitProbability
  linarith

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem activeHitProbability_nonneg (e : EventSpec X) (s : AncestorState L X) :
    0 ≤ activeHitProbability e s := by
  rw [activeHitProbability_eq_sum]
  exact Finset.sum_nonneg fun A _ ↦ activeMarkMass_nonneg e s A

theorem measurable_activeHitProbability :
    Measurable (fun q : AncestorState L X × EventSpec X ↦ activeHitProbability q.2 q.1) := by
  unfold activeHitProbability
  apply measurable_const.sub
  have hm : Measurable (fun q : AncestorState L X × EventSpec X ↦
      ((q.2, q.1), (∅ : Finset L))) :=
    (measurable_snd.prodMk measurable_fst).prodMk measurable_const
  exact (measurable_activeMarkMass (X := X) (L := L)).comp hm

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype L] in
theorem activeHitProbability_le_sum (e : EventSpec X) (s : AncestorState L X) :
    activeHitProbability e s ≤ ∑ i ∈ s.1, hit e (s.2 i) := by
  simp only [activeHitProbability, activeMarkMass, Finset.empty_subset, ite_true,
    Finset.prod_empty, Finset.sdiff_empty, one_mul]
  induction s.1 using Finset.induction_on with
  | empty => simp
  | @insert i S hi hS =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hm := hit_mem e (s.2 i)
    have hprod : ∏ j ∈ S, (1 - hit e (s.2 j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hit_mem e (s.2 j)).2)
        (fun j _ ↦ sub_le_self _ (hit_mem e (s.2 j)).1)
    have hmul := mul_le_mul_of_nonneg_left hprod hm.1
    nlinarith only [hS, hmul]

omit [Fintype L] in
theorem integrated_activeHitProbability_le (ν : Measure (EventSpec X))
    (s : AncestorState L X) :
    (∫⁻ e, ENNReal.ofReal (activeHitProbability e s) ∂ν) ≤
      ∑ i ∈ s.1, ∫⁻ e, ENNReal.ofReal (hit e (s.2 i)) ∂ν := by
  calc
    _ ≤ ∫⁻ e, ∑ i ∈ s.1, ENNReal.ofReal (hit e (s.2 i)) ∂ν := by
      apply lintegral_mono
      intro e
      refine (ENNReal.ofReal_le_ofReal (activeHitProbability_le_sum e s)).trans_eq ?_
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hit_mem e (s.2 i)).1
    _ = _ := lintegral_finsetSum s.1 fun i _ ↦
      (measurable_hit_comp measurable_id measurable_const).ennreal_ofReal

noncomputable def affectedEventKernel (ν : Measure (EventSpec X)) [SigmaFinite ν] :
    Kernel (AncestorState L X) (EventSpec X) :=
  (Kernel.const _ ν).withDensity (fun s e ↦ ENNReal.ofReal (activeHitProbability e s))

theorem affectedEventKernel_apply_univ (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (s : AncestorState L X) :
    affectedEventKernel ν s Set.univ = ∫⁻ e, ENNReal.ofReal (activeHitProbability e s) ∂ν := by
  rw [affectedEventKernel, Kernel.withDensity_apply _ measurable_activeHitProbability.ennreal_ofReal,
    Kernel.const_apply, withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.Measure.restrict_univ]

theorem affectedEventKernel_rate_le (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (R : ℝ≥0∞) (hR : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (s : AncestorState L X) :
    affectedEventKernel ν s Set.univ ≤ s.1.card * R := by
  rw [affectedEventKernel_apply_univ]
  refine (integrated_activeHitProbability_le ν s).trans ?_
  simpa using Finset.sum_le_sum (s := s.1) (fun i _ ↦ hR (s.2 i))

theorem isFiniteKernel_affectedEventKernel (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R) :
    IsFiniteKernel (affectedEventKernel (L := L) ν) := by
  refine ⟨⟨(Fintype.card L : ℝ≥0∞) * R, ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hR, ?_⟩⟩
  intro s
  exact (affectedEventKernel_rate_le ν R hhit s).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s.1) (zero_le : 0 ≤ R))

end Rhone.Probability.SpatialLambda
