/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumActiveRate

/-! # Ancestral transition intensity for a finite spatial sample -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]

noncomputable def affectedMarkWeight (q : EventSpec X × AncestorState L X)
    (A : Finset L) : ℝ :=
  if A = ∅ then 0 else activeMarkMass q.1 q.2 A

private theorem measurable_affectedMarkWeight :
    Measurable (Function.uncurry (affectedMarkWeight (X := X) (L := L))) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
  exact measurable_activeMarkMass

private instance affectedMarkWeight_isSFinite :
    IsSFiniteKernel (finiteOutcomeKernel (affectedMarkWeight (X := X) (L := L))) := by
  unfold finiteOutcomeKernel
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)

variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]

noncomputable def eventAncestorRate :
    Kernel (EventSpec X × AncestorState L X) (AncestorState L X) :=
  (Kernel.id.prod (((parentKernel μ).comap Prod.fst measurable_fst).prod
    (finiteOutcomeKernel affectedMarkWeight))).map
    (fun q ↦ ancestorNext q.1.2 q.2.1 q.2.2)

noncomputable def affectedAncestorKernel (ν : Measure (EventSpec X)) :
    Kernel (AncestorState L X) (AncestorState L X) :=
  eventAncestorRate μ ∘ₖ ((Kernel.const (AncestorState L X) ν).prod Kernel.id)

theorem lintegral_affectedAncestorKernel (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (s : AncestorState L X) {f : AncestorState L X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂affectedAncestorKernel μ ν s) =
      ∫⁻ e, ∫⁻ z, ∑ A ∈ (Finset.univ : Finset (Finset L)).erase ∅,
        ENNReal.ofReal (activeMarkMass e s A) * f (ancestorNext s z A)
        ∂parentKernel μ e ∂ν := by
  have hmap : Measurable (fun q : (EventSpec X × AncestorState L X) × (X × Finset L) ↦
      ancestorNext q.1.2 q.2.1 q.2.2) :=
    measurable_ancestorNext.comp (measurable_fst.snd.prodMk measurable_snd)
  rw [affectedAncestorKernel, Kernel.lintegral_comp _ _ _ hf,
    Kernel.lintegral_prod_id hf.lintegral_kernel _ _, Kernel.const_apply]
  apply lintegral_congr
  intro e
  have hmp : Measurable (fun q : (EventSpec X × AncestorState L X) × (X × Finset L) ↦
      f (ancestorNext q.1.2 q.2.1 q.2.2)) := hf.comp hmap
  rw [eventAncestorRate, Kernel.lintegral_map _ hmap _ hf,
    Kernel.lintegral_id_prod hmp _ _]
  have hm : Measurable fun q : X × Finset L ↦ f (ancestorNext s q.1 q.2) :=
    hf.comp (measurable_ancestorNext.comp measurable_prodMk_left)
  rw [Kernel.lintegral_prod _ _ _ hm, Kernel.comap_apply]
  apply lintegral_congr
  intro z
  have hfz : Measurable (fun A : Finset L ↦ f (ancestorNext s z A)) :=
    hm.comp measurable_prodMk_left
  rw [finiteOutcomeKernel, Kernel.lintegral_withDensity _
    measurable_affectedMarkWeight.ennreal_ofReal _ hfz,
    Kernel.const_apply, lintegral_count, tsum_fintype]
  rw [← Finset.sum_erase_add (f := fun A : Finset L ↦
    ENNReal.ofReal (affectedMarkWeight (e, s) A) * f (ancestorNext s z A)) Finset.univ (Finset.mem_univ (∅ : Finset L))]
  simp only [affectedMarkWeight, ite_true, ENNReal.ofReal_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro A hA
  rw [ite_eq_right (Finset.mem_erase.mp hA).1]

theorem affectedAncestorKernel_apply_univ (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (s : AncestorState L X) :
    affectedAncestorKernel μ ν s Set.univ = affectedEventKernel ν s Set.univ := by
  rw [← lintegral_one, lintegral_affectedAncestorKernel μ ν s measurable_const,
    affectedEventKernel_apply_univ]
  apply lintegral_congr
  intro e
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ activeMarkMass_nonneg e s A),
    ← activeHitProbability_eq_sum]
  simp

theorem isFiniteKernel_affectedAncestorKernel (ν : Measure (EventSpec X)) [SigmaFinite ν]
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R) :
    IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) := by
  obtain ⟨C, hC, hbound⟩ :=
    (isFiniteKernel_affectedEventKernel (L := L) ν R hR hhit).exists_univ_le
  exact ⟨⟨C, hC, fun s ↦ (affectedAncestorKernel_apply_univ μ ν s).trans_le (hbound s)⟩⟩

end Rhone.Probability.SpatialLambda
