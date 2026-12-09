/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalProcess
public import Rhone.MarkovChain.SamplingLaws.PoissonKernelThinning
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Spatial event suppression gives the normalized restricted-intensity semigroup -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Rhone.MarkovChain
open scoped NNReal ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def physicalSuppressedEventStep (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    Kernel (PhysicalProfile μ × EventSpec X) (PhysicalProfile μ) := by
  classical
  exact Kernel.piecewise (measurable_snd hE) (physicalEventStep μ)
    (Kernel.deterministic Prod.fst measurable_fst)

instance physicalSuppressedEventStep_isMarkov (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    IsMarkovKernel (physicalSuppressedEventStep μ E hE) := by
  classical
  unfold physicalSuppressedEventStep
  infer_instance

noncomputable def physicalSuppressedStep (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    Kernel (PhysicalProfile μ) (PhysicalProfile μ) :=
  physicalSuppressedEventStep μ E hE ∘ₖ Kernel.id.prod (Kernel.const _ ν)

instance physicalSuppressedStep_isMarkov (E : Set (EventSpec X)) (hE : MeasurableSet E) :
    IsMarkovKernel (physicalSuppressedStep μ ν E hE) := by
  unfold physicalSuppressedStep
  infer_instance

omit [BorelSpace X] [IsFiniteMeasure μ] [IsOpenPosMeasure μ] in
private theorem eventStep_lintegral (K : Kernel (PhysicalProfile μ × EventSpec X) (PhysicalProfile μ))
    (p : PhysicalProfile μ) {A : Set (PhysicalProfile μ)} (hA : MeasurableSet A) :
    (K ∘ₖ Kernel.id.prod (Kernel.const _ ν)) p A = ∫⁻ e, K (p,e) A ∂ν := by
  rw [Kernel.comp_apply' _ _ _ hA,
    Kernel.lintegral_id_prod (Kernel.measurable_coe K hA) _ _, Kernel.const_apply]

noncomputable def retainedPhysicalEventMeasure (E : Set (EventSpec X)) : FiniteMeasure (EventSpec X) :=
  ⟨ν.restrict E, inferInstance⟩

omit [IsProbabilityMeasure ν] in
private theorem finiteMeasure_eq_mass_smul_normalize {A : Type*} [MeasurableSpace A] [Nonempty A]
    (Q : FiniteMeasure A) :
    (Q : Measure A) = (Q.mass : ℝ≥0∞) • (Q.normalize : Measure A) := by
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ENNReal.coe_mul, ← Q.self_eq_mass_mul_normalize, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

theorem physicalSuppressedStep_eq_held [Nonempty (EventSpec X)] (E : Set (EventSpec X))
    (hE : MeasurableSet E) :
    let Q := retainedPhysicalEventMeasure ν E
    physicalSuppressedStep μ ν E hE =
      heldJumpKernel (physicalStep μ (Q.normalize : Measure (EventSpec X))) Q.mass := by
  intro Q
  have hQ : (Q : Measure (EventSpec X)) = ν.restrict E := rfl
  have hm : (Q.mass : ℝ≥0∞) = ν E := by
    rw [FiniteMeasure.ennreal_mass, hQ, Measure.restrict_apply_univ]
  have hcompl : ν Eᶜ = ((1 - Q.mass : ℝ≥0) : ℝ≥0∞) := by
    rw [measure_compl hE (measure_ne_top ν E), measure_univ, ENNReal.coe_sub, hm, ENNReal.coe_one]
  classical
  ext p A hA
  rw [physicalSuppressedStep, eventStep_lintegral μ ν _ p hA, heldJumpKernel_apply,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    physicalStep, eventStep_lintegral μ _ _ p hA]
  have heq : (fun e ↦ physicalSuppressedEventStep μ E hE (p,e) A) =
      fun e ↦ E.indicator (fun e ↦ physicalEventStep μ (p,e) A) e +
        Eᶜ.indicator (fun _ ↦ Measure.dirac p A) e := by
    funext e
    by_cases he : e ∈ E <;>
      simp [physicalSuppressedEventStep, Kernel.piecewise_apply, Kernel.deterministic_apply, he]
  have hf : Measurable (fun e : EventSpec X ↦ physicalEventStep μ (p,e) A) :=
    (Kernel.measurable_coe (physicalEventStep μ) hA).comp measurable_prodMk_left
  rw [heq, lintegral_add_left (hf.indicator hE),
    lintegral_indicator hE, lintegral_indicator_const hE.compl,
    ← hQ, finiteMeasure_eq_mass_smul_normalize Q, lintegral_smul_measure, hcompl]
  rw [mul_comm (Measure.dirac p A), smul_eq_mul]

theorem physicalSuppressedStep_poissonized [Nonempty (EventSpec X)] (E : Set (EventSpec X))
    (hE : MeasurableSet E) (r t : ℝ≥0) :
    let Q := retainedPhysicalEventMeasure ν E
    poissonizedKernel (physicalSuppressedStep μ ν E hE) (r*t) =
      physicalTransition μ (Q.normalize : Measure (EventSpec X)) (r*Q.mass) t := by
  intro Q
  have hm : (Q.mass : ℝ≥0∞) = ν E := by
    rw [FiniteMeasure.ennreal_mass]
    exact Measure.restrict_apply_univ E
  have hmass : Q.mass ≤ 1 := by
    exact_mod_cast (hm.trans_le (prob_le_one (μ := ν) : ν E ≤ 1))
  rw [physicalSuppressedStep_eq_held μ ν E hE]
  obtain hQ | hQ := eq_or_ne Q.mass 0
  · rw [hQ, poissonizedKernel_heldJumpKernel_zero, mul_zero]
    simp [physicalTransition]
  · rw [poissonizedKernel_heldJumpKernel _ _ (pos_of_ne_zero hQ) hmass]
    simp only [physicalTransition]
    congr 1
    ring

end Rhone.Probability.SpatialLambda
