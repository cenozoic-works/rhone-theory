/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalMass
public import Rhone.MarkovChain.SamplingLaws.PoissonKernelPairLaw

/-! # Finite-activity transitions and a neutral observable on physical SLFV profiles -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.MarkovChain
open Rhone.Probability
open scoped NNReal ENNReal

namespace Rhone.Probability.SpatialLambda

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

noncomputable def physicalProcess : DiscreteProcess (PhysicalProfile μ) where
  step := physicalStep μ ν
  isMarkov := inferInstance

noncomputable def physicalTransition (r t : ℝ≥0) : Kernel (PhysicalProfile μ) (PhysicalProfile μ) :=
  poissonizedKernel (physicalStep μ ν) (r * t)

instance physicalTransition_isMarkov (r t : ℝ≥0) : IsMarkovKernel (physicalTransition μ ν r t) := by
  unfold physicalTransition
  infer_instance

omit [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
@[simp] theorem physicalTransition_zero (r : ℝ≥0) : physicalTransition μ ν r 0 = Kernel.id := by
  simp [physicalTransition]

theorem physicalTransition_add (r s t : ℝ≥0) :
    physicalTransition μ ν r (s + t) =
      physicalTransition μ ν r t ∘ₖ physicalTransition μ ν r s := by
  simpa only [physicalTransition, mul_add] using
    poissonizedKernel_add (physicalStep μ ν) (r * s) (r * t)

private theorem lintegral_power_trueMass (p : PhysicalProfile μ) (n : ℕ) :
    (∫⁻ q, physicalTrueMass μ q ∂(physicalStep μ ν ^ n) p) = physicalTrueMass μ p := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (∫⁻ q, physicalTrueMass μ q ∂Kernel.id p) = _
    rw [Kernel.id_apply, lintegral_dirac' _ (measurable_physicalTrueMass μ)]
  | succ n ih =>
    rw [pow_succ']
    change (∫⁻ q, physicalTrueMass μ q ∂(physicalStep μ ν ∘ₖ (physicalStep μ ν ^ n)) p) = _
    rw [Kernel.lintegral_comp _ _ _ (measurable_physicalTrueMass μ)]
    simpa only [lintegral_physicalStep_trueMass] using ih

theorem lintegral_physicalTransition_trueMass (p : PhysicalProfile μ) (r t : ℝ≥0) :
    (∫⁻ q, physicalTrueMass μ q ∂physicalTransition μ ν r t p) = physicalTrueMass μ p := by
  rw [physicalTransition, poissonizedKernel_apply, Measure.lintegral_bind (Kernel.aemeasurable _)
    (measurable_physicalTrueMass μ).aemeasurable]
  change (∫⁻ n, ∫⁻ q, physicalTrueMass μ q ∂(physicalStep μ ν ^ n) p
    ∂poissonMeasure (r * t)) = _
  simp only [lintegral_power_trueMass, lintegral_const, measure_univ, mul_one]

theorem integral_physicalStep_trueMass (p : PhysicalProfile μ) :
    (∫ q, (physicalTrueMass μ q).toReal ∂physicalStep μ ν p) = (physicalTrueMass μ p).toReal := by
  rw [integral_toReal (measurable_physicalTrueMass μ).aemeasurable, lintegral_physicalStep_trueMass]
  exact Eventually.of_forall fun q ↦ lt_of_le_of_lt (physicalTrueMass_le μ q) (measure_lt_top μ _)

set_option maxHeartbeats 600000 in
theorem physicalEventIndex_mass_condExp (p : PhysicalProfile μ) (n : ℕ) :
    ((physicalProcess μ ν).pathLaw p)[fun ω ↦ (physicalTrueMass μ (ω (n + 1))).toReal |
        Filtration.piLE n] =ᵐ[(physicalProcess μ ν).pathLaw p]
      fun ω ↦ (physicalTrueMass μ (ω n)).toReal := by
  have hm := (measurable_physicalTrueMass μ).ennreal_toReal
  have hbound (q : PhysicalProfile μ) : |(physicalTrueMass μ q).toReal| ≤ (μ Set.univ).toReal := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (physicalTrueMass_le μ q)
  have h := (physicalProcess μ ν).condExp_eval_succ p n hm hbound
  apply h.trans
  filter_upwards with ω
  exact integral_physicalStep_trueMass μ ν (ω n)

noncomputable def physicalTimedLaw (p : PhysicalProfile μ) (r : ℝ≥0) :
    Measure ((ℕ → PhysicalProfile μ) × (ℕ → ℝ)) :=
  ((physicalProcess μ ν).pathLaw p).prod (exponentialClock r)

noncomputable def physicalAtTime (t : ℝ≥0) (q : (ℕ → PhysicalProfile μ) × (ℕ → ℝ)) :
    PhysicalProfile μ :=
  q.1 (exponentialArrivalCount t q.2)

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
theorem measurable_physicalAtTime (t : ℝ≥0) : Measurable (physicalAtTime μ t) := by
  have he : Measurable (fun z : (ℕ → PhysicalProfile μ) × ℕ ↦ z.1 z.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  exact he.comp (measurable_fst.prodMk ((measurable_exponentialArrivalCount _).comp measurable_snd))

theorem physicalTimedLaw_map_pair (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r)
    (s t : ℝ≥0) :
    (physicalTimedLaw μ ν p r).map (fun q ↦ (physicalAtTime μ s q, physicalAtTime μ (s + t) q)) =
      (physicalTransition μ ν r s p) ⊗ₘ physicalTransition μ ν r t :=
  (physicalProcess μ ν).map_exponential_time_pair p hr s t

theorem physicalTimedLaw_mass_pair (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r)
    (s t : ℝ≥0) {f : PhysicalProfile μ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f (physicalAtTime μ s q) * physicalTrueMass μ (physicalAtTime μ (s + t) q)
      ∂physicalTimedLaw μ ν p r) =
      ∫⁻ y, f y * physicalTrueMass μ y ∂physicalTransition μ ν r s p := by
  have hobs : Measurable (fun z : PhysicalProfile μ × PhysicalProfile μ ↦
      f z.1 * physicalTrueMass μ z.2) :=
    (hf.comp measurable_fst).mul ((measurable_physicalTrueMass μ).comp measurable_snd)
  have hpair := (measurable_physicalAtTime μ s).prodMk (measurable_physicalAtTime μ (s + t))
  rw [← lintegral_map hobs hpair, physicalTimedLaw_map_pair μ ν p hr,
    Measure.lintegral_compProd hobs]
  apply lintegral_congr
  intro y
  change (∫⁻ b, f y * physicalTrueMass μ b ∂physicalTransition μ ν r t y) = _
  rw [lintegral_const_mul _ (measurable_physicalTrueMass μ), lintegral_physicalTransition_trueMass]

theorem physicalTimedLaw_mass_sameMean (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r)
    (s t : ℝ≥0) {f : PhysicalProfile μ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f (physicalAtTime μ s q) * physicalTrueMass μ (physicalAtTime μ (s + t) q)
        ∂physicalTimedLaw μ ν p r) =
      ∫⁻ q, f (physicalAtTime μ s q) * physicalTrueMass μ (physicalAtTime μ s q)
        ∂physicalTimedLaw μ ν p r := by
  rw [physicalTimedLaw_mass_pair μ ν p hr s t hf]
  simpa only [add_zero] using (physicalTimedLaw_mass_pair μ ν p hr s 0 hf).symm

private theorem eventIndex_mass_setIntegral_add (p : PhysicalProfile μ) (n k : ℕ)
    {B : Set (ℕ → PhysicalProfile μ)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ PhysicalProfile μ) n] B) :
    (∫ ω in B, (physicalTrueMass μ (ω (n + k))).toReal ∂(physicalProcess μ ν).pathLaw p) =
      ∫ ω in B, (physicalTrueMass μ (ω n)).toReal ∂(physicalProcess μ ν).pathLaw p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := (measurable_physicalTrueMass μ).ennreal_toReal
    have hbound (q : PhysicalProfile μ) : |(physicalTrueMass μ q).toReal| ≤ (μ Set.univ).toReal := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (physicalTrueMass_le μ q)
    have hBk : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ PhysicalProfile μ) (n + k)] B :=
      Filtration.piLE.mono (Nat.le_add_right n k) B hB
    rw [Nat.add_succ, (physicalProcess μ ν).setIntegral_eval_succ p (n + k) hm hbound hBk]
    simp_rw [show (physicalProcess μ ν).step = physicalStep μ ν from rfl,
      integral_physicalStep_trueMass μ ν]
    exact ih

def physicalCylinder (g : List (ℝ≥0 × Set (PhysicalProfile μ))) :
    Set ((ℕ → PhysicalProfile μ) × (ℕ → ℝ)) :=
  {q | ∀ a ∈ g, physicalAtTime μ a.1 q ∈ a.2}

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure μ] [IsOpenPosMeasure μ] [IsProbabilityMeasure ν] in
theorem measurableSet_physicalCylinder (g : List (ℝ≥0 × Set (PhysicalProfile μ)))
    (hg : ∀ a ∈ g, MeasurableSet a.2) : MeasurableSet (physicalCylinder μ g) := by
  rw [show physicalCylinder μ g = ⋂ a : {a // a ∈ g}, physicalAtTime μ a.1.1 ⁻¹' a.1.2 by
    ext q
    simp [physicalCylinder]]
  exact MeasurableSet.iInter (fun a ↦ (measurable_physicalAtTime μ a.1.1) (hg _ a.2))

set_option maxHeartbeats 600000 in
theorem physicalTimedLaw_mass_cylinder (p : PhysicalProfile μ) {r : ℝ≥0} (hr : 0 < r)
    (s t : ℝ≥0) (g : List (ℝ≥0 × Set (PhysicalProfile μ)))
    (hg : ∀ a ∈ g, MeasurableSet a.2) (hbefore : ∀ a ∈ g, a.1 ≤ s) :
    (∫ q in physicalCylinder μ g, (physicalTrueMass μ (physicalAtTime μ (s + t) q)).toReal
        ∂physicalTimedLaw μ ν p r) =
      ∫ q in physicalCylinder μ g, (physicalTrueMass μ (physicalAtTime μ s q)).toReal
        ∂physicalTimedLaw μ ν p r := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let H := (physicalProcess μ ν).pathLaw p
  let C := physicalCylinder μ g
  have hC : MeasurableSet C := measurableSet_physicalCylinder μ g hg
  let f (u : ℝ≥0) := fun q ↦ (physicalTrueMass μ (physicalAtTime μ u q)).toReal
  have hint (u : ℝ≥0) : Integrable (C.indicator (f u)) (H.prod (exponentialClock r)) := by
    have hmeas : Measurable (f u) :=
      (measurable_physicalTrueMass μ).ennreal_toReal.comp (measurable_physicalAtTime μ u)
    apply Integrable.of_bound (hmeas.indicator hC).aestronglyMeasurable (μ Set.univ).toReal
    filter_upwards with q
    by_cases hq : q ∈ C
    · rw [Set.indicator_of_mem hq, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (physicalTrueMass_le μ _)
    · rw [Set.indicator_of_notMem hq, norm_zero]
      exact ENNReal.toReal_nonneg
  change (∫ q in C, f (s + t) q ∂H.prod (exponentialClock r)) =
    ∫ q in C, f s q ∂H.prod (exponentialClock r)
  rw [← integral_indicator hC, ← integral_indicator hC, integral_prod_symm _ (hint _),
    integral_prod_symm _ (hint _)]
  apply integral_congr_ae
  filter_upwards [ae_exponentialClock_nonneg (r : ℝ), exponentialArrivalCount_ae_all_brackets hr]
    with w hw hbrackets
  let n := exponentialArrivalCount s w
  let m := exponentialArrivalCount (s + t : ℝ≥0) w
  have hmono := exponentialArrivalCount_monotone_of_brackets w hw hbrackets
  have hnm : n ≤ m := hmono (le_add_right le_rfl)
  let B : Set (ℕ → PhysicalProfile μ) := (fun ω ↦ (ω, w)) ⁻¹' C
  have hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ PhysicalProfile μ) n] B := by
    rw [show B = ⋂ a : {a // a ∈ g}, (fun ω ↦ ω (exponentialArrivalCount a.1.1 w)) ⁻¹' a.1.2 by
      ext ω
      simp [B, C, physicalCylinder, physicalAtTime]]
    apply MeasurableSet.iInter
    intro a
    have ha := DiscreteProcess.measurable_eval_piLE
      (S := PhysicalProfile μ) (exponentialArrivalCount a.1.1 w)
    exact (ha.mono (Filtration.piLE.mono (hmono (hbefore _ a.2))) le_rfl) (hg _ a.2)
  have he (u : ℝ≥0) : (fun ω ↦ C.indicator (f u) (ω, w)) =
      B.indicator (fun ω ↦ (physicalTrueMass μ (ω (exponentialArrivalCount u w))).toReal) := by
    funext ω
    by_cases h : (ω, w) ∈ C <;> simp [Set.indicator, B, f, physicalAtTime, h]
  rw [he, he, integral_indicator (Filtration.piLE.le _ B hB), integral_indicator (Filtration.piLE.le _ B hB)]
  have h := eventIndex_mass_setIntegral_add μ ν p n (m - n) hB
  rwa [Nat.add_sub_of_le hnm] at h

end Rhone.Probability.SpatialLambda
