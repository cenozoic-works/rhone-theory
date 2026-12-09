/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExponentialGridMarkov
public import Rhone.MarkovChain.JumpProcesses.BoundedPathMartingale

/-! # Markov and martingale laws of actual exponential-clock paths -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Rhone.Probability
open scoped NNReal ENNReal

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

private theorem kernelPathPast_comap (s : ℝ≥0) :
    kernelPathPast (S := S) s =
      (inferInstance : MeasurableSpace ({u : ℝ≥0 // u ≤ s} → S)).comap
        (fun ω : ℝ≥0 → S ↦ fun u : {u : ℝ≥0 // u ≤ s} ↦ ω u.1) := by
  simp only [kernelPathPast, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

theorem DiscreteProcess.isProbabilityMeasure_exponentialClockPathLaw (P : DiscreteProcess S)
    (x : S) {r : ℝ≥0} (hr : 0 < r) : IsProbabilityMeasure (P.exponentialClockPathLaw x r) := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  exact (Measure.isProbabilityMeasure_map_iff measurable_exponentialClockPath.aemeasurable).mpr
    inferInstance

set_option maxHeartbeats 800000 in
theorem DiscreteProcess.exponentialClockPathLaw_transition (P : DiscreteProcess S) (x : S)
    {r : ℝ≥0} (hr : 0 < r) (s t : ℝ≥0) {B : Set (ℝ≥0 → S)}
    (hB : MeasurableSet[kernelPathPast s] B) :
    ((P.exponentialClockPathLaw x r).restrict B).map (fun ω ↦ ω (s+t)) =
      poissonizedKernel P.step (r*t) ∘ₘ ((P.exponentialClockPathLaw x r).restrict B).map
        (fun ω ↦ ω s) := by
  let L := P.exponentialClockPathLaw x r
  let _ : IsProbabilityMeasure L := P.isProbabilityMeasure_exponentialClockPathLaw x hr
  let R := fun ω : ℝ≥0 → S ↦ fun u : {u : ℝ≥0 // u ≤ s} ↦ ω u.1
  have hR : Measurable R := Measurable.of_eval (fun u ↦ measurable_pi_apply u.1)
  have hBm := kernelPathPast_le (S := S) s B hB
  have hBC : ∃ C : Set ({u : ℝ≥0 // u ≤ s} → S), MeasurableSet C ∧ R ⁻¹' C = B := by
    rw [kernelPathPast_comap] at hB
    exact hB
  ext A hA
  let F := (fun ω : ℝ≥0 → S ↦ ω (s+t)) ⁻¹' A
  let g := fun ω : ℝ≥0 → S ↦ poissonizedKernel P.step (r*t) (ω s) A
  have hF : MeasurableSet F := (measurable_pi_apply _) hA
  have hg : Measurable g := (Kernel.measurable_coe _ hA).comp (measurable_pi_apply s)
  let L₁ := (L.restrict F).map R
  let L₂ := (L.withDensity g).map R
  let _ : IsFiniteMeasure (L.withDensity g) := by
    apply isFiniteMeasure_withDensity
    have hle : (∫⁻ ω, g ω ∂L) ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂L := lintegral_mono fun _ ↦ prob_le_one
    exact ne_of_lt (hle.trans_lt (by simp))
  have hboxes (I : Finset {u : ℝ≥0 // u ≤ s}) (D : {u : ℝ≥0 // u ≤ s} → Set S)
      (hD : ∀ u, MeasurableSet (D u)) :
      L₁ ((I : Set {u : ℝ≥0 // u ≤ s}).pi D) = L₂ ((I : Set {u : ℝ≥0 // u ≤ s}).pi D) := by
    classical
    let I' := I.image Subtype.val
    let D' (i : ℝ≥0) := if hi : i ≤ s then D ⟨i, hi⟩ else Set.univ
    have hI' (i : ℝ≥0) (hi : i ∈ I') : i ≤ s := by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      exact u.2
    have hD' (i : ℝ≥0) (hi : i ∈ I') : MeasurableSet (D' i) := by
      simpa only [D', dite_eq_left (hI' i hi)] using hD ⟨i,hI' i hi⟩
    have hbox : MeasurableSet ((I : Set {u : ℝ≥0 // u ≤ s}).pi D) :=
      MeasurableSet.pi I.countable_toSet (fun i _ ↦ hD i)
    have he : R ⁻¹' ((I : Set {u : ℝ≥0 // u ≤ s}).pi D) = (I' : Set ℝ≥0).pi D' := by
      ext ω
      constructor
      · intro h i hi
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        simpa only [D', dite_eq_left u.2] using h u hu
      · intro h u hu
        have hm : u.1 ∈ I' := Finset.mem_image.mpr ⟨u, hu, rfl⟩
        simpa only [D', dite_eq_left u.2] using h u.1 hm
    dsimp only [L₁, L₂]
    rw [Measure.map_apply hR hbox, Measure.map_apply hR hbox,
      Measure.restrict_apply (hR hbox), withDensity_apply _ (hR hbox), he, Set.inter_comm]
    exact P.exponentialClockPathLaw_transition_box x hr s t I' D' hI' hD' hA
  have huniv : L₁ Set.univ = L₂ Set.univ := by
    simpa using hboxes ∅ (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
  have hmeasure : L₁ = L₂ := by
    ext C hC
    refine MeasurableSpace.induction_on_inter generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp))
      (by simp) ?_ ?_ ?_ C hC
    · rintro _ ⟨I, D, hD, rfl⟩
      exact hboxes I D (fun u ↦ hD u (Set.mem_univ _))
    · intro V hV h
      rw [measure_compl hV (measure_ne_top _ _), measure_compl hV (measure_ne_top _ _), h, huniv]
    · intro v hd hv h
      simp_rw [measure_iUnion hd hv, h]
  obtain ⟨C, hC, rfl⟩ := hBC
  have h := congrArg (fun m : Measure ({u : ℝ≥0 // u ≤ s} → S) ↦ m C) hmeasure
  dsimp only [L₁, L₂] at h
  rw [Measure.map_apply hR hC, Measure.map_apply hR hC,
    Measure.restrict_apply (hR hC), withDensity_apply _ (hR hC), Set.inter_comm] at h
  change ((L.restrict (R ⁻¹' C)).map (fun ω ↦ ω (s+t))) A = _
  rw [Measure.map_apply (measurable_pi_apply _) hA, Measure.restrict_apply hF,
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact h.trans (lintegral_map ((Kernel.measurable_coe _ hA)) (measurable_pi_apply s)).symm

theorem boundedTestedMartingale_of_poissonized_transition (K : Kernel S S) [IsMarkovKernel K]
    (L : Measure (ℝ≥0 → S)) [IsProbabilityMeasure L]
    (H : ∀ (s t : ℝ≥0) (B : Set (ℝ≥0 → S)), MeasurableSet[kernelPathPast s] B →
      (L.restrict B).map (fun ω ↦ ω (s + t)) =
        poissonizedKernel K t ∘ₘ (L.restrict B).map (fun ω ↦ ω s)) :
    BoundedTestedMartingale K L := by
  intro s t B hB f hf hC
  let m := (L.restrict B).map (fun ω ↦ ω s)
  let _ : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure ((L.restrict B).map _))
  have he (u : ℝ≥0) : (L.restrict B).map (fun ω ↦ ω (s + u)) =
      poissonizedKernel K u ∘ₘ m := H s u B hB
  have hi (u : ℝ≥0) (g : S → ℝ) (hg : Measurable g) :
      (∫ ω in B, g (ω (s + u)) ∂L) = ∫ y, g y ∂(poissonizedKernel K u ∘ₘ m) := by
    rw [← he, integral_map (measurable_pi_apply _).aemeasurable hg.aestronglyMeasurable]
  have h := boundedForwardEquation_poissonized K m f hf hC 0 t
  simp only [zero_add] at h
  have hf₀ := hi 0 f hf
  simp only [add_zero] at hf₀
  rw [hi t f hf, hf₀]
  simp_rw [hi _ _ (measurable_unitJumpDrift K hf)]
  exact h

end Rhone.MarkovChain
