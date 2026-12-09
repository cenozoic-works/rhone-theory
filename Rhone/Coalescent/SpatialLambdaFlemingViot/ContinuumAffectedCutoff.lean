/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumEffectiveJump
public import Rhone.Coalescent.SpatialLambdaFlemingViot.PhysicalFiniteRegionalCompare

/-! # Exhaustion of finite-sample spatial ancestry rates -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.MarkovChain
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [SigmaFinite ν]

theorem iSup_lintegral_affectedAncestorKernel_restriction
    (s : AncestorState L X) {f : AncestorState L X → ℝ≥0∞} (hf : Measurable f) :
    (⨆ n : ℕ, ∫⁻ y, f y ∂affectedAncestorKernel μ
      (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X)) s) =
      ∫⁻ y, f y ∂affectedAncestorKernel μ ν s := by
  simp_rw [lintegral_affectedAncestorKernel μ _ s hf]
  change (⨆ n : ℕ, ∫⁻ e in spanningSets ν n, _ ∂ν) = _
  rw [← setLIntegral_iUnion_of_directed _ (monotone_spanningSets ν).directed_le,
    iUnion_spanningSets, Measure.restrict_univ]

theorem tendsto_affectedAncestorKernel_restriction
    (s : AncestorState L X) {A : Set (AncestorState L X)} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ affectedAncestorKernel μ
      (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X)) s A)
      atTop (𝓝 (affectedAncestorKernel μ ν s A)) := by
  let f : AncestorState L X → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := (measurable_const (a := (1 : ℝ≥0∞))).indicator hA
  have hsup := iSup_lintegral_affectedAncestorKernel_restriction μ ν s hf
  simp only [f, lintegral_indicator_one hA] at hsup
  rw [← hsup]
  apply tendsto_atTop_iSup
  intro n m hnm
  simp only []
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_affectedAncestorKernel μ _ s hf, lintegral_affectedAncestorKernel μ _ s hf]
  exact lintegral_mono' (Measure.restrict_mono (monotone_spanningSets ν hnm) le_rfl) le_rfl

theorem tendsto_uniformizedAffectedAncestorKernel_restriction
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (r : ℝ≥0) (hr : 0 < r) (s : AncestorState L X) {A : Set (AncestorState L X)} (hA : MeasurableSet A) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
      isFiniteKernel_affectedAncestorKernel μ ν R hR hhit
    letI (n : ℕ) : IsFiniteKernel (affectedAncestorKernel (L := L) μ
      (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) :=
      isFiniteKernel_affectedAncestorKernel μ _ R hR fun x ↦
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hhit x)
    Tendsto (fun n : ℕ ↦ uniformizedJumpKernel
      (affectedAncestorKernel μ (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) r s A)
      atTop (𝓝 (uniformizedJumpKernel (affectedAncestorKernel μ ν) r s A)) := by
  simp only [uniformizedJumpKernel_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hA' := tendsto_affectedAncestorKernel_restriction μ ν s hA
  have hU := tendsto_affectedAncestorKernel_restriction μ ν s MeasurableSet.univ
  have ha := ENNReal.Tendsto.const_mul hA' (a := (r : ℝ≥0∞)⁻¹)
  have hu := ENNReal.Tendsto.const_mul hU (a := (r : ℝ≥0∞)⁻¹)
  have hr' : (r : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast hr.ne')
  have ha' := ha (Or.inr hr')
  have hu' := hu (Or.inr hr')
  have hsub := (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp (tendsto_const_nhds.prodMk_nhds hu')
  have hdirac := ENNReal.Tendsto.mul_const hsub (b := Measure.dirac s A)
  exact ha'.add (hdirac (Or.inr (measure_ne_top _ _)))

private theorem tendsto_lintegral_of_monotone_measure_cutoff
    {S : Type*} [MeasurableSpace S] (M : Measure S) [IsFiniteMeasure M]
    (Mₙ : ℕ → Measure S) (hle : ∀ n, Mₙ n ≤ M)
    (hMass : Tendsto (fun n ↦ Mₙ n Set.univ) atTop (𝓝 (M Set.univ)))
    (f : S → ℝ≥0∞) (fₙ : ℕ → S → ℝ≥0∞)
    (hMeas : ∀ n, Measurable (fₙ n)) (hBound : ∀ n x, fₙ n x ≤ 1)
    (hLim : ∀ x, Tendsto (fun n ↦ fₙ n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫⁻ x, fₙ n x ∂(Mₙ n)) atTop (𝓝 (∫⁻ x, f x ∂M)) := by
  have hMain : Tendsto (fun n ↦ ∫⁻ x, fₙ n x ∂M) atTop (𝓝 (∫⁻ x, f x ∂M)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    · exact Eventually.of_forall hMeas
    · exact Eventually.of_forall fun n ↦ Eventually.of_forall (hBound n)
    · rw [lintegral_one]
      exact measure_ne_top _ _
    · exact Eventually.of_forall hLim
  let remainder (n : ℕ) := ∫⁻ x, fₙ n x ∂(M - Mₙ n)
  have hRem : Tendsto remainder atTop (𝓝 0) := by
    have hMassZero : Tendsto (fun n ↦ M Set.univ - Mₙ n Set.univ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, tsub_self] using (ENNReal.tendsto_sub (Or.inl (measure_ne_top M Set.univ))).comp
        (tendsto_const_nhds.prodMk_nhds hMass)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMassZero (fun _ ↦ zero_le)
    intro n
    have : IsFiniteMeasure (Mₙ n) := isFiniteMeasure_of_le M (hle n)
    calc
      remainder n ≤ ∫⁻ _ : S, 1 ∂(M - Mₙ n) := lintegral_mono (hBound n)
      _ = _ := by rw [lintegral_one, Measure.sub_apply MeasurableSet.univ (hle n)]
  have hEq (n : ℕ) : (∫⁻ x, fₙ n x ∂(Mₙ n)) = (∫⁻ x, fₙ n x ∂M) - remainder n := by
    have : IsFiniteMeasure (Mₙ n) := isFiniteMeasure_of_le M (hle n)
    have hfinite : remainder n ≠ ∞ := by
      apply ne_top_of_le_ne_top (measure_ne_top M Set.univ)
      calc
        remainder n ≤ ∫⁻ _ : S, 1 ∂(M - Mₙ n) := lintegral_mono (hBound n)
        _ ≤ _ := by rw [lintegral_one, Measure.sub_apply MeasurableSet.univ (hle n)]; exact tsub_le_self
    have he := lintegral_add_measure (fₙ n) (M - Mₙ n) (Mₙ n)
    rw [Measure.sub_add_cancel_of_le (hle n)] at he
    rw [he, ENNReal.add_sub_cancel_left hfinite]
  simp_rw [hEq]
  simpa only [Function.comp_def, tsub_zero] using (ENNReal.tendsto_sub (Or.inr ENNReal.zero_ne_top)).comp
    (hMain.prodMk_nhds hRem)

theorem tendsto_lintegral_uniformizedJumpTransition_of_measure_cutoff
    {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsFiniteKernel K]
    (Kₙ : ℕ → Kernel S S) [∀ n, IsFiniteKernel (Kₙ n)]
    (hle : ∀ n s, Kₙ n s ≤ K s)
    (hmass : ∀ s, Tendsto (fun n ↦ Kₙ n s Set.univ) atTop (𝓝 (K s Set.univ)))
    (r t : ℝ≥0) (hr : 0 < r) (hrate : ∀ s, K s Set.univ ≤ r)
    (s : S) {g : S → ℝ≥0∞} (hg : Measurable g) (hbg : ∀ y, g y ≤ 1) :
    Tendsto (fun n ↦ ∫⁻ y, g y ∂uniformizedJumpTransition (Kₙ n) r t s) atTop
      (𝓝 (∫⁻ y, g y ∂uniformizedJumpTransition K r t s)) := by
  let U := uniformizedJumpKernel K r
  let Uₙ (n : ℕ) := uniformizedJumpKernel (Kₙ n) r
  let : IsMarkovKernel U := isMarkovKernel_uniformizedJumpKernel K r hr hrate
  let : ∀ n, IsMarkovKernel (Uₙ n) := fun n ↦
    isMarkovKernel_uniformizedJumpKernel (Kₙ n) r hr fun x ↦
      (hle n x Set.univ).trans (hrate x)
  have hr' : (r : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hr.ne')
  have htests (f : S → ℝ≥0∞) (fₙ : ℕ → S → ℝ≥0∞)
      (hf : Measurable f) (hfₙ : ∀ n, Measurable (fₙ n))
      (hb : ∀ n x, fₙ n x ≤ 1)
      (hlim : ∀ x, Tendsto (fun n ↦ fₙ n x) atTop (𝓝 (f x))) (x : S) :
      Tendsto (fun n ↦ ∫⁻ y, fₙ n y ∂Uₙ n x) atTop (𝓝 (∫⁻ y, f y ∂U x)) := by
    have hu : Tendsto (fun n ↦ (r : ℝ≥0∞)⁻¹ * Kₙ n x Set.univ) atTop
        (𝓝 ((r : ℝ≥0∞)⁻¹ * K x Set.univ)) := ENNReal.Tendsto.const_mul (hmass x) (Or.inr hr')
    have hhold : Tendsto (fun n ↦ 1 - (r : ℝ≥0∞)⁻¹ * Kₙ n x Set.univ) atTop
        (𝓝 (1 - (r : ℝ≥0∞)⁻¹ * K x Set.univ)) :=
      (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp (tendsto_const_nhds.prodMk_nhds hu)
    have hraw := tendsto_lintegral_of_monotone_measure_cutoff (K x) (fun n ↦ Kₙ n x)
      (fun n ↦ hle n x) (hmass x) f fₙ hfₙ hb hlim
    have hfBound : f x ≤ 1 := le_of_tendsto (hlim x) (Eventually.of_forall fun n ↦ hb n x)
    have hm := ENNReal.Tendsto.mul hhold (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top hfBound))
      (hlim x) (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
    have hn := ENNReal.Tendsto.const_mul hraw (Or.inr hr')
    change Tendsto (fun n ↦ ∫⁻ y, fₙ n y ∂uniformizedJumpKernel (Kₙ n) r x)
      atTop (𝓝 (∫⁻ y, f y ∂uniformizedJumpKernel K r x))
    simp_rw [uniformizedJumpKernel_apply, lintegral_add_measure, lintegral_smul_measure]
    simp_rw [lintegral_dirac' x hf, lintegral_dirac' x (hfₙ _)]
    exact hn.add hm
  have hpowBound (n k : ℕ) (x : S) : ∫⁻ y, g y ∂(Uₙ n ^ k) x ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : S, 1 ∂(Uₙ n ^ k) x := lintegral_mono hbg
      _ = 1 := by rw [lintegral_one, measure_univ]
  have hpower (k : ℕ) (x : S) :
      Tendsto (fun n ↦ ∫⁻ y, g y ∂(Uₙ n ^ k) x) atTop (𝓝 (∫⁻ y, g y ∂(U ^ k) x)) := by
    induction k generalizing x with
    | zero => simpa only [pow_zero] using tendsto_const_nhds
    | succ k ih =>
      simp only [pow_succ]
      change Tendsto (fun n ↦ ∫⁻ y, g y ∂((Uₙ n ^ k) ∘ₖ Uₙ n) x) atTop
        (𝓝 (∫⁻ y, g y ∂((U ^ k) ∘ₖ U) x))
      simp_rw [Kernel.lintegral_comp _ _ _ hg]
      exact htests (fun x ↦ ∫⁻ y, g y ∂(U ^ k) x) (fun n x ↦ ∫⁻ y, g y ∂(Uₙ n ^ k) x)
        (hg.lintegral_kernel) (fun _ ↦ hg.lintegral_kernel)
        (fun n x ↦ hpowBound n k x) ih x
  simp_rw [uniformizedJumpTransition, poissonizedKernel_apply,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
  · exact Eventually.of_forall fun _ ↦ Measurable.of_discrete
  · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun k ↦ hpowBound n k s
  · simp
  · exact Eventually.of_forall fun k ↦ hpower k s

theorem tendsto_uniformizedJumpTransition_of_measure_cutoff
    {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsFiniteKernel K]
    (Kₙ : ℕ → Kernel S S) [∀ n, IsFiniteKernel (Kₙ n)]
    (hle : ∀ n s, Kₙ n s ≤ K s)
    (hmass : ∀ s, Tendsto (fun n ↦ Kₙ n s Set.univ) atTop (𝓝 (K s Set.univ)))
    (r t : ℝ≥0) (hr : 0 < r) (hrate : ∀ s, K s Set.univ ≤ r)
    (s : S) {A : Set S} (hA : MeasurableSet A) :
    Tendsto (fun n ↦ uniformizedJumpTransition (Kₙ n) r t s A) atTop
      (𝓝 (uniformizedJumpTransition K r t s A)) := by
  simpa only [lintegral_indicator_one hA] using
    tendsto_lintegral_uniformizedJumpTransition_of_measure_cutoff K Kₙ hle hmass r t hr hrate s
      (g := A.indicator 1) (measurable_const.indicator hA)
        (fun y ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) y)

theorem tendsto_lintegral_affectedAncestorTransition_restriction
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ ν s Set.univ ≤ r)
    (s : AncestorState L X) {g : AncestorState L X → ℝ≥0∞}
    (hg : Measurable g) (hbg : ∀ y, g y ≤ 1) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
      isFiniteKernel_affectedAncestorKernel μ ν R hR hhit
    letI (n : ℕ) : IsFiniteKernel (affectedAncestorKernel (L := L) μ
      (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) :=
      isFiniteKernel_affectedAncestorKernel μ _ R hR fun x ↦
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hhit x)
    Tendsto (fun n : ℕ ↦ ∫⁻ y, g y ∂uniformizedJumpTransition
      (affectedAncestorKernel μ (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) r t s)
      atTop (𝓝 (∫⁻ y, g y ∂uniformizedJumpTransition (affectedAncestorKernel μ ν) r t s)) := by
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
    isFiniteKernel_affectedAncestorKernel μ ν R hR hhit
  let : ∀ n, IsFiniteKernel (affectedAncestorKernel (L := L) μ
      (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) := fun n ↦
    isFiniteKernel_affectedAncestorKernel μ _ R hR fun x ↦
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hhit x)
  refine tendsto_lintegral_uniformizedJumpTransition_of_measure_cutoff _ _ ?_ ?_ r t hr hrate s hg hbg
  · intro n x
    apply Measure.le_iff.mpr
    intro D hD
    let f : AncestorState L X → ℝ≥0∞ := D.indicator 1
    have hf : Measurable f := measurable_const.indicator hD
    rw [← lintegral_indicator_one hD, ← lintegral_indicator_one hD,
      lintegral_affectedAncestorKernel μ _ x hf, lintegral_affectedAncestorKernel μ _ x hf]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  · exact fun x ↦ tendsto_affectedAncestorKernel_restriction μ ν x MeasurableSet.univ

theorem tendsto_affectedAncestorTransition_restriction
    (R : ℝ≥0∞) (hR : R < ∞)
    (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂ν) ≤ R)
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ ν s Set.univ ≤ r)
    (s : AncestorState L X) {A : Set (AncestorState L X)} (hA : MeasurableSet A) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ ν) :=
      isFiniteKernel_affectedAncestorKernel μ ν R hR hhit
    letI (n : ℕ) : IsFiniteKernel (affectedAncestorKernel (L := L) μ
      (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) :=
      isFiniteKernel_affectedAncestorKernel μ _ R hR fun x ↦
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hhit x)
    Tendsto (fun n : ℕ ↦ uniformizedJumpTransition
      (affectedAncestorKernel μ (finiteSpatialIntensityRestriction ν n : Measure (EventSpec X))) r t s A)
      atTop (𝓝 (uniformizedJumpTransition (affectedAncestorKernel μ ν) r t s A)) := by
  simpa only [lintegral_indicator_one hA] using
    tendsto_lintegral_affectedAncestorTransition_restriction μ ν R hR hhit r t hr hrate s
      (g := A.indicator 1) (measurable_const.indicator hA)
        (fun y ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) y)

end Rhone.Probability.SpatialLambda
