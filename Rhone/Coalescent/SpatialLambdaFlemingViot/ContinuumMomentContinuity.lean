/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.ProcessConstruction.DominatedSetwise
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumAncestorAC
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumIntrinsicDuality

/-! # Stability of sampling moments under regional initial-profile convergence -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [MeasurableSpace X] [Fintype L]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem tendsto_integral_prod_of_coordinate_tests_of_ac
    (M : Measure (L → X)) [IsFiniteMeasure M] (hM : M ≪ Measure.pi (fun _ : L ↦ μ))
    (f : L → X → ℝ) (fₙ : ℕ → L → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfₙ : ∀ n i, Measurable (fₙ n i))
    (hb : ∀ i x, f i x ∈ Set.Icc 0 1) (hbₙ : ∀ n i x, fₙ n i x ∈ Set.Icc 0 1)
    (hlim : ∀ i (A : Set X), MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, fₙ n i x ∂μ) atTop (𝓝 (∫ x in A, f i x ∂μ))) :
    Tendsto (fun n ↦ ∫ x : L → X, ∏ i, fₙ n i (x i) ∂M)
      atTop (𝓝 (∫ x : L → X, ∏ i, f i (x i) ∂M)) := by
  let P := Measure.pi (fun _ : L ↦ μ)
  let G (g : L → X → ℝ) (x : L → X) := ∏ i, g i (x i)
  have hG (g : L → X → ℝ) (hg : ∀ i, Measurable (g i)) : Measurable (G g) :=
    Finset.measurable_prod _ (fun i _ ↦ (hg i).comp (measurable_pi_apply i))
  have hB (g : L → X → ℝ) (h : ∀ i x, g i x ∈ Set.Icc 0 1) (x : L → X) : ‖G g x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (h i (x i)).1)]
    exact Finset.prod_le_one₀ (fun i _ ↦ (h i (x i)).1) (fun i _ ↦ (h i (x i)).2)
  let w (x : L → X) := (M.rnDeriv P x).toReal
  have hw : Integrable w P := by
    simpa only [w, mul_one] using
      (integrable_toReal_rnDeriv_mul_iff hM (f := fun _ ↦ (1 : ℝ))).mpr (integrable_const 1)
  have h := tendsto_integral_mul_of_tendsto_setIntegral P (G f) (fun n ↦ G (fₙ n))
    (hG f hf) (fun n ↦ hG (fₙ n) (hfₙ n)) (hB f hb) (fun n ↦ hB (fₙ n) (hbₙ n))
    (tendsto_setIntegral_prod_of_coordinate_tests μ f fₙ hf hfₙ hb hbₙ hlim) w hw
  change Tendsto (fun n ↦ ∫ x, (M.rnDeriv P x).toReal * G (fₙ n) x ∂P) atTop
    (𝓝 (∫ x, (M.rnDeriv P x).toReal * G f x ∂P)) at h
  have hEq (g : L → X → ℝ) :
      (∫ x, (M.rnDeriv P x).toReal * G g x ∂P) = ∫ x, G g x ∂M :=
    integral_toReal_rnDeriv_mul (μ := M) (ν := P) hM
  simp_rw [hEq] at h
  exact h

variable [DecidableEq L]

theorem tendsto_integral_activeMoment_of_regionalTests
    (M : Measure (AncestorState L X)) [IsFiniteMeasure M]
    (hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ))
    (p : X → ℝ) (pₙ : ℕ → X → ℝ) (hp : Measurable p) (hpₙ : ∀ n, Measurable (pₙ n))
    (hb : ∀ x, p x ∈ Set.Icc 0 1) (hbₙ : ∀ n x, pₙ n x ∈ Set.Icc 0 1)
    (hlim : ∀ (A : Set X), MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, pₙ n x ∂μ) atTop (𝓝 (∫ x in A, p x ∂μ))) :
    Tendsto (fun n ↦ ∫ s, activeMoment (pₙ n) s ∂M) atTop (𝓝 (∫ s, activeMoment p s ∂M)) := by
  let E (A : Finset L) : Set (AncestorState L X) := Prod.fst ⁻¹' {A}
  let m (A : Finset L) := (M.restrict (E A)).map Prod.snd
  have hE (A : Finset L) : MeasurableSet (E A) := measurable_fst (measurableSet_singleton _)
  have hac (A : Finset L) : m A ≪ Measure.pi (fun _ : L ↦ μ) :=
    ((Measure.restrict_le_self.absolutelyContinuous).map measurable_snd).trans hM
  let g (A : Finset L) (h : X → ℝ) (i : L) (x : X) := if i ∈ A then h x else 1
  have hg (A : Finset L) (h : X → ℝ) (hMeas : Measurable h) (i : L) :
      Measurable (g A h i) := by
    by_cases hi : i ∈ A
    · simpa only [g, hi, ite_true] using hMeas
    · simpa only [g, hi, ite_false] using (measurable_const (a := (1:ℝ)))
  have hB (A : Finset L) (h : X → ℝ) (hBound : ∀ x, h x ∈ Set.Icc 0 1) (i : L) (x : X) :
      g A h i x ∈ Set.Icc 0 1 := by
    by_cases hi : i ∈ A <;> simp [g, hi, hBound x]
  have hew (A : Finset L) (h : X → ℝ) (x : L → X) : (∏ i, g A h i (x i)) = ∏ i ∈ A, h (x i) := by
    simp only [g, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpart (A : Finset L) :
      Tendsto (fun n ↦ ∫ x, (∏ i, g A (pₙ n) i (x i)) ∂(m A)) atTop
        (𝓝 (∫ x, (∏ i, g A p i (x i)) ∂(m A))) := by
    apply tendsto_integral_prod_of_coordinate_tests_of_ac μ (m A) (hac A) _ _
      (hg A p hp) (fun n ↦ hg A (pₙ n) (hpₙ n)) (hB A p hb) (fun n ↦ hB A (pₙ n) (hbₙ n))
    intro i B hB'
    by_cases hi : i ∈ A
    · simpa only [g, hi, ite_true] using hlim B hB'
    · simp only [g, hi, ite_false]
      exact tendsto_const_nhds
  have hsplit (h : X → ℝ) (hMeas : Measurable h) (hBound : ∀ x, h x ∈ Set.Icc 0 1) :
      (∫ s, activeMoment h s ∂M) = ∑ A : Finset L, ∫ x, (∏ i, g A h i (x i)) ∂(m A) := by
    have hMeas' (A : Finset L) : Measurable (fun x : L → X ↦ ∏ i, g A h i (x i)) :=
      Finset.measurable_prod _ (fun i _ ↦ (hg A h hMeas i).comp (measurable_pi_apply i))
    let F (A : Finset L) (s : AncestorState L X) :=
      (E A).indicator (fun s' ↦ ∏ i, g A h i (s'.2 i)) s
    have hS (s : AncestorState L X) : activeMoment h s = ∑ A : Finset L, F A s := by
      classical
      simp [F, E, Set.indicator, hew, activeMoment, Set.mem_preimage, eq_comm]
    have hi (A : Finset L) : Integrable (F A) M := by
      apply (Integrable.of_bound ((hMeas' A).comp measurable_snd).aestronglyMeasurable 1 ?_).indicator (hE A)
      exact Eventually.of_forall fun s ↦ by
        change ‖∏ i, g A h i (s.2 i)‖ ≤ 1
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hB A h hBound i (s.2 i)).1)]
        exact Finset.prod_le_one₀ (fun i _ ↦ (hB A h hBound i (s.2 i)).1) fun i _ ↦ (hB A h hBound i (s.2 i)).2
    simp_rw [hS]
    rw [integral_finsetSum _ (fun A _ ↦ hi A)]
    apply Finset.sum_congr rfl
    intro A _
    change (∫ s, (E A).indicator (fun s' ↦ ∏ i, g A h i (s'.2 i)) s ∂M) = _
    rw [integral_indicator (hE A), integral_map measurable_snd.aemeasurable (hMeas' A).aestronglyMeasurable]
  simp_rw [hsplit (pₙ _) (hpₙ _) (hbₙ _), hsplit p hp hb]
  exact tendsto_finsetSum _ (fun A _ ↦ hpart A)

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [IsProbabilityMeasure μ] [IsOpenPosMeasure μ]

theorem tendsto_effectiveAncestorMoment_of_regionalTests
    [Nonempty (EventSpec X)] (η : Measure (EventSpec X)) [SigmaFinite η] (hη : η ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂η) ≤ R)
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ η s Set.univ ≤ r)
    (D : L → Set X) (_hD : ∀ i, MeasurableSet (D i))
    (p : X → ℝ) (pₙ : ℕ → X → ℝ) (hp : Measurable p) (hpₙ : ∀ n, Measurable (pₙ n))
    (hb : ∀ x, p x ∈ Set.Icc 0 1) (hbₙ : ∀ n x, pₙ n x ∈ Set.Icc 0 1)
    (hlim : ∀ (A : Set X), MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, pₙ n x ∂μ) atTop (𝓝 (∫ x in A, p x ∂μ))) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
      isFiniteKernel_affectedAncestorKernel μ η R hR hhit
    let H (q : X → ℝ) :=
      ∫⁻ x : L → X, (∫⁻ a, ENNReal.ofReal (activeMoment q a)
        ∂uniformizedJumpTransition (affectedAncestorKernel μ η) r t (Finset.univ,x))
      ∂(Measure.pi (fun i ↦ μ.restrict (D i)))
    Tendsto (fun n ↦ H (pₙ n)) atTop (𝓝 (H p)) := by
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
    isFiniteKernel_affectedAncestorKernel μ η R hR hhit
  let K := uniformizedJumpTransition (affectedAncestorKernel (L := L) μ η) r t
  let : IsMarkovKernel K := isMarkovKernel_uniformizedJumpTransition _ r t hr hrate
  let m := Measure.pi (fun i ↦ μ.restrict (D i))
  let z (x : L → X) : AncestorState L X := (Finset.univ,x)
  have hz : Measurable z := measurable_const.prodMk measurable_id
  let M₀ := m.map z
  have hM₀ : M₀.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ) := by
    have hE : M₀.map Prod.snd = m := by
      rw [Measure.map_map measurable_snd hz]
      exact Measure.map_id
    rw [hE]
    apply Measure.absolutelyContinuous_of_le
    rw [show m = (Measure.pi (fun _ : L ↦ μ)).restrict (Set.pi Set.univ D) by
      rw [Measure.restrict_pi_pi]]
    exact Measure.restrict_le_self
  let M := K ∘ₘ M₀
  have hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ) :=
    uniformizedAffectedAncestor_comp_locations_absolutelyContinuous μ η hη R hR hhit r t hr hrate M₀ hM₀
  have h := tendsto_integral_activeMoment_of_regionalTests μ M hM p pₙ hp hpₙ hb hbₙ hlim
  have hE (q : X → ℝ) (hq : Measurable q) (hqB : ∀ x, q x ∈ Set.Icc 0 1) :
      (∫⁻ x : L → X, (∫⁻ a, ENNReal.ofReal (activeMoment q a) ∂K (z x)) ∂m) =
        ENNReal.ofReal (∫ a, activeMoment q a ∂M) := by
    have hqM : Measurable (activeMoment (L := L) q) := measurable_activeMoment q hq
    have hq0 (a : AncestorState L X) : 0 ≤ activeMoment q a := activeMoment_nonneg q (fun x ↦ (hqB x).1) a
    have hI : Integrable (activeMoment (L := L) q) M := by
      apply Integrable.of_bound hqM.aestronglyMeasurable 1
      exact Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (hq0 a)]
        exact Finset.prod_le_one₀ (fun i _ ↦ (hqB (a.2 i)).1) (fun i _ ↦ (hqB (a.2 i)).2)
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hq0)]
    change _ = ∫⁻ a, ENNReal.ofReal (activeMoment q a) ∂(K ∘ₘ M₀)
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hqM.ennreal_ofReal.aemeasurable,
      lintegral_map (hqM.ennreal_ofReal.lintegral_kernel) hz]
  change Tendsto (fun n ↦ ∫⁻ x, (∫⁻ a, ENNReal.ofReal (activeMoment (pₙ n) a) ∂K (z x)) ∂m)
    atTop (𝓝 (∫⁻ x, (∫⁻ a, ENNReal.ofReal (activeMoment p a) ∂K (z x)) ∂m))
  simp_rw [hE (pₙ _) (hpₙ _) (hbₙ _), hE p hp hb]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

theorem tendsto_physicalIntrinsic_moment_of_regional_initial [Nonempty (EventSpec X)]
    (η : Measure (EventSpec X)) [SigmaFinite η] (hη : η ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂η) ≤ R)
    (t : ℝ≥0) (D : L → Set X) (hD : ∀ i, MeasurableSet (D i))
    (p : X → ℝ) (pₙ : ℕ → X → ℝ) (hp : Measurable p) (hpₙ : ∀ n, Measurable (pₙ n))
    (hb : ∀ x, p x ∈ Set.Icc 0 1) (hbₙ : ∀ n x, pₙ n x ∈ Set.Icc 0 1)
    (hlim : ∀ (A : Set X), MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, pₙ n x ∂μ) atTop (𝓝 (∫ x in A, p x ∂μ)))
    {P : ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    {Pₙ : ℕ → ProbabilityMeasure (ℝ≥0 → PhysicalProfile μ)}
    (hP : ∀ J : Finset (RegionalObservation X),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction η n)
        (physicalProfileOfDensity μ p hp hb) J) atTop
        (𝓝 (P.map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2)))))
    (hPₙ : ∀ k (J : Finset (RegionalObservation X)),
      Tendsto (fun n : ℕ ↦ physicalNamedRegionalGrid μ (finiteSpatialIntensityRestriction η n)
        (physicalProfileOfDensity μ (pₙ k) (hpₙ k) (hbₙ k)) J) atTop
        (𝓝 ((Pₙ k).map (physicalRegionalCubeReadout μ (fun j : J ↦ j.1.1)
          (fun j : J ↦ j.1.2.1) (fun j : J ↦ j.1.2.2))))) :
    Tendsto (fun n ↦ ∫⁻ ω, physicalRegionalMoment μ D (ω t)
      ∂(Pₙ n : Measure (ℝ≥0 → PhysicalProfile μ))) atTop
      (𝓝 (∫⁻ ω, physicalRegionalMoment μ D (ω t) ∂(P : Measure (ℝ≥0 → PhysicalProfile μ)))) := by
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
    isFiniteKernel_affectedAncestorKernel μ η R hR hhit
  obtain ⟨r,hr,hrate⟩ := exists_dominatingJumpClock (affectedAncestorKernel (L := L) μ η)
  have h := tendsto_effectiveAncestorMoment_of_regionalTests μ η hη R hR hhit r t hr hrate D hD
    p pₙ hp hpₙ hb hbₙ hlim
  simp_rw [physicalIntrinsic_regionalMoment_dual μ η hη R hR hhit (pₙ _) (hpₙ _) (hbₙ _)
      (hPₙ _) r t hr hrate D hD,
    physicalIntrinsic_regionalMoment_dual μ η hη R hR hhit p hp hb hP r t hr hrate D hD]
  exact h

end Rhone.Probability.SpatialLambda
