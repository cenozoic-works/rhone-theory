/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.PiReplacement
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumDuality
public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumAffectedClockCompare

/-! # Absolute continuity of spatial ancestor locations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Rhone.MarkovChain
open scoped ENNReal NNReal Topology

namespace Rhone.Probability.SpatialLambda

variable {X L : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype L] [DecidableEq L]
variable (μ : Measure X) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

private theorem lintegral_eq_zero_of_ae_zero {Y : Type*} [MeasurableSpace Y]
    {m : Measure Y} {f : Y → ℝ≥0∞} (h : f =ᵐ[m] 0) : (∫⁻ x, f x ∂m) = 0 := by
  rw [lintegral_congr_ae h]
  exact lintegral_zero

private theorem ae_ancestorNext_locations (M : Measure (AncestorState L X)) [IsFiniteMeasure M]
    (hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ))
    (e : EventSpec X) {B : Set (L → X)} (hB : MeasurableSet B)
    (hNull : Measure.pi (fun _ : L ↦ μ) B = 0) :
    ∀ᵐ q ∂M.prod (parentKernel μ e), ∀ A : Finset L, (ancestorNext q.1 q.2 A).2 ∉ B := by
  let P := Measure.pi (fun _ : L ↦ μ)
  let k := parentKernel μ e
  let H (q : AncestorState L X × X) := (q.1.2,q.2)
  have hH : Measurable (H : AncestorState L X × X → (L → X) × X) :=
    measurable_fst.snd.prodMk measurable_snd
  have hk : k ≪ μ := by
    rw [show k = parentKernel μ e from rfl, parentKernel_apply]
    exact (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hprod : (M.prod k).map H ≪ P.prod μ := by
    have hm : (M.prod k).map H = (M.map Prod.snd).prod k := by
      change (M.prod k).map (Prod.map Prod.snd id) = _
      simpa only [Measure.map_id] using
        (Measure.map_prod_map M k (f := Prod.snd) (g := id) measurable_snd measurable_id).symm
    rw [hm]
    exact hM.prod hk
  have hold : ∀ᵐ q ∂(M.prod k), q.1.2 ∉ B := by
    have hh : ∀ᵐ s ∂M, s.2 ∉ B := by
      apply ae_iff.mpr
      simp only [not_not]
      change M (Prod.snd ⁻¹' B) = 0
      rw [← Measure.map_apply measurable_snd hB]
      exact hM hNull
    exact Measure.quasiMeasurePreserving_fst.ae hh
  have hreplace (i : L) :
      ∀ᵐ q ∂(M.prod k), Function.update q.1.2 i q.2 ∉ B := by
    let f (q : (L → X) × X) := Function.update q.1 i q.2
    have hPres := Rhone.Probability.measurePreserving_replaceProductCoordinate μ i
    have hm : Measurable f := hPres.measurable
    have hzero : (((M.prod k).map H).map f) B = 0 := by
      apply (hprod.map hm)
      rw [hPres.map_eq]
      exact hNull
    apply ae_iff.mpr
    rw [Measure.map_map hm hH, Measure.map_apply (hm.comp hH) hB] at hzero
    simp only [not_not]
    change (M.prod k) ((f ∘ H) ⁻¹' B) = 0
    exact hzero
  have hforall : ∀ᵐ q ∂(M.prod k), ∀ i, Function.update q.1.2 i q.2 ∉ B :=
    ae_all_iff.mpr hreplace
  filter_upwards [hold,hforall] with q h0 h1 A
  by_cases hA : A.Nonempty
  · simpa only [ancestorNext, dite_eq_left hA] using h1 hA.choose
  · simpa only [ancestorNext, dite_eq_right hA] using h0

theorem ancestorStep_comp_locations_absolutelyContinuous
    (M : Measure (AncestorState L X)) [IsFiniteMeasure M]
    (hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ)) :
    (ancestorStep μ ν ∘ₘ M).map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hNull
  let g : AncestorState L X → ℝ≥0∞ := fun s ↦ B.indicator 1 s.2
  have hg : Measurable g := (measurable_const.indicator hB).comp measurable_snd
  let k (q : (AncestorState L X × EventSpec X) × X) : ℝ≥0∞ :=
    ∑ A : Finset L, ENNReal.ofReal (activeMarkMass q.1.2 q.1.1 A) * g (ancestorNext q.1.1 q.2 A)
  let K := (parentKernel μ).comap Prod.snd
    (measurable_snd : Measurable (Prod.snd : AncestorState L X × EventSpec X → EventSpec X))
  have hk : Measurable k := Finset.measurable_sum _ fun A _ ↦ by
    have ha : Measurable (fun q : (AncestorState L X × EventSpec X) × X ↦ (q.1.2,q.1.1)) :=
      measurable_fst.snd.prodMk measurable_fst.fst
    have hnext : Measurable (fun q : (AncestorState L X × EventSpec X) × X ↦ (q.1.1,q.2,A)) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_const)
    exact (measurable_activeMarkMass.comp (ha.prodMk measurable_const)).ennreal_ofReal.mul (hg.comp (measurable_ancestorNext.comp hnext))
  have hinner : Measurable (fun q : AncestorState L X × EventSpec X ↦
      ∫⁻ z, k (q,z) ∂K q) := hk.lintegral_kernel_prod_right'
  rw [Measure.map_apply measurable_snd hB, ← MeasureTheory.lintegral_indicator_one (measurable_snd hB)]
  change (∫⁻ s, g s ∂(ancestorStep μ ν ∘ₘ M)) = 0
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  simp_rw [lintegral_ancestorStep μ ν _ hg]
  change (∫⁻ s, ∫⁻ e, ∫⁻ z, k ((s,e),z) ∂K (s,e) ∂ν ∂M) = 0
  rw [lintegral_lintegral_swap hinner.aemeasurable]
  refine lintegral_eq_zero_of_ae_zero (Eventually.of_forall fun e ↦ ?_)
  have hfixed : Measurable (fun q : AncestorState L X × X ↦ k ((q.1,e),q.2)) :=
    hk.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  change (∫⁻ s, ∫⁻ z, k ((s,e),z) ∂parentKernel μ e ∂M) = 0
  rw [← lintegral_prod _ hfixed.aemeasurable]
  apply lintegral_eq_zero_of_ae_zero
  filter_upwards [ae_ancestorNext_locations μ M hM e hB hNull] with q hq
  apply Finset.sum_eq_zero
  intro A _
  simp only [g, Set.indicator_of_notMem (hq A), mul_zero]

theorem poissonizedAncestorStep_comp_locations_absolutelyContinuous
    (M : Measure (AncestorState L X)) [IsFiniteMeasure M]
    (hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ)) (t : ℝ≥0) :
    (poissonizedKernel (ancestorStep μ ν) t ∘ₘ M).map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ) := by
  have hpow (n : ℕ) : (((ancestorStep μ ν) ^ n) ∘ₘ M).map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      change ((Kernel.id : Kernel (AncestorState L X) (AncestorState L X)) ∘ₘ M).map Prod.snd ≪ _
      rw [Measure.id_comp]
      exact hM
    | succ n ih =>
      rw [pow_succ']
      change ((ancestorStep μ ν ∘ₖ (ancestorStep μ ν ^ n)) ∘ₘ M).map Prod.snd ≪ _
      rw [← Measure.comp_assoc]
      exact ancestorStep_comp_locations_absolutelyContinuous μ ν _ ih
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hNull
  let D : Set (AncestorState L X) := Prod.snd ⁻¹' B
  have hD : MeasurableSet (D : Set (AncestorState L X)) := measurable_snd hB
  rw [Measure.map_apply measurable_snd hB, Measure.bind_apply hD (Kernel.aemeasurable _)]
  simp_rw [poissonizedKernel_apply_set _ _ _ hD]
  have hMeas : Measurable (fun q : AncestorState L X × ℕ ↦ (ancestorStep μ ν ^ q.2) q.1 D) :=
    measurable_from_prod_countable_left (fun n ↦ Kernel.measurable_coe (ancestorStep μ ν ^ n) hD)
  rw [lintegral_lintegral_swap hMeas.aemeasurable]
  refine lintegral_eq_zero_of_ae_zero (Eventually.of_forall fun n ↦ ?_)
  change (∫⁻ s, (ancestorStep μ ν ^ n) s D ∂M) = 0
  rw [← Measure.bind_apply hD (Kernel.aemeasurable _), ← Measure.map_apply measurable_snd hB]
  exact hpow n hNull

theorem uniformizedAffectedAncestor_comp_locations_absolutelyContinuous [Nonempty (EventSpec X)]
    (η : Measure (EventSpec X)) [SigmaFinite η] (hη : η ≠ 0)
    (R : ℝ≥0∞) (hR : R < ∞) (hhit : ∀ x : X, (∫⁻ e, ENNReal.ofReal (hit e x) ∂η) ≤ R)
    (r t : ℝ≥0) (hr : 0 < r)
    (hrate : ∀ s : AncestorState L X, affectedAncestorKernel μ η s Set.univ ≤ r)
    (M : Measure (AncestorState L X)) [IsFiniteMeasure M]
    (hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ)) :
    letI : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
      isFiniteKernel_affectedAncestorKernel μ η R hR hhit
    (uniformizedJumpTransition (affectedAncestorKernel μ η) r t ∘ₘ M).map Prod.snd ≪
      Measure.pi (fun _ : L ↦ μ) := by
  let : IsFiniteKernel (affectedAncestorKernel (L := L) μ η) :=
    isFiniteKernel_affectedAncestorKernel μ η R hR hhit
  let : IsMarkovKernel (uniformizedJumpTransition (affectedAncestorKernel (L := L) μ η) r t) :=
    isMarkovKernel_uniformizedJumpTransition _ r t hr hrate
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hNull
  let Q := finiteSpatialIntensityRestriction η
  let K (n : ℕ) := poissonizedKernel (ancestorStep (L := L) μ ((Q n).normalize : Measure (EventSpec X)))
    ((Q n).mass * t)
  let D : Set (AncestorState L X) := Prod.snd ⁻¹' B
  have hD : MeasurableSet (D : Set (AncestorState L X)) := measurable_snd hB
  rw [Measure.map_apply measurable_snd hB, Measure.bind_apply hD (Kernel.aemeasurable _)]
  have ht (s : AncestorState L X) : Tendsto (fun n ↦ K n s D) atTop
      (𝓝 (uniformizedJumpTransition (affectedAncestorKernel μ η) r t s D)) := by
    simpa only [lintegral_indicator_one hD, ancestryAt_eq_poissonizedKernel] using
      tendsto_lintegral_ancestryAt_restriction μ η hη R hR hhit r t hr hrate s
        (g := D.indicator 1) (measurable_const.indicator hD)
        (fun y ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) y)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := M)
    (F := fun n s ↦ K n s D) (f := fun s ↦ uniformizedJumpTransition (affectedAncestorKernel μ η) r t s D)
    (fun _ ↦ 1) (Eventually.of_forall fun n ↦ Kernel.measurable_coe (K n) hD)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun s ↦
      (measure_mono (Set.subset_univ D)).trans_eq (measure_univ (μ := K n s)))
    (by rw [lintegral_one]; exact measure_ne_top _ _) (Eventually.of_forall ht)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro n
  change 0 = ∫⁻ s, K n s D ∂M
  rw [← Measure.bind_apply hD (Kernel.aemeasurable _), ← Measure.map_apply measurable_snd hB]
  exact (poissonizedAncestorStep_comp_locations_absolutelyContinuous μ _ M hM _ hNull).symm

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [IsOpenPosMeasure μ] [DecidableEq L] in
theorem aeEq_activeMoment_of_aeEq_density
    (M : Measure (AncestorState L X))
    (hM : M.map Prod.snd ≪ Measure.pi (fun _ : L ↦ μ))
    {p q : X → ℝ} (h : p =ᵐ[μ] q) :
    activeMoment p =ᵐ[M] activeMoment q := by
  have hx (i : L) : ∀ᵐ x ∂(Measure.pi (fun _ : L ↦ μ)), p (x i) = q (x i) :=
    (measurePreserving_eval (fun _ : L ↦ μ) i).quasiMeasurePreserving.ae h
  have hs (i : L) : ∀ᵐ s ∂M, p (s.2 i) = q (s.2 i) :=
    ae_of_ae_map measurable_snd.aemeasurable (hM.ae_eq (hx i))
  filter_upwards [ae_all_iff.mpr hs] with s h
  exact Finset.prod_congr rfl fun i _ ↦ h i

end Rhone.Probability.SpatialLambda
