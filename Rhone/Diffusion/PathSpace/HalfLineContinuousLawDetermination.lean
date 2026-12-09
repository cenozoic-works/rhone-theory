/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Reconstruction and law determination on continuous half-line paths -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology MeasureTheory
open scoped NNReal ENNReal

def HalfLineCadlag.rationalCoordinates {E : Type*} [TopologicalSpace E]
    (p : HalfLineCadlag E) (q : ℚ) : E := p.eval (HalfLineCadlag.rationalTime q)

theorem HalfLineCadlag.measurable_rationalCoordinates {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] : Measurable (HalfLineCadlag.rationalCoordinates (E := E)) :=
  Measurable.of_eval fun q => HalfLineCadlag.measurable_eval (HalfLineCadlag.rationalTime q)

theorem HalfLineCadlag.rationalCoordinates_injective {E : Type*} [MetricSpace E] :
    Function.Injective (HalfLineCadlag.rationalCoordinates (E := E)) := by
  intro p q h
  apply Subtype.ext
  funext t
  obtain ⟨r,hr⟩ := rationals_tendsto_from_right t
  have hp := (show Tendsto p.val (𝓝[>] t) (𝓝 (p.val t)) from p.property.isRightContinuous t).comp hr
  have hq := (show Tendsto q.val (𝓝[>] t) (𝓝 (q.val t)) from q.property.isRightContinuous t).comp hr
  exact tendsto_nhds_unique (hp.congr fun n => congrFun h (r n)) hq

theorem HalfLineCadlag.cylindrical_eq_comap_rationalCoordinates {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    (inferInstance : MeasurableSpace (HalfLineCadlag E)) =
      (inferInstance : MeasurableSpace (ℚ → E)).comap HalfLineCadlag.rationalCoordinates := by
  rw [HalfLineCadlag.measurableSpace_eq_rational, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rfl

theorem HalfLineCadlag.cylindrical_ext_of_rational_fdd {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure (HalfLineCadlag E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ I : Finset ℚ, μ.map (fun p (i : I) => p.rationalCoordinates i.val) =
      ν.map (fun p (i : I) => p.rationalCoordinates i.val)) :
    μ = ν := by
  let R := HalfLineCadlag.rationalCoordinates (E := E)
  have hR : Measurable R := HalfLineCadlag.measurable_rationalCoordinates
  let P (I : Finset ℚ) := μ.map (fun p (i : I) => p.rationalCoordinates i.val)
  let : ∀ I : Finset ℚ, IsFiniteMeasure (P I) := fun _ => inferInstance
  have hμ : IsProjectiveLimit (μ.map R) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hR]
    rfl
  have hν : IsProjectiveLimit (ν.map R) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hR]
    exact (h I).symm
  have hmap := hμ.unique hν
  ext A hA
  have ha : @MeasurableSet _ ((inferInstance : MeasurableSpace (ℚ → E)).comap R) A :=
    HalfLineCadlag.cylindrical_eq_comap_rationalCoordinates (E := E) ▸ hA
  obtain ⟨B,hB,rfl⟩ := ha
  have he := congrArg (fun m : Measure (ℚ → E) => m B) hmap
  rwa [Measure.map_apply hR hB, Measure.map_apply hR hB] at he

def HalfLineCadlag.continuousSector (E : Type*) [TopologicalSpace E] : Set (HalfLineCadlag E) :=
  {p | Continuous p.val}

private def rationalUniformCondition {E : Type*} [MetricSpace E] (p : HalfLineCadlag E) : Prop :=
  ∀ H k : ℕ, ∃ m : ℕ, ∀ q r : ℚ,
    HalfLineCadlag.rationalTime q ≤ H → HalfLineCadlag.rationalTime r ≤ H →
    dist (HalfLineCadlag.rationalTime q) (HalfLineCadlag.rationalTime r) < 1 / ((m : ℝ) + 1) →
    dist (p.rationalCoordinates q) (p.rationalCoordinates r) ≤ 1 / ((k : ℝ) + 1)

private theorem continuous_iff_rationalUniformCondition {E : Type*} [MetricSpace E]
    (p : HalfLineCadlag E) : Continuous p.val ↔ rationalUniformCondition p := by
  constructor
  · intro hp H k
    have ht : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := (H : ℝ≥0))).uniformContinuousOn_of_continuous hp.continuousOn)
      (1 / ((k : ℝ) + 1)) ht
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
    exact ⟨m,fun q r hq hr hqr => (hδ _ ⟨zero_le,hq⟩ _ ⟨zero_le,hr⟩ (hqr.trans hm)).le⟩
  · intro hp
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨H,hH⟩ := exists_nat_gt t
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m,hm⟩ := hp H k
    let a : ℝ := 1 / ((m : ℝ) + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < (H : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast hH)
    refine ⟨min a ((H : ℝ) - (t : ℝ)), lt_min ha hb, fun {u} hu => ?_⟩
    have huH : u < (H : ℝ≥0) := by
      have had : |(u : ℝ) - (t : ℝ)| < (H : ℝ) - (t : ℝ) :=
        hu.trans_le (min_le_right _ _)
      exact_mod_cast (show (u : ℝ) < (H : ℝ) by linarith [(abs_lt.mp had).2])
    obtain ⟨q,hq⟩ := rationals_tendsto_from_right u
    obtain ⟨r,hr⟩ := rationals_tendsto_from_right t
    have hq0 := hq.mono_right nhdsWithin_le_nhds
    have hr0 := hr.mono_right nhdsWithin_le_nhds
    have hd := hq0.dist hr0
    have hqf := (show Tendsto p.val (𝓝[>] u) (𝓝 (p.val u)) from p.property.isRightContinuous u).comp hq
    have hrf := (show Tendsto p.val (𝓝[>] t) (𝓝 (p.val t)) from p.property.isRightContinuous t).comp hr
    have hh := hqf.dist hrf
    have hpair : ∀ᶠ n : ℕ in atTop,
        dist (p.rationalCoordinates (q n)) (p.rationalCoordinates (r n)) ≤ 1 / ((k : ℝ) + 1) := by
      filter_upwards [hq0.eventually_lt_const huH, hr0.eventually_lt_const hH,
        hd.eventually_lt_const (hu.trans_le (min_le_left _ _))] with n hqn hrn hdn
      exact hm _ _ hqn.le hrn.le hdn
    exact (le_of_tendsto hh hpair).trans_lt hk

theorem HalfLineCadlag.measurableSet_continuousSector {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    MeasurableSet (HalfLineCadlag.continuousSector E) := by
  have hEq : HalfLineCadlag.continuousSector E = {p | rationalUniformCondition p} := by
    ext p
    exact continuous_iff_rationalUniformCondition p
  rw [hEq]
  let good (H k m : ℕ) (q r : ℚ) : Set (HalfLineCadlag E) :=
    {p | HalfLineCadlag.rationalTime q ≤ H → HalfLineCadlag.rationalTime r ≤ H →
      dist (HalfLineCadlag.rationalTime q) (HalfLineCadlag.rationalTime r) < 1 / ((m : ℝ) + 1) →
      dist (p.rationalCoordinates q) (p.rationalCoordinates r) ≤ 1 / ((k : ℝ) + 1)}
  suffices hm : MeasurableSet (⋂ H : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, ⋂ r : ℚ, good H k m q r) by
    convert hm using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, rationalUniformCondition, good]
  refine MeasurableSet.iInter fun H => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_
  by_cases hx : HalfLineCadlag.rationalTime q ≤ H ∧ HalfLineCadlag.rationalTime r ≤ H ∧
      dist (HalfLineCadlag.rationalTime q) (HalfLineCadlag.rationalTime r) < 1 / ((m : ℝ) + 1)
  · simpa only [good,hx.1,hx.2.1,hx.2.2,true_implies] using
      (measurableSet_le ((HalfLineCadlag.measurable_eval (E := E) (HalfLineCadlag.rationalTime q)).dist
        (HalfLineCadlag.measurable_eval (HalfLineCadlag.rationalTime r))) measurable_const :
        MeasurableSet {p : HalfLineCadlag E |
          dist (p.rationalCoordinates q) (p.rationalCoordinates r) ≤ 1 / ((k : ℝ) + 1)})
  · have he : good H k m q r = Set.univ := by
      ext p
      simp only [good, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hq hr hqr
      exact (hx ⟨hq,hr,hqr⟩).elim
    rw [he]
    exact MeasurableSet.univ

private theorem measurable_coe_continuousSector_borel :
    @Measurable _ _ _ (@borel _ (averagedHalfLineTopology ℝ))
      ((↑) : HalfLineCadlag.continuousSector ℝ → HalfLineCadlag ℝ) := by
  let K := HalfLineCadlag.continuousSector ℝ
  let reconstruct (p : K) : C(ℝ≥0, ℝ) := ⟨p.val.val, p.property⟩
  have hm : Measurable reconstruct := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (HalfLineCadlag.measurable_eval t).comp measurable_subtype_coe
  have hc : @Measurable C(ℝ≥0, ℝ) _ (borel _) (@borel _ (averagedHalfLineTopology ℝ))
      (HalfLineCadlag.ofContinuous (E := ℝ)) :=
    @Continuous.borel_measurable _ _ _ (averagedHalfLineTopology ℝ) _
      Rhone.Diffusion.continuous_halfLineOfContinuous
  have he : HalfLineCadlag.ofContinuous ∘ reconstruct = ((↑) : K → HalfLineCadlag ℝ) :=
    funext fun _ => Subtype.ext rfl
  rw [← he]
  exact hc.comp hm

theorem measurableSet_inter_continuousSector_of_borel
    {A : Set (HalfLineCadlag ℝ)}
    (hA : @MeasurableSet _ (@borel _ (averagedHalfLineTopology ℝ)) A) :
    MeasurableSet (A ∩ HalfLineCadlag.continuousSector ℝ) := by
  let K := HalfLineCadlag.continuousSector ℝ
  have hpre : MeasurableSet (((↑) : K → HalfLineCadlag ℝ) ⁻¹' A) :=
    measurable_coe_continuousSector_borel hA
  have hK : MeasurableSet K := HalfLineCadlag.measurableSet_continuousSector
  simpa only [Subtype.image_preimage_coe, Set.inter_comm] using hK.subtype_image hpre

theorem eq_of_same_cylindrical_trim_of_continuous_support
    {μ ν : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    (hμ : μ (HalfLineCadlag.continuousSector ℝ)ᶜ = 0)
    (h : μ.trim cylindrical_le_averagedHalfLineBorel =
      ν.trim cylindrical_le_averagedHalfLineBorel) : μ = ν := by
  have hSect := HalfLineCadlag.measurableSet_continuousSector (E := ℝ)
  have he (s : Set (HalfLineCadlag ℝ)) (hs : MeasurableSet s) : μ s = ν s := by
    have heq := congrArg (fun m : Measure (HalfLineCadlag ℝ) => m s) h
    exact (trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel hs).symm.trans
      (heq.trans (trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel hs))
  have hν : ν (HalfLineCadlag.continuousSector ℝ)ᶜ = 0 := by
    rw [← he _ hSect.compl]
    exact hμ
  apply @Measure.ext _ (@borel _ (averagedHalfLineTopology ℝ)) μ ν
  intro s hs
  rw [← measure_inter_conull (s := s) hμ, ← measure_inter_conull (s := s) hν]
  exact he _ (measurableSet_inter_continuousSector_of_borel hs)

theorem existsUnique_borel_extension_of_continuous_support (μ : Measure (HalfLineCadlag ℝ))
    (hμ : μ (HalfLineCadlag.continuousSector ℝ)ᶜ = 0) :
    ∃! ν : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)),
      ν.trim cylindrical_le_averagedHalfLineBorel = μ := by
  let K := HalfLineCadlag.continuousSector ℝ
  have hK : MeasurableSet K := HalfLineCadlag.measurableSet_continuousSector
  let f : K → HalfLineCadlag ℝ := (↑)
  let τ := μ.comap f
  let ν := @Measure.map _ _ _ (@borel _ (averagedHalfLineTopology ℝ)) f τ
  have hν (s : Set (HalfLineCadlag ℝ))
      (hs : @MeasurableSet _ (@borel _ (averagedHalfLineTopology ℝ)) s) :
      ν s = μ (s ∩ K) := by
    change (@Measure.map _ _ _ (@borel _ (averagedHalfLineTopology ℝ)) f τ) s = μ (s ∩ K)
    rw [Measure.map_apply measurable_coe_continuousSector_borel hs]
    change μ.comap f (f ⁻¹' s) = _
    rw [Measure.comap_apply f Subtype.val_injective (fun _ h => hK.subtype_image h) μ
      (measurable_coe_continuousSector_borel hs), Subtype.image_preimage_coe, Set.inter_comm]
  have htrim : ν.trim cylindrical_le_averagedHalfLineBorel = μ := by
    ext s hs
    rw [trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel hs,
      hν s (cylindrical_le_averagedHalfLineBorel _ hs), measure_inter_conull hμ]
  refine ⟨ν,htrim,?_⟩
  intro ξ hξ
  symm
  apply eq_of_same_cylindrical_trim_of_continuous_support _ (htrim.trans hξ.symm)
  exact (hν _ (cylindrical_le_averagedHalfLineBorel _ hK.compl)).trans
    (measure_mono_null Set.inter_subset_left hμ)

theorem eq_of_same_borel_rational_fdd_of_continuous_support
    {μ ν : @Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ))}
    [@IsFiniteMeasure _ (@borel _ (averagedHalfLineTopology ℝ)) μ]
    [@IsFiniteMeasure _ (@borel _ (averagedHalfLineTopology ℝ)) ν]
    (hμ : μ (HalfLineCadlag.continuousSector ℝ)ᶜ = 0)
    (h : ∀ I : Finset ℚ,
      @Measure.map _ _ (@borel _ (averagedHalfLineTopology ℝ)) _
        (fun p (i : I) => p.rationalCoordinates i.val) μ =
      @Measure.map _ _ (@borel _ (averagedHalfLineTopology ℝ)) _
        (fun p (i : I) => p.rationalCoordinates i.val) ν) :
    μ = ν := by
  apply eq_of_same_cylindrical_trim_of_continuous_support hμ
  apply HalfLineCadlag.cylindrical_ext_of_rational_fdd
  intro I
  have hC : Measurable (fun (p : HalfLineCadlag ℝ) (i : I) => p.rationalCoordinates i.val) :=
    Measurable.of_eval (fun i => HalfLineCadlag.measurable_eval (HalfLineCadlag.rationalTime i.val))
  have hB : @Measurable _ _ (@borel _ (averagedHalfLineTopology ℝ)) _
      (fun (p : HalfLineCadlag ℝ) (i : I) => p.rationalCoordinates i.val) := by
    let : MeasurableSpace (HalfLineCadlag ℝ) := @borel _ (averagedHalfLineTopology ℝ)
    exact Measurable.of_eval (fun i => measurable_eval_from_averagedHalfLineBorel
      (HalfLineCadlag.rationalTime i.val))
  ext s hs
  rw [Measure.map_apply hC hs, Measure.map_apply hC hs,
    trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel (hC hs),
    trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel (hC hs)]
  have he := congrArg (fun m : Measure (I → ℝ) => m s) (h I)
  rwa [Measure.map_apply hB hs, Measure.map_apply hB hs] at he

theorem HalfLineCadlag.measurableSet_allValuesInClosed {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsClosed K) :
    MeasurableSet {p : HalfLineCadlag E | ∀ t, p.val t ∈ K} := by
  have he : {p : HalfLineCadlag E | ∀ t, p.val t ∈ K} =
      ⋂ q : ℚ, {p : HalfLineCadlag E | p.rationalCoordinates q ∈ K} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h q => h _, ?_⟩
    intro h t
    obtain ⟨q,hq⟩ := rationals_tendsto_from_right t
    have ht := (show Tendsto p.val (𝓝[>] t) (𝓝 (p.val t)) from p.property.isRightContinuous t).comp hq
    exact hK.mem_of_tendsto ht (Eventually.of_forall fun n => h (q n))
  rw [he]
  exact MeasurableSet.iInter fun q => (HalfLineCadlag.measurable_eval
    (HalfLineCadlag.rationalTime q)) hK.measurableSet

end Rhone.MarkovChain

namespace Rhone.Diffusion
open Filter Topology MeasureTheory Rhone.MarkovChain
open scoped NNReal

noncomputable local instance continuousLawBorelMeasureSpace : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)

theorem continuousLaw_halfLineJ1_continuous_support (P : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    ((continuousLaw_halfLineJ1 P : @ProbabilityMeasure (HalfLineCadlag ℝ)
      (@borel _ (averagedHalfLineTopology ℝ))).toMeasure)
      (HalfLineCadlag.continuousSector ℝ)ᶜ = 0 := by
  have hSect := HalfLineCadlag.measurableSet_continuousSector (E := ℝ)
  have hF : @Measurable C(ℝ≥0, ℝ) _ (borel _) (@borel _ (averagedHalfLineTopology ℝ))
      (HalfLineCadlag.ofContinuous (E := ℝ)) :=
    @Continuous.borel_measurable _ _ _ (averagedHalfLineTopology ℝ) _ continuous_halfLineOfContinuous
  change ((P : Measure C(ℝ≥0, ℝ)).map HalfLineCadlag.ofContinuous)
    (HalfLineCadlag.continuousSector ℝ)ᶜ = 0
  rw [Measure.map_apply hF (cylindrical_le_averagedHalfLineBorel _
    hSect.compl)]
  have he : HalfLineCadlag.ofContinuous (E := ℝ) ⁻¹'
      (HalfLineCadlag.continuousSector ℝ)ᶜ = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact p.continuous
  rw [he, measure_empty]

theorem continuousLaw_halfLineJ1_unitInterval_support {x : ℝ}
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) :
    (continuousLaw_halfLineJ1 P).toMeasure
      {p : HalfLineCadlag ℝ | ¬ ∀ t, p.val t ∈ Set.Icc 0 1} = 0 := by
  have hSect := HalfLineCadlag.measurableSet_allValuesInClosed
    (E := ℝ) (K := Set.Icc 0 1) isClosed_Icc
  have hF : @Measurable C(ℝ≥0, ℝ) _ (borel _) (@borel _ (averagedHalfLineTopology ℝ))
      (HalfLineCadlag.ofContinuous (E := ℝ)) :=
    @Continuous.borel_measurable _ _ _ (averagedHalfLineTopology ℝ) _ continuous_halfLineOfContinuous
  change ((P : Measure C(ℝ≥0, ℝ)).map HalfLineCadlag.ofContinuous)
    {p : HalfLineCadlag ℝ | ∀ t, p.val t ∈ Set.Icc 0 1}ᶜ = 0
  rw [Measure.map_apply hF (cylindrical_le_averagedHalfLineBorel _ hSect.compl)]
  exact ae_iff.mp hP.mem

theorem continuousLaw_halfLineJ1_unique_of_rational_fdd
    (P : ProbabilityMeasure C(ℝ≥0, ℝ)) (Q : ProbabilityMeasure (HalfLineCadlag ℝ))
    (h : ∀ I : Finset ℚ,
      (continuousLaw_halfLineJ1 P).toMeasure.map (fun p (i : I) => p.rationalCoordinates i.val) =
        Q.toMeasure.map (fun p (i : I) => p.rationalCoordinates i.val)) :
    continuousLaw_halfLineJ1 P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  exact eq_of_same_borel_rational_fdd_of_continuous_support
    (continuousLaw_halfLineJ1_continuous_support P) h

end Rhone.Diffusion
