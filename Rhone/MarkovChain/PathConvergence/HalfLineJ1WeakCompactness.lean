/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LogComplete
public import Rhone.Probability.Skorokhod.WindowRegularity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Weak compactness of probability laws on half-line J1 -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

theorem tendsto_probabilityMeasure_map_of_ae_continuousAt
    {X Y I : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {l : Filter I} [l.IsCountablyGenerated] {p : I → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    {f : X → Y} (h : Tendsto p l (𝓝 q)) (hf : Measurable f)
    (hc : ∀ᵐ x ∂(q : Measure X), ContinuousAt f x) :
    Tendsto (fun i => (p i).map f) l (𝓝 (q.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let A := f ⁻¹' F
  have hmap (ν : ProbabilityMeasure X) :
      (ν.map f : Measure Y) F = (ν : Measure X) A :=
    Measure.map_apply hf hF.measurableSet
  simp_rw [hmap]
  have hl : l.limsup (fun i => (p i : Measure X) A) ≤
      l.limsup (fun i => (p i : Measure X) (closure A)) := by
    exact Filter.limsup_le_limsup (Eventually.of_forall fun _ => measure_mono subset_closure)
  refine hl.trans ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure).trans ?_)
  apply measure_mono_ae
  filter_upwards [hc] with x hx hcl
  by_contra hn
  have hnhd : f ⁻¹' Fᶜ ∈ 𝓝 x := hx (hF.isOpen_compl.mem_nhds hn)
  obtain ⟨z,hz,hza⟩ := mem_closure_iff_nhds.mp hcl _ hnhd
  exact hz hza

theorem continuous_averagedHalfLine_eval_zero {E : Type*} [MetricSpace E] :
    @Continuous _ _ (averagedHalfLineTopology E) _ (HalfLineCadlag.eval (E := E) 0) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  let : FirstCountableTopology (HalfLineCadlag E) := firstCountable_averagedHalfLineTopology E
  apply continuous_iff_continuousAt.mpr
  intro p
  let bad : Set ℝ := (fun t : ℝ≥0 => (t : ℝ)) '' {t | ¬ ContinuousAt p.val t}
  have hb : bad.Countable := (countable_not_continuousAt_of_rightContinuous
    p.property.isRightContinuous).image _
  obtain ⟨s,hs,hsg⟩ : ∃ s ∈ Set.Ioo (1 : ℝ) 2, s ∉ bad := by
    by_contra! hn
    have h := Cardinal.Real.Ioo_countable_iff.mp (hb.mono hn)
    norm_num at h
  have hs0 : 0 < s := zero_lt_one.trans hs.1
  have hc : ContinuousAt p.val ⟨s,hs0.le⟩ := by
    by_contra hn
    exact hsg ⟨⟨s,hs0.le⟩,hn,rfl⟩
  exact (continuous_skorokhod_eval_zero hs0.le).continuousAt.comp
    (continuousAt_averagedHalfLine_restrict hs0 hc)

section PathSpace
variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]

noncomputable local instance (priority := 2000) : MetricSpace (HalfLineCadlag E) :=
  averagedLogHalfLineMetric E
noncomputable local instance (priority := 2000) : UniformSpace (HalfLineCadlag E) :=
  (averagedLogHalfLineMetric E).toPseudoMetricSpace.toUniformSpace
noncomputable local instance (priority := 2000) : TopologicalSpace (HalfLineCadlag E) :=
  (averagedLogHalfLineUniformity E).toTopologicalSpace
noncomputable local instance : MeasurableSpace (HalfLineCadlag E) :=
  @borel _ (averagedHalfLineTopology E)
local instance : BorelSpace (HalfLineCadlag E) := by
  constructor
  change @borel _ (averagedHalfLineTopology E) = @borel _ (averagedLogHalfLineUniformity E).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]
local instance : CompleteSpace (HalfLineCadlag E) := completeSpace_averagedLogHalfLineMetric
local instance : SeparableSpace (HalfLineCadlag E) := by
  change @SeparableSpace (HalfLineCadlag E) (averagedLogHalfLineUniformity E).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]
  exact separableSpace_averagedHalfLineTopology E

theorem halfLineJ1_isCompact_closure_iff_tight (S : Set (ProbabilityMeasure (HalfLineCadlag E))) :
    IsCompact (closure S) ↔
      IsTightMeasureSet {μ : Measure (HalfLineCadlag E) | ∃ ν ∈ S, (ν : Measure _) = μ} := by
  constructor
  · exact isTightMeasureSet_of_isCompact_closure
  · exact isCompact_closure_of_isTightMeasureSet

theorem halfLineJ1_exists_weakly_convergent_subseq (p : ℕ → ProbabilityMeasure (HalfLineCadlag E))
    (h : IsTightMeasureSet (Set.range (fun n => (p n : Measure (HalfLineCadlag E))))) :
    ∃ q : ProbabilityMeasure (HalfLineCadlag E), ∃ k : ℕ → ℕ,
      StrictMono k ∧ Tendsto (p ∘ k) atTop (𝓝 q) := by
  have heq : {μ : Measure (HalfLineCadlag E) | ∃ ν ∈ Set.range p, (ν : Measure _) = μ} =
      Set.range fun n => (p n : Measure (HalfLineCadlag E)) := by
    ext μ
    constructor
    · rintro ⟨ν,⟨n,rfl⟩,hμ⟩
      exact ⟨n,hμ⟩
    · rintro ⟨n,rfl⟩
      exact ⟨p n,⟨n,rfl⟩,rfl⟩
  have hc := (halfLineJ1_isCompact_closure_iff_tight (Set.range p)).mpr (heq.symm ▸ h)
  obtain ⟨q,_,k,hk,hlim⟩ := hc.tendsto_subseq (fun n => subset_closure ⟨n,rfl⟩)
  exact ⟨q,k,hk,hlim⟩

theorem halfLineJ1_tendsto_of_tight_of_unique_subseq
    (p : ℕ → ProbabilityMeasure (HalfLineCadlag E)) (q : ProbabilityMeasure (HalfLineCadlag E))
    (h : IsTightMeasureSet (Set.range (fun n => (p n : Measure (HalfLineCadlag E)))))
    (hu : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ w : ProbabilityMeasure (HalfLineCadlag E),
      Tendsto (p ∘ k) atTop (𝓝 w) → w = q) :
    Tendsto p atTop (𝓝 q) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  have h' : IsTightMeasureSet (Set.range (fun n => (p (k n) : Measure (HalfLineCadlag E)))) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr (fun ε hε => by
      obtain ⟨K,hK,hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε hε
      refine ⟨K,hK,?_⟩
      rintro _ ⟨n,rfl⟩
      exact hbound _ ⟨k n,rfl⟩)
  obtain ⟨w,j,hj,hlim⟩ := halfLineJ1_exists_weakly_convergent_subseq (p ∘ k) h'
  exact ⟨j,hu (k ∘ j) (hk.comp hj.tendsto_atTop) w hlim ▸ hlim⟩

end PathSpace
end Rhone.MarkovChain
