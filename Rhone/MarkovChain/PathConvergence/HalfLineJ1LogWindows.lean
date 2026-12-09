/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1Metric
public import Rhone.MarkovChain.PathConvergence.SkorokhodLogClockEquivalence

/-! # Averaged complete-compact costs for half-line J1 -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped ENNReal NNReal Uniformity

variable {T : ℝ} {E : Type*} [MetricSpace E]

noncomputable def logStoppedCost (hT : 0 ≤ T) (f g : D T E) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (compactJ1LogDist (stopAt f (cutoffOfReal hT r))
    (stopAt g (cutoffOfReal hT r))))

theorem measurable_logStoppedCost (hT : 0 ≤ T) (f g : D T E) :
    Measurable (logStoppedCost hT f g) := by
  have hr : IsRightContinuous (fun a => compactJ1LogDist (stopAt f a) (stopAt g a)) := by
    intro a
    let M : MetricSpace (D T E) := compactJ1LogMetric hT
    have h (p : D T E) : Tendsto (stopAt p) (𝓝[>] a)
        (@nhds _ M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (stopAt p a)) := by
      rw [compactJ1LogMetric_topology]
      exact rightContinuous_stopAt p a
    exact @Filter.Tendsto.dist _ _ M.toPseudoMetricSpace _ _ _ _ _ (h f) (h g)
  have hc : Continuous (cutoffOfReal hT) :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  exact (measurable_const.min ((measurable_of_cutoff_rightContinuous hT hr).comp
    hc.measurable)).ennreal_ofReal

noncomputable def logCostIntegral (hT : 0 ≤ T) (f g : D T E) : ℝ≥0∞ :=
  ∫⁻ r in Set.Icc 0 T, logStoppedCost hT f g r

theorem logStoppedCost_le_one (hT : 0 ≤ T) (f g : D T E) (r : ℝ) :
    logStoppedCost hT f g r ≤ 1 :=
  (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)

theorem logCostIntegral_ne_top (hT : 0 ≤ T) (f g : D T E) :
    logCostIntegral hT f g ≠ ⊤ := by
  have h : logCostIntegral hT f g ≤ ∫⁻ _ : ℝ in Set.Icc 0 T, 1 :=
    lintegral_mono (logStoppedCost_le_one hT f g)
  exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) h

noncomputable def averagedLogStoppedDist (hT : 0 ≤ T) (f g : D T E) : ℝ :=
  (logCostIntegral hT f g).toReal

theorem averagedLogStoppedDist_self (hT : 0 ≤ T) (f : D T E) :
    averagedLogStoppedDist hT f f = 0 := by
  simp [averagedLogStoppedDist, logCostIntegral, logStoppedCost, compactJ1LogDist_self]

theorem averagedLogStoppedDist_comm (hT : 0 ≤ T) (f g : D T E) :
    averagedLogStoppedDist hT f g = averagedLogStoppedDist hT g f := by
  unfold averagedLogStoppedDist logCostIntegral logStoppedCost
  congr 1
  apply lintegral_congr
  intro r
  rw [compactJ1LogDist_comm]

theorem averagedLogStoppedDist_triangle (hT : 0 ≤ T) (f g k : D T E) :
    averagedLogStoppedDist hT f k ≤ averagedLogStoppedDist hT f g + averagedLogStoppedDist hT g k := by
  have hnon (p q : D T E) : 0 ≤ compactJ1LogDist p q :=
    @dist_nonneg (D T E) (compactJ1LogMetric hT).toPseudoMetricSpace p q
  have hle : logCostIntegral hT f k ≤ logCostIntegral hT f g + logCostIntegral hT g k := by
    simp only [logCostIntegral, ← lintegral_add_left (measurable_logStoppedCost hT f g)]
    apply lintegral_mono
    intro r
    dsimp only [logStoppedCost]
    rw [← ENNReal.ofReal_add (le_min zero_le_one (hnon _ _)) (le_min zero_le_one (hnon _ _))]
    apply ENNReal.ofReal_le_ofReal
    let a := cutoffOfReal hT r
    change min 1 (compactJ1LogDist (stopAt f a) (stopAt k a)) ≤
      min 1 (compactJ1LogDist (stopAt f a) (stopAt g a)) +
      min 1 (compactJ1LogDist (stopAt g a) (stopAt k a))
    by_cases hf : compactJ1LogDist (stopAt f a) (stopAt g a) ≤ 1
    · rw [min_eq_right hf]
      by_cases hg : compactJ1LogDist (stopAt g a) (stopAt k a) ≤ 1
      · rw [min_eq_right hg]
        exact (min_le_right _ _).trans (compactJ1LogDist_triangle _ _ _)
      · rw [min_eq_left (le_of_not_ge hg)]
        linarith [min_le_left 1 (compactJ1LogDist (stopAt f a) (stopAt k a)), hnon (stopAt f a) (stopAt g a)]
    · rw [min_eq_left (le_of_not_ge hf)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one (hnon _ _)))
  unfold averagedLogStoppedDist
  rw [← ENNReal.toReal_add (logCostIntegral_ne_top hT f g) (logCostIntegral_ne_top hT g k)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨logCostIntegral_ne_top hT f g, logCostIntegral_ne_top hT g k⟩) hle

theorem averagedStoppedDist_le_averagedLogStoppedDist (hT : 0 ≤ T) (f g : D T E) :
    averagedStoppedDist hT f g ≤ averagedLogStoppedDist hT f g := by
  apply ENNReal.toReal_mono (logCostIntegral_ne_top hT f g)
  exact lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_min_left _
    (j1Dist_le_compactJ1LogDist hT (stopAt f (cutoffOfReal hT r)) _))

@[instance_reducible]
noncomputable def averagedLogStoppedPseudoMetric (hT : 0 ≤ T) : PseudoMetricSpace (D T E) where
  dist := averagedLogStoppedDist hT
  dist_self := averagedLogStoppedDist_self hT
  dist_comm := averagedLogStoppedDist_comm hT
  dist_triangle := averagedLogStoppedDist_triangle hT

theorem tendsto_averagedLogStoppedDist_of_ae {I : Type*} {l : Filter I}
    [l.IsCountablyGenerated] (hT : 0 ≤ T) (f : I → D T E) (g : D T E)
    (h : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
      Tendsto (fun i => stopAt (f i) (cutoffOfReal hT r)) l
        (𝓝 (stopAt g (cutoffOfReal hT r)))) :
    Tendsto (fun i => averagedLogStoppedDist hT (f i) g) l (𝓝 0) := by
  have hlim : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), Tendsto
      (fun i => logStoppedCost hT (f i) g r) l (𝓝 0) := by
    filter_upwards [h] with r hr
    have hr' : Tendsto (fun i => stopAt (f i) (cutoffOfReal hT r)) l
        (@nhds _ (compactJ1LogMetric hT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (stopAt g (cutoffOfReal hT r))) := by
      rw [compactJ1LogMetric_topology]
      exact hr
    have hh := (@tendsto_iff_dist_tendsto_zero (D T E) I
      (compactJ1LogMetric hT).toPseudoMetricSpace _ _ _).mp hr'
    change Tendsto (fun i => compactJ1LogDist (stopAt (f i) (cutoffOfReal hT r))
      (stopAt g (cutoffOfReal hT r))) l (𝓝 0) at hh
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).min hh
    simpa [logStoppedCost, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm
  have hbound : ∀ᶠ i in l, ∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
      logStoppedCost hT (f i) g r ≤ (1 : ℝ≥0∞) :=
    Eventually.of_forall fun i => Eventually.of_forall (logStoppedCost_le_one hT (f i) g)
  have hdom : Tendsto (fun i => logCostIntegral hT (f i) g) l (𝓝 0) := by
    simpa only [logCostIntegral,lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ≥0∞))
        (Eventually.of_forall fun i => measurable_logStoppedCost hT (f i) g)
        hbound (by simp [Real.volume_Icc]) hlim
  simpa only [averagedLogStoppedDist,ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdom

@[instance_reducible]
noncomputable def averagedLogHalfLineUniformity (E : Type*) [MetricSpace E] :
    UniformSpace (HalfLineCadlag E) :=
  ⨅ n : ℕ, UniformSpace.comap (fun p : HalfLineCadlag E => p.restrict (windowEnd n))
    (averagedLogStoppedPseudoMetric (E := E) (windowEnd_pos n).le).toUniformSpace

theorem tendsto_averagedLogHalfLine_iff {I : Type*} {l : Filter I}
    {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} :
    Tendsto f l (@nhds _ (averagedLogHalfLineUniformity E).toTopologicalSpace g) ↔
      ∀ n : ℕ, Tendsto (fun i => averagedLogStoppedDist (windowEnd_pos n).le
        ((f i).restrict (windowEnd n)) (g.restrict (windowEnd n))) l (𝓝 0) := by
  rw [averagedLogHalfLineUniformity, UniformSpace.toTopologicalSpace_iInf, nhds_iInf, tendsto_iInf]
  apply forall_congr'
  intro n
  let M : PseudoMetricSpace (D (windowEnd n) E) := averagedLogStoppedPseudoMetric (windowEnd_pos n).le
  rw [@nhds_induced (D (windowEnd n) E) _ M.toUniformSpace.toTopologicalSpace, tendsto_comap_iff]
  exact @tendsto_iff_dist_tendsto_zero (D (windowEnd n) E) I M _ _ _

theorem averagedLogHalfLine_tendsto_iff {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} :
    Tendsto f l (@nhds _ (averagedLogHalfLineUniformity E).toTopologicalSpace g) ↔
      Tendsto f l (@nhds _ (averagedHalfLineTopology E) g) := by
  rw [tendsto_averagedLogHalfLine_iff]
  constructor
  · intro h
    apply tendsto_averagedHalfLineTopology_iff.mpr
    intro n
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun i => averagedStoppedDist_le_averagedLogStoppedDist (windowEnd_pos n).le
        ((f i).restrict (windowEnd n)) (g.restrict (windowEnd n))) (h n)
  · intro h n
    let H := windowEnd n
    have hH : 0 ≤ H := (windowEnd_pos n).le
    apply tendsto_averagedLogStoppedDist_of_ae
    let bad : Set ℝ := (fun t : NNReal => (t : ℝ)) '' {t | ¬ ContinuousAt g.val t}
    have hb : bad.Countable := (countable_not_continuousAt_of_rightContinuous
      g.property.isRightContinuous).image _
    have hgood : ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), r ∉ bad :=
      ae_iff.mpr (by simp only [not_not]; exact hb.measure_zero _)
    have hpos : ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), r ∈ Set.Ioc (0 : ℝ) H := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hgood,hpos] with r hr hrpos
    have hg : ContinuousAt g.val ⟨r,hrpos.1.le⟩ := by
      by_contra hc
      exact hr ⟨⟨r,hrpos.1.le⟩,hc,rfl⟩
    have heq : cutoffOfReal hH r = ⟨r,hrpos.1.le,hrpos.2⟩ := by
      apply Subtype.ext
      change max 0 (min r H) = r
      rw [min_eq_left hrpos.2,max_eq_right hrpos.1.le]
    rw [heq]
    apply tendsto_stopAt_of_tendsto_restrict hrpos.1.le hrpos.2
    have hf : (fun i => skorokhodHorizonRestrict hrpos.2 ((f i).restrict H)) =
        (fun i => (f i).restrict r) := funext fun i => restrict_restrict (f i) hrpos.2
    rw [hf,restrict_restrict g hrpos.2]
    exact tendsto_compactCut_of_averagedHalfLine h hrpos.1 hg

theorem averagedLogHalfLineUniformity_countable (E : Type*) [MetricSpace E] :
    (𝓤[averagedLogHalfLineUniformity E]).IsCountablyGenerated := by
  rw [averagedLogHalfLineUniformity, iInf_uniformity]
  let J (n : ℕ) := UniformSpace.comap (fun p : HalfLineCadlag E => p.restrict (windowEnd n))
    (averagedLogStoppedPseudoMetric (E := E) (windowEnd_pos n).le).toUniformSpace
  change (⨅ n : ℕ, 𝓤[J n]).IsCountablyGenerated
  let inst (n : ℕ) : (𝓤[J n]).IsCountablyGenerated := by
    let M := averagedLogStoppedPseudoMetric (E := E) (windowEnd_pos n).le
    let hM : (𝓤[M.toUniformSpace]).IsCountablyGenerated :=
      isCountablyGenerated_of_seq ⟨_, (@Metric.uniformity_basis_dist_inv_nat_succ
        (D (windowEnd n) E) M).eq_iInf⟩
    exact @Filter.comap.isCountablyGenerated _ _ _ hM _
  exact @Filter.iInf.isCountablyGenerated _ _ _ _ inst

theorem averagedLogHalfLineUniformity_topology (E : Type*) [MetricSpace E] :
    (averagedLogHalfLineUniformity E).toTopologicalSpace = averagedHalfLineTopology E := by
  let U := averagedLogHalfLineUniformity E
  let t₁ := U.toTopologicalSpace
  let t₂ := averagedHalfLineTopology E
  apply TopologicalSpace.ext_nhds
  intro g
  have hc₁ : (@nhds _ t₁ g).IsCountablyGenerated := by
    rw [@nhds_eq_comap_uniformity _ U]
    exact @Filter.comap.isCountablyGenerated _ _ _ (averagedLogHalfLineUniformity_countable E) _
  have hc₂ : (@nhds _ t₂ g).IsCountablyGenerated :=
    (firstCountable_averagedHalfLineTopology E).nhds_generated_countable g
  have h₁ : Tendsto id (@nhds _ t₁ g) (@nhds _ t₁ g) := tendsto_id
  have h₂ : Tendsto id (@nhds _ t₂ g) (@nhds _ t₂ g) := tendsto_id
  exact le_antisymm (tendsto_id'.mp (averagedLogHalfLine_tendsto_iff.mp h₁))
    (tendsto_id'.mp (averagedLogHalfLine_tendsto_iff.mpr h₂))

@[instance_reducible]
noncomputable def averagedLogHalfLineMetric (E : Type*) [MetricSpace E] :
    MetricSpace (HalfLineCadlag E) := by
  let : UniformSpace (HalfLineCadlag E) := averagedLogHalfLineUniformity E
  let : (𝓤 (HalfLineCadlag E)).IsCountablyGenerated := averagedLogHalfLineUniformity_countable E
  let h0 : @T0Space (HalfLineCadlag E) (averagedLogHalfLineUniformity E).toTopologicalSpace := by
    rw [averagedLogHalfLineUniformity_topology]
    let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
    let : T2Space (HalfLineCadlag E) := t2Space_averagedHalfLineTopology E
    infer_instance
  exact @UniformSpace.metricSpace (HalfLineCadlag E) _ _ h0

end Rhone.MarkovChain
