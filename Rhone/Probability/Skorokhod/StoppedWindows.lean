/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1ContinuousLimit
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Continuity in a compact Skorokhod stopping horizon -/

@[expose] public section

namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
open Filter Topology MeasureTheory

variable {T : ℝ} {E : Type*}

theorem min_cut_cadlag [TopologicalSpace E] (f : D T E)
    (cut : Set.Icc (0 : ℝ) T) : IsCadlag (fun s => f (min s cut)) := by
  constructor
  · intro a
    change Tendsto (fun s => f (min s cut)) (𝓝[>] a) (𝓝 (f (min a cut)))
    by_cases ha : a < cut
    · have hf : Tendsto f (𝓝[>] a) (𝓝 (f a)) := (isCadlag f).isRightContinuous a
      rw [min_eq_left ha.le]
      exact hf.congr' ((show ∀ᶠ s in 𝓝[>] a, s < cut from nhdsWithin_le_nhds (gt_mem_nhds ha)).mono fun s hs =>
        (congrArg f (min_eq_left hs.le)).symm)
    · have hca := le_of_not_gt ha
      rw [min_eq_right hca]
      exact tendsto_const_nhds.congr'
        ((show ∀ᶠ s in 𝓝[>] a, a < s from self_mem_nhdsWithin).mono fun s hs =>
          (congrArg f (min_eq_right (hca.trans hs.le))).symm)
  · intro a
    by_cases ha : a ≤ cut
    · obtain ⟨y,hy⟩ := (isCadlag f).tendsto_nhdsLT a
      exact ⟨y, hy.congr' ((show ∀ᶠ s in 𝓝[<] a, s < a from self_mem_nhdsWithin).mono fun s hs =>
        (congrArg f (min_eq_left (hs.le.trans ha))).symm)⟩
    · have hca : cut < a := lt_of_not_ge ha
      exact ⟨f cut, tendsto_const_nhds.congr'
        ((show ∀ᶠ s in 𝓝[<] a, cut < s from nhdsWithin_le_nhds (lt_mem_nhds hca)).mono fun s hs =>
          (congrArg f (min_eq_right hs.le)).symm)⟩

noncomputable def stopAt [TopologicalSpace E]
    (f : D T E) (cut : Set.Icc (0 : ℝ) T) : D T E :=
  ⟨fun s => f (min s cut), min_cut_cadlag f cut⟩

@[simp] theorem stopAt_apply [TopologicalSpace E]
    (f : D T E) (cut s : Set.Icc (0 : ℝ) T) :
    stopAt f cut s = f (min s cut) := rfl

private theorem stopped_state_dist_le [MetricSpace E] (f : D T E)
    (a b : Set.Icc (0 : ℝ) T) {ε : ℝ} (hε : 0 ≤ ε)
    (hlocal : ∀ u ∈ Set.Icc (min a b) (max a b), dist (f u) (f a) ≤ ε / 2) :
    dist (stopAt f b) (stopAt f a) ≤ ε := by
  have hne : Nonempty (Set.Icc (0 : ℝ) T) := ⟨a⟩
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun s => ?_)
  simp only [stopAt_apply]
  by_cases hs : s ≤ min a b
  · rw [min_eq_left (hs.trans (min_le_right _ _)), min_eq_left (hs.trans (min_le_left _ _)),
      dist_self]
    exact hε
  · have ha : min s a ∈ Set.Icc (min a b) (max a b) :=
      ⟨le_min (le_of_not_ge hs) (min_le_left _ _), (min_le_right _ _).trans (le_max_left _ _)⟩
    have hb : min s b ∈ Set.Icc (min a b) (max a b) :=
      ⟨le_min (le_of_not_ge hs) (min_le_right _ _), (min_le_right _ _).trans (le_max_right _ _)⟩
    calc
      dist (f (min s b)) (f (min s a)) ≤
          dist (f (min s b)) (f a) + dist (f a) (f (min s a)) := dist_triangle _ _ _
      _ ≤ ε := by rw [dist_comm (f a)]; linarith [hlocal _ ha, hlocal _ hb]

theorem rightContinuous_stopAt [MetricSpace E] (f : D T E) :
    IsRightContinuous (stopAt f) := by
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcont : Tendsto f (𝓝[>] a) (𝓝 (f a)) := (isCadlag f).isRightContinuous a
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 4) (by positivity)
  have hnear : ∀ᶠ b in 𝓝[>] a, dist b a < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)
  filter_upwards [hnear, (self_mem_nhdsWithin : Set.Ioi a ∈ 𝓝[>] a)] with b hb hab
  apply (stopped_state_dist_le f a b (show 0 ≤ ε / 2 by positivity) ?_).trans_lt (by linarith)
  intro u hu
  have hab' : a ≤ b := le_of_lt hab
  rw [min_eq_left hab', max_eq_right hab'] at hu
  rcases hu.1.eq_or_lt with he | hau
  · subst u
    rw [dist_self]
    positivity
  · have hh : dist (f u) (f a) < ε / 4 := hd hau ?_
    · linarith
    have hdu : dist u a ≤ dist b a := by
      change |(u : ℝ) - a| ≤ |(b : ℝ) - a|
      rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ u from hu.1)), abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab.le))]
      exact sub_le_sub_right (show (u : ℝ) ≤ b from hu.2) _
    exact hdu.trans_lt hb

theorem continuousAt_stopAt [MetricSpace E] (f : D T E)
    {a : Set.Icc (0 : ℝ) T} (ha : ContinuousAt f a) :
    ContinuousAt (stopAt f) a := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ha (ε / 4) (by positivity)
  filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
  apply (stopped_state_dist_le f a b (show 0 ≤ ε / 2 by positivity) ?_).trans_lt (by linarith)
  intro u hu
  have hh : dist (f u) (f a) < ε / 4 := hd ?_
  · linarith
  have hdu : dist u a ≤ dist b a := by
    change |(u : ℝ) - a| ≤ |(b : ℝ) - a|
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ u from hu.1)), abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))]
      exact sub_le_sub_right (show (u : ℝ) ≤ b from hu.2) _
    · rw [min_eq_right hba, max_eq_left hba] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr (show (u : ℝ) ≤ a from hu.2)), abs_of_nonpos (sub_nonpos.mpr (show (b : ℝ) ≤ a from hba))]
      exact neg_le_neg (sub_le_sub_right (show (b : ℝ) ≤ u from hu.1) _)
  exact hdu.trans_lt hb

theorem measurable_of_cutoff_rightContinuous {M : Type*}
    [TopologicalSpace M] [TopologicalSpace.PseudoMetrizableSpace M] [MeasurableSpace M] [BorelSpace M]
    (hT : 0 ≤ T) {F : Set.Icc (0 : ℝ) T → M} (hF : IsRightContinuous F) : Measurable F := by
  let A := Set.Icc (0 : ℝ) T
  let step (n : ℕ) : ℝ := (n : ℝ) + 1
  have hstep (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  let q (n k : ℕ) : A := ⟨min T ((k + 1 : ℕ) / step n),
    le_min hT (by positivity), min_le_left _ _⟩
  let r (n : ℕ) (a : A) : A := q n ⌊(a : ℝ) * step n⌋₊
  have hrs (n : ℕ) : Measurable (fun a : A => F (r n a)) := by
    exact (Measurable.of_discrete (f := fun k => F (q n k))).comp
      (Nat.measurable_floor.comp (continuous_subtype_val.mul continuous_const).measurable)
  apply measurable_of_tendsto_metrizable (fun n => hrs n)
  apply tendsto_pi_nhds.mpr
  intro a
  have hle (n : ℕ) : a ≤ r n a := by
    change (a : ℝ) ≤ min T ((⌊(a : ℝ) * step n⌋₊ + 1 : ℕ) / step n)
    apply le_min a.property.2
    apply (le_div_iff₀ (hstep n)).mpr
    exact_mod_cast (Nat.lt_floor_add_one ((a : ℝ) * step n)).le
  have huv (n : ℕ) : dist (r n a) a ≤ 1 / step n := by
    change |min T ((⌊(a : ℝ) * step n⌋₊ + 1 : ℕ) / step n) - (a : ℝ)| ≤ _
    have hreal : (a : ℝ) ≤ (r n a : ℝ) := hle n
    rw [abs_of_nonneg (sub_nonneg.mpr hreal)]
    have hfloor := Nat.floor_le (mul_nonneg a.property.1 (hstep n).le)
    have hu : ((⌊(a : ℝ) * step n⌋₊ + 1 : ℕ) : ℝ) / step n ≤ (a : ℝ) + 1 / step n := by
      apply (div_le_iff₀ (hstep n)).2
      rw [add_mul, div_mul_cancel₀ _ (hstep n).ne']
      push_cast
      linarith
    exact (sub_le_sub_right ((min_le_right _ _).trans hu) _).trans_eq (by ring)
  have ht : Tendsto (fun n => r n a) atTop (𝓝[≥] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, Eventually.of_forall hle⟩
    exact squeeze_zero (fun _ => dist_nonneg) huv
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont : ContinuousWithinAt F (Set.Ici a) a := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    exact hF a
  exact hcont.tendsto.comp ht

theorem measurable_stopAt [MetricSpace E] [MeasurableSpace (D T E)] [BorelSpace (D T E)]
    (hT : 0 ≤ T) (f : D T E) : Measurable (stopAt f) :=
  measurable_of_cutoff_rightContinuous hT (rightContinuous_stopAt f)

open scoped ENNReal

def cutoffOfReal {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min r T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private theorem continuous_cutoffOfReal {T : ℝ} (hT : 0 ≤ T) :
    Continuous (cutoffOfReal hT) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

noncomputable def stoppedCost [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (dist (stopAt f (cutoffOfReal hT r)) (stopAt g (cutoffOfReal hT r))))

theorem measurable_stoppedCost [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    Measurable (stoppedCost hT f g) := by
  have hr : IsRightContinuous (fun a => dist (stopAt f a) (stopAt g a)) := by
    intro a
    exact (rightContinuous_stopAt f a).dist (rightContinuous_stopAt g a)
  exact (measurable_const.min ((measurable_of_cutoff_rightContinuous hT hr).comp
    (continuous_cutoffOfReal hT).measurable)).ennreal_ofReal

noncomputable def costIntegral [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) : ℝ≥0∞ :=
  ∫⁻ r in Set.Icc 0 T, stoppedCost hT f g r

theorem costIntegral_ne_top [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    costIntegral hT f g ≠ ⊤ := by
  have h : costIntegral hT f g ≤ ∫⁻ _ : ℝ in Set.Icc 0 T, 1 := by
    apply lintegral_mono
    intro r
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
  exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) h

noncomputable def averagedStoppedDist [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) : ℝ :=
  (costIntegral hT f g).toReal

theorem averagedStoppedDist_self [MetricSpace E] (hT : 0 ≤ T) (f : D T E) :
    averagedStoppedDist hT f f = 0 := by
  simp [averagedStoppedDist, costIntegral, stoppedCost]

theorem averagedStoppedDist_comm [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    averagedStoppedDist hT f g = averagedStoppedDist hT g f := by
  simp only [averagedStoppedDist, costIntegral, stoppedCost, dist_comm]

theorem averagedStoppedDist_triangle [MetricSpace E] (hT : 0 ≤ T) (f g k : D T E) :
    averagedStoppedDist hT f k ≤ averagedStoppedDist hT f g + averagedStoppedDist hT g k := by
  have hle : costIntegral hT f k ≤ costIntegral hT f g + costIntegral hT g k := by
    rw [costIntegral, costIntegral, costIntegral, ← lintegral_add_left (measurable_stoppedCost hT f g)]
    apply lintegral_mono
    intro r
    dsimp only [stoppedCost]
    rw [← ENNReal.ofReal_add (le_min zero_le_one dist_nonneg) (le_min zero_le_one dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    let a := cutoffOfReal hT r
    by_cases hf : dist (stopAt f a) (stopAt g a) ≤ 1
    · rw [min_eq_right hf]
      by_cases hg : dist (stopAt g a) (stopAt k a) ≤ 1
      · rw [min_eq_right hg]
        exact (min_le_right _ _).trans (dist_triangle _ _ _)
      · rw [min_eq_left (le_of_not_ge hg)]
        linarith [min_le_left 1 (dist (stopAt f a) (stopAt k a)),
          (show 0 ≤ dist (stopAt f a) (stopAt g a) from dist_nonneg)]
    · rw [min_eq_left (le_of_not_ge hf)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
  unfold averagedStoppedDist
  rw [← ENNReal.toReal_add (costIntegral_ne_top hT f g) (costIntegral_ne_top hT g k)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨costIntegral_ne_top hT f g, costIntegral_ne_top hT g k⟩) hle

theorem tendsto_averagedStoppedDist_of_ae_window_convergence [MetricSpace E] {I : Type*}
    {l : Filter I} [l.IsCountablyGenerated] (hT : 0 ≤ T) (f : I → D T E) (g : D T E)
    (h : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
      Tendsto (fun i => stopAt (f i) (cutoffOfReal hT r)) l
        (𝓝 (stopAt g (cutoffOfReal hT r)))) :
    Tendsto (fun i => averagedStoppedDist hT (f i) g) l (𝓝 0) := by
  have hlim : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), Tendsto
      (fun i => stoppedCost hT (f i) g r) l (𝓝 0) := by
    filter_upwards [h] with r hr
    have hh := tendsto_iff_dist_tendsto_zero.mp hr
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).min hh
    simpa [stoppedCost, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm
  have hbound : ∀ᶠ i in l, ∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
      stoppedCost hT (f i) g r ≤ (1 : ℝ≥0∞) :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
  have hdom : Tendsto (fun i => costIntegral hT (f i) g) l (𝓝 0) := by
    simpa only [costIntegral, lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ≥0∞))
        (Eventually.of_forall fun i => measurable_stoppedCost hT (f i) g)
        hbound (by simp [Real.volume_Icc]) hlim
  simpa [averagedStoppedDist, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdom

theorem eq_at_lt_of_averagedStoppedDist_eq_zero [MetricSpace E] (hT : 0 ≤ T)
    {f g : D T E} (hfg : averagedStoppedDist hT f g = 0)
    (a : Set.Icc (0 : ℝ) T) (ha : (a : ℝ) < T) : f a = g a := by
  have he : costIntegral hT f g = 0 := by
    by_contra hne
    have hp := ENNReal.toReal_pos hne (costIntegral_ne_top hT f g)
    exact (ne_of_gt hp) hfg
  have hae := (lintegral_eq_zero_iff (measurable_stoppedCost hT f g)).mp he
  by_contra hne
  have hsub : Set.Ioo (a : ℝ) T ⊆ {r | ¬ stoppedCost hT f g r = 0} := by
    intro r hr
    have hac : a ≤ cutoffOfReal hT r := by
      change (a : ℝ) ≤ max 0 (min r T)
      exact (le_min hr.1.le ha.le).trans (le_max_right _ _)
    have hpath : stopAt f (cutoffOfReal hT r) ≠ stopAt g (cutoffOfReal hT r) := by
      intro h
      apply hne
      simpa only [stopAt_apply, min_eq_left hac] using congrArg (fun p : D T E => p a) h
    exact (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (dist_pos.mpr hpath))).ne'
  have hzero : (volume.restrict (Set.Icc 0 T)) (Set.Ioo (a : ℝ) T) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp hae)) zero_le
  have hinside : Set.Ioo (a : ℝ) T ⊆ Set.Icc 0 T := fun r hr =>
    ⟨a.property.1.trans hr.1.le, hr.2.le⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hinside,
    Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne' hzero

theorem averagedStoppedDist_eq_zero_iff [MetricSpace E] (hT : 0 ≤ T) (f g : D T E) :
    averagedStoppedDist hT f g = 0 ↔
      ∀ a : Set.Icc (0 : ℝ) T, (a : ℝ) < T → f a = g a := by
  refine ⟨fun h => eq_at_lt_of_averagedStoppedDist_eq_zero hT h, ?_⟩
  intro h
  have he : costIntegral hT f g = 0 := by
    unfold costIntegral
    rw [← restrict_Ico_eq_restrict_Icc]
    apply (lintegral_eq_zero_iff (measurable_stoppedCost hT f g)).mpr
    have hmem : ∀ᵐ r ∂volume.restrict (Set.Ico 0 T), r ∈ Set.Ico (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Ico
    filter_upwards [hmem] with r hr
    have ha : (cutoffOfReal hT r : ℝ) < T := by
      change max 0 (min r T) < T
      rw [min_eq_left hr.2.le, max_eq_right hr.1]
      exact hr.2
    have hstop : stopAt f (cutoffOfReal hT r) = stopAt g (cutoffOfReal hT r) := by
      ext a
      simp only [stopAt_apply]
      apply h
      exact (show (min a (cutoffOfReal hT r) : Set.Icc (0 : ℝ) T).val ≤
        (cutoffOfReal hT r : ℝ) from min_le_right _ _).trans_lt ha
    simp [stoppedCost, hstop]
  simp [averagedStoppedDist, he]

@[instance_reducible]
noncomputable def averagedStoppedPseudoMetric [MetricSpace E]
    (hT : 0 ≤ T) : PseudoMetricSpace (D T E) where
  dist := averagedStoppedDist hT
  dist_self := averagedStoppedDist_self hT
  dist_comm := averagedStoppedDist_comm hT
  dist_triangle := averagedStoppedDist_triangle hT

end Rhone.MarkovChain.External.RandomTrees.Skorokhod

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open Filter Topology
open scoped NNReal

@[instance_reducible]
noncomputable def averagedHalfLineTopology (E : Type*) [MetricSpace E] :
    TopologicalSpace (HalfLineCadlag E) :=
  ⨅ n : ℕ, TopologicalSpace.induced (fun p : HalfLineCadlag E => p.restrict ((n : ℝ) + 1))
    ((averagedStoppedPseudoMetric (E := E) (show 0 ≤ (n : ℝ) + 1 by positivity)).toUniformSpace.toTopologicalSpace)

theorem tendsto_averagedHalfLineTopology_iff {I E : Type*} [MetricSpace E]
    {l : Filter I} {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} :
    Tendsto f l (@nhds _ (averagedHalfLineTopology E) g) ↔
      ∀ n : ℕ, Tendsto (fun i => averagedStoppedDist (show 0 ≤ (n : ℝ) + 1 by positivity)
        ((f i).restrict ((n : ℝ) + 1)) (g.restrict ((n : ℝ) + 1))) l (𝓝 0) := by
  unfold averagedHalfLineTopology
  rw [nhds_iInf, tendsto_iInf]
  apply forall_congr'
  intro n
  let T : ℝ := (n : ℝ) + 1
  let M : PseudoMetricSpace (D T E) := averagedStoppedPseudoMetric (by dsimp [T]; positivity)
  rw [@nhds_induced (D T E) _ M.toUniformSpace.toTopologicalSpace, tendsto_comap_iff]
  exact @tendsto_iff_dist_tendsto_zero (D T E) I M _ _ _

theorem averagedHalfLineWindows_separate {E : Type*} [MetricSpace E]
    {f g : HalfLineCadlag E}
    (h : ∀ n : ℕ, averagedStoppedDist (show 0 ≤ (n : ℝ) + 1 by positivity)
      (f.restrict ((n : ℝ) + 1)) (g.restrict ((n : ℝ) + 1)) = 0) : f = g := by
  apply Subtype.ext
  funext t
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have hlt : (t : ℝ) < (n : ℝ) + 1 := by linarith
  let a : Set.Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨t, t.property, hlt.le⟩
  exact eq_at_lt_of_averagedStoppedDist_eq_zero (by positivity) (h n) a hlt

theorem firstCountable_averagedHalfLineTopology (E : Type*) [MetricSpace E] :
    @FirstCountableTopology (HalfLineCadlag E) (averagedHalfLineTopology E) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  constructor
  intro g
  unfold averagedHalfLineTopology
  rw [nhds_iInf]
  let inst (n : ℕ) : (@nhds (HalfLineCadlag E)
      (TopologicalSpace.induced (fun p : HalfLineCadlag E => p.restrict ((n : ℝ) + 1))
        (averagedStoppedPseudoMetric (E := E) (show 0 ≤ (n : ℝ) + 1 by positivity)).toUniformSpace.toTopologicalSpace)
      g).IsCountablyGenerated := by
    let T : ℝ := (n : ℝ) + 1
    let M : PseudoMetricSpace (D T E) := averagedStoppedPseudoMetric (by dsimp [T]; positivity)
    let hC : @FirstCountableTopology (D T E) M.toUniformSpace.toTopologicalSpace := by
      exact ⟨fun x => isCountablyGenerated_of_seq
        ⟨_, (@Metric.nhds_basis_ball_inv_nat_succ (D T E) M x).eq_iInf⟩⟩
    let C := @TopologicalSpace.firstCountableTopology_induced (HalfLineCadlag E) (D T E)
      M.toUniformSpace.toTopologicalSpace hC
      (fun p => p.restrict T)
    exact C.nhds_generated_countable g
  exact @Filter.iInf.isCountablyGenerated _ _ _ _ inst

theorem t2Space_averagedHalfLineTopology (E : Type*) [MetricSpace E] :
    @T2Space (HalfLineCadlag E) (averagedHalfLineTopology E) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  apply t2_iff_nhds.mpr
  intro f g h
  let l := 𝓝 f ⊓ 𝓝 g
  have hl : l.NeBot := h
  have hf : Tendsto (id : HalfLineCadlag E → HalfLineCadlag E) l (𝓝 f) := by
    rw [tendsto_id']
    exact inf_le_left
  have hg : Tendsto (id : HalfLineCadlag E → HalfLineCadlag E) l (𝓝 g) := by
    rw [tendsto_id']
    exact inf_le_right
  apply averagedHalfLineWindows_separate
  intro n
  let T : ℝ := (n : ℝ) + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let Δ := averagedStoppedDist (E := E) hT
  change Δ (f.restrict T) (g.restrict T) = 0
  by_contra hne
  have hpos : 0 < Δ (f.restrict T) (g.restrict T) := by
    apply lt_of_le_of_ne _ (Ne.symm hne)
    exact ENNReal.toReal_nonneg
  let ε := Δ (f.restrict T) (g.restrict T) / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hF := (tendsto_averagedHalfLineTopology_iff.mp hf n).eventually_lt_const hε
  have hG := (tendsto_averagedHalfLineTopology_iff.mp hg n).eventually_lt_const hε
  obtain ⟨p,hp,hq⟩ := (hF.and hG).exists
  have hp' : Δ (f.restrict T) (p.restrict T) < ε := by
    change averagedStoppedDist hT (f.restrict T) (p.restrict T) < ε
    rw [averagedStoppedDist_comm hT]
    exact hp
  have ht := averagedStoppedDist_triangle hT (f.restrict T) (p.restrict T) (g.restrict T)
  change Δ (f.restrict T) (g.restrict T) ≤
    Δ (f.restrict T) (p.restrict T) + Δ (p.restrict T) (g.restrict T) at ht
  have hq' : Δ (p.restrict T) (g.restrict T) < ε := hq
  dsimp [ε] at hp' hq'
  linarith

end Rhone.MarkovChain
