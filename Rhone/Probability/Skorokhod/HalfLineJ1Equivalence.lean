/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.StoppedWindows
public import Rhone.Probability.Skorokhod.Evaluation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Continuity-cut tests for averaged half-line J1 -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal ENNReal

private def capTime {r H : ℝ} (hr : 0 ≤ r) (_hrH : r ≤ H) (t : Set.Icc (0 : ℝ) H) :
    Set.Icc (0 : ℝ) r := ⟨min (t : ℝ) r, le_min t.property.1 hr, min_le_right _ _⟩

private noncomputable def extendClockFun {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) (t : Set.Icc (0 : ℝ) H) : Set.Icc (0 : ℝ) H :=
  if t.val ≤ r then liftSkorokhodTime hrH (σ (capTime hr hrH t)) else t

private theorem extendClockFun_left {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) {t : Set.Icc (0 : ℝ) H} (ht : t.val ≤ r) :
    extendClockFun hr hrH σ t = liftSkorokhodTime hrH (σ ⟨t, t.property.1, ht⟩) := by
  simp only [extendClockFun, ite_eq_left ht, capTime, min_eq_left ht]

private theorem extendClockFun_right {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) {t : Set.Icc (0 : ℝ) H} (ht : r < t.val) :
    extendClockFun hr hrH σ t = t := by simp [extendClockFun, ht.not_ge]

private theorem extendClockFun_strictMono {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) : StrictMono (extendClockFun hr hrH σ) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  rcases le_or_gt b.val r with hb | hb
  · rw [extendClockFun_left hr hrH σ (hab'.le.trans hb), extendClockFun_left hr hrH σ hb]
    exact σ.strictMono hab
  · rw [extendClockFun_right hr hrH σ hb]
    rcases le_or_gt a.val r with ha | ha
    · rw [extendClockFun_left hr hrH σ ha]
      exact (σ ⟨a, a.property.1, ha⟩).property.2.trans_lt hb
    · rw [extendClockFun_right hr hrH σ ha]
      exact hab

private theorem extendClockFun_inverse {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) : Function.LeftInverse (extendClockFun hr hrH σ.symm)
      (extendClockFun hr hrH σ) := by
  intro t
  rcases le_or_gt t.val r with ht | ht
  · rw [extendClockFun_left hr hrH σ ht,
      extendClockFun_left hr hrH σ.symm (σ ⟨t, t.property.1, ht⟩).property.2]
    exact congrArg (liftSkorokhodTime hrH) (σ.symm_apply_apply ⟨t, t.property.1, ht⟩)
  · rw [extendClockFun_right hr hrH σ ht, extendClockFun_right hr hrH σ.symm ht]

private noncomputable def extendClock {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) : TimeChange H where
  toFun := extendClockFun hr hrH σ
  invFun := extendClockFun hr hrH σ.symm
  left_inv := extendClockFun_inverse hr hrH σ
  right_inv := extendClockFun_inverse hr hrH σ.symm
  map_rel_iff' := (extendClockFun_strictMono hr hrH σ).le_iff_le

private theorem stopAt_restriction_value {E : Type*} [TopologicalSpace E]
    {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) (f : D H E) (t : Set.Icc (0 : ℝ) H) :
    stopAt f ⟨r, hr, hrH⟩ t = skorokhodHorizonRestrict hrH f (capTime hr hrH t) := by
  rw [stopAt_apply, skorokhodHorizonRestrict_apply]
  congr 1

private theorem capTime_extendClock {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) (t : Set.Icc (0 : ℝ) H) :
    capTime hr hrH (extendClock hr hrH σ t) = σ (capTime hr hrH t) := by
  change capTime hr hrH (extendClockFun hr hrH σ t) = _
  rcases le_or_gt t.val r with ht | ht
  · rw [extendClockFun_left hr hrH σ ht]
    have h₁ : capTime hr hrH t = ⟨t, t.property.1, ht⟩ :=
      Subtype.ext (min_eq_left ht)
    rw [h₁]
    apply Subtype.ext
    exact min_eq_left (σ ⟨t, t.property.1, ht⟩).property.2
  · rw [extendClockFun_right hr hrH σ ht]
    have he : capTime hr hrH t = ⟨r, hr, le_rfl⟩ := Subtype.ext (min_eq_right ht.le)
    rw [he, TimeChange.apply_top σ hr]

private theorem displacement_extendClock_le {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H)
    (σ : TimeChange r) (t : Set.Icc (0 : ℝ) H) :
    |((extendClock hr hrH σ t : Set.Icc (0 : ℝ) H) : ℝ) - t| ≤
      ⨆ u : Set.Icc (0 : ℝ) r, |(σ u : ℝ) - u| := by
  change |(extendClockFun hr hrH σ t : ℝ) - (t : ℝ)| ≤ _
  have hb : BddAbove (Set.range fun u : Set.Icc (0 : ℝ) r => |(σ u : ℝ) - u|) :=
    ⟨r, by rintro _ ⟨u,rfl⟩; exact TimeChange.abs_sub_le σ hr u⟩
  rcases le_or_gt t.val r with ht | ht
  · rw [extendClockFun_left hr hrH σ ht]
    exact le_ciSup hb ⟨t, t.property.1, ht⟩
  · rw [extendClockFun_right hr hrH σ ht, sub_self, abs_zero]
    exact (abs_nonneg _).trans (le_ciSup hb ⟨0, le_rfl, hr⟩)

theorem tendsto_stopAt_of_tendsto_restrict {E I : Type*} [MetricSpace E] {l : Filter I}
    {r H : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) {f : I → D H E} {g : D H E}
    (h : Tendsto (fun i => skorokhodHorizonRestrict hrH (f i)) l
      (𝓝 (skorokhodHorizonRestrict hrH g))) :
    Tendsto (fun i => stopAt (f i) ⟨r, hr, hrH⟩) l (𝓝 (stopAt g ⟨r, hr, hrH⟩)) := by
  have hne : Nonempty (Set.Icc (0 : ℝ) H) := ⟨⟨0, le_rfl, hr.trans hrH⟩⟩
  obtain ⟨σ,hmove,hstate⟩ := tendsto_iff_exists_timeChange.mp h
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨fun i => extendClock hr hrH (σ i), ?_, ?_⟩
  · apply squeeze_zero (fun i => ?_) (fun i => ciSup_le (displacement_extendClock_le hr hrH (σ i))) hmove
    exact le_ciSup_of_le
      ⟨H, by rintro _ ⟨t,rfl⟩; exact TimeChange.abs_sub_le _ (hr.trans hrH) t⟩
      ⟨0, le_rfl, hr.trans hrH⟩ (abs_nonneg _)
  · apply squeeze_zero (fun i => ?_) (fun i => ciSup_le fun t => ?_) hstate
    · exact le_ciSup_of_le
        (by
          simpa only [dist_comm] using (bddAbove_range_dist (stopAt g ⟨r, hr, hrH⟩)
            (stopAt (f i) ⟨r, hr, hrH⟩) (extendClock hr hrH (σ i))))
        ⟨0, le_rfl, hr.trans hrH⟩ dist_nonneg
    · rw [stopAt_restriction_value hr hrH, stopAt_restriction_value hr hrH,
        capTime_extendClock hr hrH]
      have hb : BddAbove (Set.range fun u => dist
          (skorokhodHorizonRestrict hrH (f i) (σ i u)) (skorokhodHorizonRestrict hrH g u)) := by
        simp_rw [dist_comm (skorokhodHorizonRestrict hrH (f i) (σ i _))]
        exact bddAbove_range_dist (skorokhodHorizonRestrict hrH g)
          (skorokhodHorizonRestrict hrH (f i)) (σ i)
      exact le_ciSup hb (capTime hr hrH t)

theorem restrict_restrict {E : Type*} [TopologicalSpace E] (p : HalfLineCadlag E)
    {r H : ℝ} (hrH : r ≤ H) :
    skorokhodHorizonRestrict hrH (p.restrict H) = p.restrict r := by
  ext t
  rw [skorokhodHorizonRestrict_apply, HalfLineCadlag.restrict_apply, HalfLineCadlag.restrict_apply]
  rfl

theorem tendsto_averagedHalfLine_of_ae_compactCuts {E I : Type*} [MetricSpace E]
    {l : Filter I} [l.IsCountablyGenerated] {f : I → HalfLineCadlag E} {g : HalfLineCadlag E}
    (h : ∀ n : ℕ, ∀ᵐ r ∂volume.restrict (Set.Icc 0 ((n : ℝ) + 1)),
      Tendsto (fun i => (f i).restrict r) l (𝓝 (g.restrict r))) :
    Tendsto f l (@nhds _ (averagedHalfLineTopology E) g) := by
  apply tendsto_averagedHalfLineTopology_iff.mpr
  intro n
  let H : ℝ := (n : ℝ) + 1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  apply tendsto_averagedStoppedDist_of_ae_window_convergence
  filter_upwards [h n, (ae_restrict_mem measurableSet_Icc :
    ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), r ∈ Set.Icc 0 H)] with r hr hc
  change 0 ≤ r ∧ r ≤ H at hc
  have hEq : cutoffOfReal hH r = ⟨r, hc.1, hc.2⟩ := by
    apply Subtype.ext
    change max 0 (min r H) = r
    rw [min_eq_left hc.2, max_eq_right hc.1]
  rw [hEq]
  apply tendsto_stopAt_of_tendsto_restrict hc.1 hc.2
  have hf : (fun i => skorokhodHorizonRestrict hc.2 ((f i).restrict H)) =
      (fun i => (f i).restrict r) := funext fun i => restrict_restrict (f i) hc.2
  rw [hf, restrict_restrict g hc.2]
  exact hr

private theorem ae_subsequence_stops_of_averagedDist {E : Type*} [MetricSpace E] {H : ℝ}
    (hH : 0 ≤ H) (f : ℕ → D H E) (g : D H E)
    (h : Tendsto (fun n => averagedStoppedDist hH (f n) g) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ r ∂volume.restrict (Set.Icc 0 H),
      Tendsto (fun n => stopAt (f (k n)) (cutoffOfReal hH r)) atTop
        (𝓝 (stopAt g (cutoffOfReal hH r))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 H)
  have hi : Tendsto (fun n => costIntegral hH (f n) g) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n => costIntegral_ne_top hH (f n) g)).mp h
  have ht : TendstoInMeasure μ (fun n r => stopAt (f n) (cutoffOfReal hH r)) atTop
      (fun r => stopAt g (cutoffOfReal hH r)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let d : ℝ≥0∞ := ENNReal.ofReal (min 1 ε)
    have hd : 0 < d := ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hε)
    have hdtop : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv : Tendsto (fun n => costIntegral hH (f n) g / d) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((ENNReal.continuous_div_const d hd.ne').tendsto 0).comp hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ => bot_le) (fun n => ?_)
    refine (measure_mono ?_).trans (meas_ge_le_lintegral_div
      (measurable_stoppedCost hH (f n) g).aemeasurable hd.ne' hdtop)
    intro r hr
    exact ENNReal.ofReal_le_ofReal (min_le_min_left 1 hr)
  exact ht.exists_seq_tendsto_ae

theorem tendsto_compactCut_of_averagedHalfLine {E I : Type*} [MetricSpace E]
    {l : Filter I} [l.IsCountablyGenerated] {f : I → HalfLineCadlag E} {g : HalfLineCadlag E}
    (h : Tendsto f l (@nhds _ (averagedHalfLineTopology E) g)) {s : ℝ} (hs : 0 < s)
    (hg : ContinuousAt g.val ⟨s, hs.le⟩) :
    Tendsto (fun i => (f i).restrict s) l (𝓝 (g.restrict s)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt s
  let H : ℝ := (N : ℝ) + 1
  have hsH : s < H := by dsimp [H]; linarith
  have hH : 0 ≤ H := hs.le.trans hsH.le
  have he := tendsto_averagedHalfLineTopology_iff.mp h N
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k, _, hk⟩ := ae_subsequence_stops_of_averagedDist hH
    (fun n => (f (ns n)).restrict H) (g.restrict H) (he.comp hns)
  have hsub : Set.Ioo s H ⊆ Set.Icc 0 H := fun r hr => ⟨hs.le.trans hr.1.le, hr.2.le⟩
  have hk' := hk.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  let : NeBot (ae (volume.restrict (Set.Ioo s H))) := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsH)).ne')
  obtain ⟨r, hr, hrK⟩ := ((ae_restrict_mem measurableSet_Ioo :
    ∀ᵐ r ∂volume.restrict (Set.Ioo s H), r ∈ Set.Ioo s H).and hk').exists
  have hcut : cutoffOfReal hH r = ⟨r, (hs.trans hr.1).le, hr.2.le⟩ := by
    apply Subtype.ext
    change max 0 (min r H) = r
    rw [min_eq_left hr.2.le, max_eq_right (hs.trans hr.1).le]
  rw [hcut] at hrK
  let a : Set.Icc (0 : ℝ) H := ⟨s, hs.le, hsH.le⟩
  let b : Set.Icc (0 : ℝ) H := ⟨r, (hs.trans hr.1).le, hr.2.le⟩
  have hcont : ContinuousAt (fun t => stopAt (g.restrict H) b t) a := by
    have hlt : a < b := hr.1
    have hu : ContinuousAt (fun t : Set.Icc (0 : ℝ) H => g.val
        (HalfLineCadlag.timeFromCompact t)) a :=
      hg.comp (HalfLineCadlag.continuous_timeFromCompact.continuousAt)
    apply hu.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hlt] with t ht
    simp only [stopAt_apply, min_eq_left ht.le, HalfLineCadlag.restrict_apply]
    rfl
  have hrEq (p : HalfLineCadlag E) :
      skorokhodHorizonRestrict hsH.le (stopAt (p.restrict H) b) = p.restrict s := by
    ext t
    rw [skorokhodHorizonRestrict_apply, stopAt_apply, min_eq_left]
    · rfl
    · exact t.property.2.trans hr.1.le
  have ht := (continuousAt_skorokhodHorizonRestrict hs hsH hcont).tendsto.comp hrK
  refine ⟨k, ?_⟩
  rw [hrEq g] at ht
  exact ht.congr (fun n => hrEq (f (ns (k n))))

theorem countable_not_continuousAt_of_rightContinuous_on_order {A E : Type*} [MetricSpace A]
    [LinearOrder A] [OrderTopology A] [SecondCountableTopology A] [MetricSpace E]
    {g : A → E} (hg : IsRightContinuous g) : {r | ¬ ContinuousAt g r}.Countable := by
  let good (ε : ℝ) (x : A) :=
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : A, dist u x < δ → dist (g u) (g x) < ε
  let bad (ε : ℝ) : Set A := {x | ¬ good ε x}
  have hcount (ε : ℝ) (hε : 0 < ε) : (bad ε).Countable := by
    apply countable_setOfPred_isolated_right_within.mono
    intro x hx
    refine ⟨hx, notMem_closure_iff_nhdsWithin_eq_bot.mp ?_⟩
    intro hcl
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hg x) (ε / 2) (by positivity)
    obtain ⟨u,hu, hdist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
    have hux : x < u := hu.2
    have hdist' : dist u x < δ := by simpa [dist_comm] using hdist
    have honear : Metric.ball x δ ∩ Set.Ioi x ∈ 𝓝 u :=
      ((Metric.isOpen_ball.inter isOpen_Ioi).mem_nhds ⟨hdist',hux⟩)
    obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp honear
    apply hu.1
    refine ⟨η,hη,fun v hv => ?_⟩
    have hv' := hηsub hv
    have h1 := hd hv'.2 hv'.1
    have h2 := hd hux hdist'
    have htri := dist_triangle (g v) (g x) (g u)
    rw [dist_comm (g x) (g u)] at htri
    linarith
  apply (Set.countable_iUnion fun n : ℕ =>
    hcount (1 / ((n : ℝ) + 1)) (by positivity)).mono
  intro x hx
  by_contra hn
  apply hx
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨n,hnε⟩ := exists_nat_one_div_lt hε
  have hgood : good (1 / ((n : ℝ) + 1)) x := by
    by_contra hb
    exact hn (Set.mem_iUnion.mpr ⟨n,hb⟩)
  obtain ⟨δ,hδ,hδg⟩ := hgood
  exact ⟨δ,hδ,fun _ hu => (hδg _ hu).trans hnε⟩

theorem countable_not_continuousAt_of_rightContinuous {E : Type*} [MetricSpace E]
    {g : ℝ≥0 → E} (hg : IsRightContinuous g) : {r | ¬ ContinuousAt g r}.Countable :=
  countable_not_continuousAt_of_rightContinuous_on_order hg

theorem averagedHalfLine_iff_compact_continuityCuts {E I : Type*} [MetricSpace E]
    {l : Filter I} [l.IsCountablyGenerated] {f : I → HalfLineCadlag E} {g : HalfLineCadlag E} :
    Tendsto f l (@nhds _ (averagedHalfLineTopology E) g) ↔
      ∀ r : ℝ, ∀ hr : 0 < r, ContinuousAt g.val ⟨r, hr.le⟩ →
        Tendsto (fun i => (f i).restrict r) l (𝓝 (g.restrict r)) := by
  refine ⟨fun h _ hr hg => tendsto_compactCut_of_averagedHalfLine h hr hg, ?_⟩
  intro h
  apply tendsto_averagedHalfLine_of_ae_compactCuts
  intro n
  let H : ℝ := (n : ℝ) + 1
  let bad : Set ℝ := (fun t : ℝ≥0 => (t : ℝ)) '' {t | ¬ ContinuousAt g.val t}
  have hb : bad.Countable := (countable_not_continuousAt_of_rightContinuous
    g.property.isRightContinuous).image _
  have hgood : ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), r ∉ bad :=
    ae_iff.mpr (by
      simp only [not_not]
      change (volume.restrict (Set.Icc 0 H)) bad = 0
      exact hb.measure_zero _)
  have hpos : ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), r ∈ Set.Ioc (0 : ℝ) H := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hgood,hpos] with r hr hpr
  apply h r hpr.1
  by_contra hc
  exact hr ⟨⟨r,hpr.1.le⟩,hc,rfl⟩

theorem continuousAt_averagedHalfLine_restrict {E : Type*} [MetricSpace E]
    {g : HalfLineCadlag E} {s : ℝ} (hs : 0 < s) (hg : ContinuousAt g.val ⟨s,hs.le⟩) :
    @ContinuousAt _ _ (averagedHalfLineTopology E) _
      (fun f : HalfLineCadlag E => f.restrict s) g := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  let : FirstCountableTopology (HalfLineCadlag E) := firstCountable_averagedHalfLineTopology E
  exact tendsto_compactCut_of_averagedHalfLine tendsto_id hs hg

theorem continuousAt_averagedHalfLine_eval {E : Type*} [MetricSpace E]
    {g : HalfLineCadlag E} {s : ℝ} (hs : 0 < s) (hg : ContinuousAt g.val ⟨s,hs.le⟩) :
    @ContinuousAt _ _ (averagedHalfLineTopology E) _
      (fun f : HalfLineCadlag E => f.val ⟨s,hs.le⟩) g := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  have he := continuous_skorokhod_eval_top (S := E) hs.le
  exact he.continuousAt.comp (continuousAt_averagedHalfLine_restrict hs hg)

end Rhone.MarkovChain
