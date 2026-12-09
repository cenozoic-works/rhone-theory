/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1Equivalence
public import Rhone.MarkovChain.PathConvergence.HalfLineCadlagLaws
public import Mathlib.MeasureTheory.Measure.Trim

/-! # Coordinate measurability in the half-line J1 topology -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal ENNReal

private def affineUnitTime (t h : ℝ≥0) (r : Set.Icc (0 : ℝ) 1) : ℝ≥0 :=
  t + h * HalfLineCadlag.timeFromCompact r

private theorem continuous_affineUnitTime (t h : ℝ≥0) : Continuous (affineUnitTime t h) :=
  continuous_const.add (continuous_const.mul HalfLineCadlag.continuous_timeFromCompact)

private theorem strictMono_affineUnitTime (t : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :
    StrictMono (affineUnitTime t h) := by
  intro a b hab
  exact add_lt_add_right (mul_lt_mul_of_pos_left (show
    HalfLineCadlag.timeFromCompact a < HalfLineCadlag.timeFromCompact b from hab) hh) t

private theorem measurable_scalar_timeObservation {E : Type*} [MetricSpace E]
    (p : HalfLineCadlag E) (φ : E → ℝ≥0∞) (hφ : Continuous φ)
    (t : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :
    Measurable (fun r : ℝ => φ (p.val (affineUnitTime t h (cutoffOfReal zero_le_one r)))) := by
  have hr : IsRightContinuous (fun r => φ (p.val (affineUnitTime t h r))) := by
    intro a
    have he := (p.property.isRightContinuous (affineUnitTime t h a)).comp
      (continuous_affineUnitTime t h).continuousWithinAt
      (fun _ hab => strictMono_affineUnitTime t hh hab)
    exact hφ.continuousAt.comp_continuousWithinAt he
  exact (measurable_of_cutoff_rightContinuous zero_le_one hr).comp
    ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk
      (fun r : ℝ => show max 0 (min r 1) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)).measurable

private noncomputable def meanScalarAfter {E : Type*} [MetricSpace E]
    (φ : E → ℝ≥0∞) (t h : ℝ≥0) (p : HalfLineCadlag E) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioc (0 : ℝ) 1, φ (p.val (affineUnitTime t h (cutoffOfReal zero_le_one r)))

private theorem continuous_meanScalarAfter {E : Type*} [MetricSpace E]
    (φ : E → ℝ≥0∞) (hφ : Continuous φ) (hbound : ∀ x, φ x ≤ 1)
    (t : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :
    @Continuous _ _ (averagedHalfLineTopology E) _ (meanScalarAfter φ t h) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  let : FirstCountableTopology (HalfLineCadlag E) := firstCountable_averagedHalfLineTopology E
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ≥0∞))
  · exact Eventually.of_forall fun q => measurable_scalar_timeObservation q φ hφ t hh
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hbound _
  · simp [Real.volume_Ioc]
  · let bad : Set ℝ≥0 := {s | ¬ ContinuousAt p.val s}
    have hbad := countable_not_continuousAt_of_rightContinuous p.property.isRightContinuous
    let A := Set.Icc (0 : ℝ) 1
    have hb : (affineUnitTime t h ⁻¹' bad).Countable :=
      hbad.preimage (strictMono_affineUnitTime t hh).injective
    have hb' : ((fun r : A => (r : ℝ)) '' (affineUnitTime t h ⁻¹' bad)).Countable := hb.image _
    let B : Set ℝ := (fun r : A => (r : ℝ)) '' (affineUnitTime t h ⁻¹' bad)
    have hB : ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) 1), r ∉ B :=
      ae_iff.mpr (by
        simp only [not_not]
        change (volume.restrict (Set.Ioc (0 : ℝ) 1)) B = 0
        exact hb'.measure_zero _)
    filter_upwards [hB, (ae_restrict_mem measurableSet_Ioc :
      ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) 1), r ∈ Set.Ioc (0 : ℝ) 1)] with r hrb hr
    let a := cutoffOfReal (show (0 : ℝ) ≤ 1 from zero_le_one) r
    have ha : a.val = r := by
      change max 0 (min r 1) = r
      rw [min_eq_left hr.2, max_eq_right hr.1.le]
    let s := affineUnitTime t h a
    have hs : 0 < (s : ℝ) := by
      change 0 < (t : ℝ) + (h : ℝ) * a.val
      rw [ha]
      exact add_pos_of_nonneg_of_pos t.property (mul_pos (show 0 < (h : ℝ) from hh) hr.1)
    have hcont : ContinuousAt p.val s := by
      by_contra hnot
      exact hrb ⟨a,hnot,ha⟩
    have he := continuousAt_averagedHalfLine_eval (s := (s : ℝ)) hs hcont
    exact hφ.continuousAt.tendsto.comp he

private theorem tendsto_meanScalarAfter {E : Type*} [MetricSpace E]
    (φ : E → ℝ≥0∞) (hφ : Continuous φ) (hbound : ∀ x, φ x ≤ 1)
    (t : ℝ≥0) (p : HalfLineCadlag E) :
    Tendsto (fun n : ℕ => meanScalarAfter φ t (1 / ((n : ℝ≥0) + 1)) p) atTop
      (𝓝 (φ (p.val t))) := by
  have hstep (n : ℕ) : 0 < 1 / ((n : ℝ≥0) + 1) := by positivity
  have hl : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => meanScalarAfter φ t (1 / ((n : ℝ≥0) + 1)) p) atTop
      (𝓝 (∫⁻ _ : ℝ in Set.Ioc 0 1, φ (p.val t))) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ≥0∞))
    · exact Eventually.of_forall fun n => measurable_scalar_timeObservation p φ hφ t (hstep n)
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hbound _
    · simp [Real.volume_Ioc]
    · refine Eventually.of_forall fun r => ?_
      let a := cutoffOfReal (show (0 : ℝ) ≤ 1 from zero_le_one) r
      have ht : Tendsto (fun n : ℕ => affineUnitTime t (1 / ((n : ℝ≥0) + 1)) a)
          atTop (𝓝[≥] t) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · simpa [affineUnitTime, Function.comp_def] using
            (tendsto_const_nhds (x := t)).add (hl.mul_const (HalfLineCadlag.timeFromCompact a))
        · refine Eventually.of_forall fun n => ?_
          change t ≤ t + (1 / ((n : ℝ≥0) + 1)) * HalfLineCadlag.timeFromCompact a
          exact le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ _ from zero_le)
      have hc : ContinuousWithinAt p.val (Set.Ici t) t := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        exact p.property.isRightContinuous t
      exact hφ.continuousAt.tendsto.comp (hc.tendsto.comp ht)
  simpa [Real.volume_Ioc] using hlim

theorem measurable_eval_from_averagedHalfLineBorel {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    @Measurable _ _ (@borel _ (averagedHalfLineTopology E)) _
      (HalfLineCadlag.eval (E := E) t) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  let : MeasurableSpace (HalfLineCadlag E) := borel _
  let : BorelSpace (HalfLineCadlag E) := ⟨rfl⟩
  apply measurable_of_isClosed'
  intro F hF hFne _
  let φ (x : E) := ENNReal.ofReal (min 1 (Metric.infDist x F))
  have hφ : Continuous φ :=
    ENNReal.continuous_ofReal.comp (continuous_const.min (Metric.continuous_infDist_pt F))
  have hb (x : E) : φ x ≤ 1 :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
  have hm : Measurable (fun p : HalfLineCadlag E => φ (p.val t)) := by
    apply measurable_of_tendsto_metrizable (f := fun n p =>
      meanScalarAfter φ t (1 / ((n : ℝ≥0) + 1)) p)
    · exact fun n => (continuous_meanScalarAfter φ hφ hb t (by positivity)).measurable
    · exact tendsto_pi_nhds.mpr fun p => tendsto_meanScalarAfter φ hφ hb t p
  have hpre : HalfLineCadlag.eval (E := E) t ⁻¹' F =
      (fun p : HalfLineCadlag E => φ (p.val t)) ⁻¹' {0} := by
    ext p
    change p.val t ∈ F ↔ ENNReal.ofReal (min 1 (Metric.infDist (p.val t) F)) = 0
    rw [hF.mem_iff_infDist_zero hFne, ENNReal.ofReal_eq_zero, min_le_iff]
    have hnonneg : 0 ≤ Metric.infDist (p.val t) F := Metric.infDist_nonneg
    constructor
    · intro he
      exact Or.inr he.le
    · intro he
      exact le_antisymm (he.resolve_left (not_le.mpr zero_lt_one)) hnonneg
  rw [hpre]
  exact hm (measurableSet_singleton _)

theorem cylindrical_le_averagedHalfLineBorel {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    (inferInstance : MeasurableSpace (HalfLineCadlag E)) ≤
      @borel _ (averagedHalfLineTopology E) := by
  change (⨆ t : ℝ≥0, (inferInstance : MeasurableSpace E).comap
    (HalfLineCadlag.eval (E := E) t)) ≤ _
  exact iSup_le fun t => (measurable_eval_from_averagedHalfLineBorel t).comap_le

theorem map_trim_averagedHalfLine_finite_eval {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : @Measure (HalfLineCadlag E) (@borel _ (averagedHalfLineTopology E)))
    {n : ℕ} (t : Fin n → ℝ≥0) :
    (μ.trim cylindrical_le_averagedHalfLineBorel).map (fun p i => p.eval (t i)) =
      @Measure.map _ _ (@borel _ (averagedHalfLineTopology E)) _ (fun p i => p.eval (t i)) μ := by
  have hC : Measurable (fun (p : HalfLineCadlag E) i => p.eval (t i)) :=
    Measurable.of_eval (fun i => HalfLineCadlag.measurable_eval (t i))
  have hB : @Measurable _ _ (@borel _ (averagedHalfLineTopology E)) _
      (fun (p : HalfLineCadlag E) i => p.eval (t i)) := by
    let : MeasurableSpace (HalfLineCadlag E) := @borel _ (averagedHalfLineTopology E)
    exact Measurable.of_eval (fun i => measurable_eval_from_averagedHalfLineBorel (t i))
  ext A hA
  rw [Measure.map_apply hC hA, Measure.map_apply hB hA]
  exact trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel (hC hA)

end Rhone.MarkovChain
