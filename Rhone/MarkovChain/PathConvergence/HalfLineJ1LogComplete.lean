/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LogWindows
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LimitGluing
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1Separability
public import Mathlib.Topology.MetricSpace.Polish
public import Rhone.Probability.Skorokhod.LogClockComplete

/-! # Completeness of the compatible half-line J1 metric -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology TopologicalSpace MeasureTheory
open External.RandomTrees.Skorokhod
open scoped ENNReal Uniformity

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

private theorem ae_tendsto_logStopped_of_summable {H : ℝ} (hH : 0 ≤ H)
    (p : ℕ → D H E)
    (h : Summable (fun n => averagedLogStoppedDist hH (p n) (p (n + 1)))) :
    ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), ∃ q : D H E,
      Tendsto (fun n => stopAt (p n) (cutoffOfReal hH r)) atTop (𝓝 q) := by
  let μ := volume.restrict (Set.Icc 0 H)
  let f (n : ℕ) := logStoppedCost hH (p n) (p (n+1))
  have hf (n : ℕ) : Measurable (f n) := measurable_logStoppedCost hH _ _
  have hfinite : ∫⁻ r, ∑' n, f n r ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    have he (n : ℕ) : ∫⁻ r, f n r ∂μ =
        ENNReal.ofReal (averagedLogStoppedDist hH (p n) (p (n + 1))) :=
      (ENNReal.ofReal_toReal (logCostIntegral_ne_top hH _ _)).symm
    simp_rw [he]
    have hn (n : ℕ) : 0 ≤ averagedLogStoppedDist hH (p n) (p (n + 1)) := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_tsum_of_nonneg hn h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hf) hfinite] with r hr
  let M : MetricSpace (D H E) := compactJ1LogMetric hH
  let : MetricSpace (D H E) := M
  let : CompleteSpace (D H E) := completeSpace_compactJ1LogMetric hH
  let g (n : ℕ) := stopAt (p n) (cutoffOfReal hH r)
  let a (n : ℕ) := (f n r).toReal
  have hs : Summable a := ENNReal.summable_toReal hr.ne
  have he (n : ℕ) : a n = min 1 (dist (g n) (g (n+1))) :=
    ENNReal.toReal_ofReal (le_min zero_le_one (@dist_nonneg _ M.toPseudoMetricSpace (g n) (g (n+1))))
  have hsmall : ∀ᶠ n in atTop, a n < 1 := hs.tendsto_atTop_zero.eventually_lt_const zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  have hC : CauchySeq (fun n => g (n+N)) := by
    apply cauchySeq_of_dist_le_of_summable (fun n => a (n+N)) _
      ((summable_nat_add_iff N).mpr hs)
    intro n
    have ha := hN (n+N) (Nat.le_add_left N n)
    have hab := he (n+N)
    have hlt : dist (g (n+N)) (g (n+N+1)) < 1 := by
      rwa [hab,min_lt_iff,lt_self_iff_false,false_or] at ha
    rw [hab,min_eq_right hlt.le]
    exact le_of_eq (congrArg (fun i => dist (g (n+N)) (g i)) (by omega))
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete ((cauchySeq_shift (u := g) N).mp hC)
  refine ⟨q,?_⟩
  have ht : Tendsto g atTop (@nhds _ M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace q) := hq
  rw [compactJ1LogMetric_topology] at ht
  exact ht

omit [CompleteSpace E] in
private theorem exists_compactCut_of_ae_stopped_limits {H : ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hBH : B < H) (f : ℕ → HalfLineCadlag E)
    (h : ∀ᵐ r ∂volume.restrict (Set.Icc 0 H), ∃ q : D H E,
      Tendsto (fun n => stopAt ((f n).restrict H) (cutoffOfReal (hB.trans hBH.le) r)) atTop (𝓝 q)) :
    ∃ S > B, ∃ p : D S E, Tendsto (fun n => (f n).restrict S) atTop (𝓝 p) := by
  let I := Set.Ioo B H
  have hsub : I ⊆ Set.Icc 0 H := fun _ hx => ⟨hB.trans hx.1.le,hx.2.le⟩
  have hI : (ae (volume.restrict I)).NeBot := ae_restrict_neBot.mpr (by
    change volume (Set.Ioo B H) ≠ 0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hBH)).ne')
  have hh := ae_restrict_of_ae_restrict_of_subset hsub h
  obtain ⟨r,hr,q,hq⟩ := ((ae_restrict_mem (μ := volume) (show MeasurableSet I from
    measurableSet_Ioo)).and hh).exists
  have h0 : 0 ≤ r := hB.trans hr.1.le
  have hκ : cutoffOfReal (hB.trans hBH.le) r = ⟨r,h0,hr.2.le⟩ := by
    apply Subtype.ext
    change max 0 (min r H) = r
    rw [min_eq_left hr.2.le,max_eq_right h0]
  rw [hκ] at hq
  let bad : Set ℝ := Subtype.val '' {t : Set.Icc (0 : ℝ) H | ¬ ContinuousAt (⇑q) t}
  have hb : bad.Countable :=
    (countable_not_continuousAt_of_rightContinuous_on_order (isCadlag q).isRightContinuous).image _
  obtain ⟨S,hS,hgood⟩ : ∃ S ∈ Set.Ioo B r, S ∉ bad := by
    by_contra! hh
    exact (not_le_of_gt hr.1) (Cardinal.Real.Ioo_countable_iff.mp (hb.mono hh))
  have hs0 : 0 < S := hB.trans_lt hS.1
  have hSH : S < H := hS.2.trans hr.2
  have hc : ContinuousAt (⇑q) ⟨S,hs0.le,hSH.le⟩ := by
    by_contra hc
    exact hgood ⟨⟨S,hs0.le,hSH.le⟩,hc,rfl⟩
  refine ⟨S,hS.1,skorokhodHorizonRestrict hSH.le q,?_⟩
  have hh := (continuousAt_skorokhodHorizonRestrict hs0 hSH hc).tendsto.comp hq
  refine hh.congr fun n => ?_
  ext t
  change skorokhodHorizonRestrict hSH.le (stopAt ((f n).restrict H) ⟨r,h0,hr.2.le⟩) t =
    (f n).restrict S t
  rw [skorokhodHorizonRestrict_apply,stopAt_apply]
  have hle : liftSkorokhodTime hSH.le t ≤ (⟨r,h0,hr.2.le⟩ : Set.Icc (0 : ℝ) H) :=
    t.property.2.trans hS.2.le
  rw [min_eq_left hle,HalfLineCadlag.restrict_apply,HalfLineCadlag.restrict_apply]
  rfl

theorem completeSpace_averagedLogHalfLineMetric :
    @CompleteSpace (HalfLineCadlag E)
      (averagedLogHalfLineMetric E).toPseudoMetricSpace.toUniformSpace := by
  classical
  let : MetricSpace (HalfLineCadlag E) := averagedLogHalfLineMetric E
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  let Δ (j : ℕ) (x y : HalfLineCadlag E) := averagedLogStoppedDist (windowEnd_pos j).le
    (x.restrict (windowEnd j)) (y.restrict (windowEnd j))
  let a (n : ℕ) : ℝ := (1/2)^n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haSum : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let V (n : ℕ) : Set (HalfLineCadlag E × HalfLineCadlag E) :=
    {xy | ∀ j : Fin (n+1), Δ j xy.1 xy.2 < a n}
  have hV (n : ℕ) : V n ∈ 𝓤[averagedLogHalfLineUniformity E] := by
    rw [averagedLogHalfLineUniformity,iInf_uniformity]
    apply eventually_all.mpr
    intro j
    apply mem_iInf_of_mem (j : ℕ)
    rw [uniformity_comap]
    exact preimage_mem_comap (@Metric.dist_mem_uniformity (D (windowEnd j) E)
      (averagedLogStoppedPseudoMetric (windowEnd_pos j).le) (a n) (ha n))
  obtain ⟨φ,hφ,h⟩ := @CauchySeq.subseq_mem _ (averagedLogHalfLineUniformity E) V hV f hf
  have hs (j : ℕ) : Summable (fun n => Δ j (f (φ n)) (f (φ (n+1)))) := by
    apply (summable_nat_add_iff j).mp
    apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) _
      ((summable_nat_add_iff j).mpr haSum)
    intro n
    have hn := h (n+j) ⟨j,by omega⟩
    change Δ j (f (φ (n+j+1))) (f (φ (n+j))) < a (n+j) at hn
    exact (by dsimp [Δ] at hn ⊢; rwa [averagedLogStoppedDist_comm] at hn :
      Δ j (f (φ (n+j))) (f (φ (n+j+1))) < a (n+j)).le
  have hex (n : ℕ) : ∃ H > windowEnd n, ∃ w : D H E,
      Tendsto (fun k => (f (φ k)).restrict H) atTop (𝓝 w) := by
    have hlt : windowEnd n < windowEnd (n+1) := by
      unfold windowEnd
      push_cast
      linarith
    exact exists_compactCut_of_ae_stopped_limits (windowEnd_pos n).le hlt (f ∘ φ)
      (ae_tendsto_logStopped_of_summable (windowEnd_pos (n+1)).le _ (hs (n+1)))
  obtain ⟨g,hg⟩ := exists_tendsto_averagedHalfLine_of_unbounded_compactCut_limits (f ∘ φ) hex
  have ht := averagedLogHalfLine_tendsto_iff.mpr hg
  exact ⟨g,@tendsto_nhds_of_cauchySeq_of_subseq _ ℕ (averagedLogHalfLineUniformity E) _ f hf ℕ φ atTop _ hφ.tendsto_atTop g ht⟩

theorem isCompletelyMetrizableSpace_averagedHalfLineTopology :
    @IsCompletelyMetrizableSpace (HalfLineCadlag E) (averagedHalfLineTopology E) :=
  @IsCompletelyMetrizableSpace.mk _ (averagedHalfLineTopology E)
    ⟨averagedLogHalfLineMetric E, averagedLogHalfLineUniformity_topology E,
      completeSpace_averagedLogHalfLineMetric⟩

theorem polishSpace_averagedHalfLineTopology [SeparableSpace E] :
    @PolishSpace (HalfLineCadlag E) (averagedHalfLineTopology E) :=
  @PolishSpace.mk _ (averagedHalfLineTopology E)
    (secondCountable_averagedHalfLineTopology E) isCompletelyMetrizableSpace_averagedHalfLineTopology

end Rhone.MarkovChain
