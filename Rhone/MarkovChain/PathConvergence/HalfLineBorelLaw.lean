/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1BorelEval
public import Rhone.MarkovChain.PathConvergence.HalfLineRateChain

/-! # Borel laws from coherent compact Skorokhod windows -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal

abbrev CoherentWindowSpace (E : Type*) [TopologicalSpace E] :=
  {p : IntegerWindowFamily E // CoherentIntegerWindows p}

noncomputable def reconstructWindows {E : Type*} [TopologicalSpace E]
    (p : CoherentWindowSpace E) : HalfLineCadlag E :=
  HalfLineCadlag.ofCoherentWindows p.val p.property

theorem reconstructWindows_restrict {E : Type*} [TopologicalSpace E]
    (p : CoherentWindowSpace E) (j : ℕ) :
    (reconstructWindows p).restrict (windowEnd j) = p.val j := by
  ext t
  rw [HalfLineCadlag.restrict_apply]
  exact HalfLineCadlag.eval_ofCoherentWindows p.val p.property j ⟨t,t.property.1⟩ t.property.2

theorem continuous_reconstructWindows {E : Type*} [MetricSpace E] :
    @Continuous _ _ _ (averagedHalfLineTopology E) (reconstructWindows (E := E)) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp : (𝓝 p).IsCountablyGenerated := by
    have he := nhds_subtype {w : IntegerWindowFamily E | CoherentIntegerWindows w} p
    rw [he, nhds_pi]
    let : ∀ n : ℕ, (𝓝 (p.val n)).IsCountablyGenerated := fun n =>
      isCountablyGenerated_of_seq ⟨_, (Metric.nhds_basis_ball_inv_nat_succ (x := p.val n)).eq_iInf⟩
    infer_instance
  apply averagedHalfLine_iff_compact_continuityCuts.mpr
  intro s hs hlim
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hH : s < windowEnd n := by unfold windowEnd; linarith
  have hval : ContinuousAt (fun t : Set.Icc (0 : ℝ) (windowEnd n) => p.val n t)
      ⟨s,hs.le,hH.le⟩ := by
    have hp := hlim.comp (HalfLineCadlag.continuous_timeFromCompact.continuousAt
      (x := (⟨s,hs.le,hH.le⟩ : Set.Icc (0 : ℝ) (windowEnd n))))
    have hEq : (fun t : Set.Icc (0 : ℝ) (windowEnd n) =>
        (reconstructWindows p).val (HalfLineCadlag.timeFromCompact t)) =
        (fun t => p.val n t) := by
      funext t
      exact HalfLineCadlag.eval_ofCoherentWindows p.val p.property n
        (HalfLineCadlag.timeFromCompact t) t.property.2
    rwa [Function.comp_def, hEq] at hp
  have hP : Continuous (fun z : CoherentWindowSpace E => z.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  have ht := (continuousAt_skorokhodHorizonRestrict hs hH hval).tendsto.comp (hP.tendsto p)
  have he (z : CoherentWindowSpace E) :
      skorokhodHorizonRestrict hH.le (z.val n) = (reconstructWindows z).restrict s := by
    rw [← reconstructWindows_restrict z n, restrict_restrict]
  rw [he p] at ht
  exact ht.congr (fun z => he z)

theorem measurable_reconstructWindows {E : Type*} [MetricSpace E] :
    @Measurable _ _ (borel (CoherentWindowSpace E)) (@borel _ (averagedHalfLineTopology E))
      (reconstructWindows (E := E)) := by
  let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
  let : MeasurableSpace (HalfLineCadlag E) := borel _
  let : BorelSpace (HalfLineCadlag E) := ⟨rfl⟩
  let : MeasurableSpace (CoherentWindowSpace E) := borel _
  let : BorelSpace (CoherentWindowSpace E) := ⟨rfl⟩
  exact continuous_reconstructWindows.measurable

private theorem measurable_coherent_of_val {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
    {f : Ω → CoherentWindowSpace E}
    (h : @Measurable _ _ _ (borel (IntegerWindowFamily E)) (fun ω => (f ω).val)) :
    @Measurable _ _ _ (borel (CoherentWindowSpace E)) f := by
  have he : borel (CoherentWindowSpace E) =
      (borel (IntegerWindowFamily E)).comap Subtype.val := borel_comap
  apply measurable_iff_comap_le.mpr
  rw [he, MeasurableSpace.comap_comp]
  exact h.comap_le

private noncomputable def constantCoherentWindows {E : Type*} [TopologicalSpace E] (x : E) :
    CoherentWindowSpace E :=
  ⟨fun j => (HalfLineCadlag.ofContinuous (ContinuousMap.const _ x)).restrict (windowEnd j),
    fun _ _ _ _ _ => rfl⟩

private theorem constantCoherentWindows_mem_mesh {E : Type*} [TopologicalSpace E] (x : E) (j : ℕ) :
    (constantCoherentWindows x).val j ∈ finiteMeshPaths (windowEnd j) E := by
  let τ := integerGridPath (S := E) 1 (windowEnd_pos j) (fun _ => x)
  have he : (constantCoherentWindows x).val j = τ := by
    ext t
    exact (integerGridPath_apply one_pos (windowEnd_pos j) (fun _ => x) t).symm
  rw [he]
  exact finiteArrivalPath_mem_finiteMeshPaths (windowEnd_pos j) _ _

private noncomputable def gridCoherentWindows {E : Type*} [TopologicalSpace E]
    {c : ℝ} (hc : 0 < c) (w : ℕ → E) : CoherentWindowSpace E :=
  ⟨fun j => (HalfLineCadlag.grid hc w).restrict (windowEnd j), fun _ _ _ _ _ => rfl⟩

theorem HalfLineCadlag.measurable_grid_borel {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) :
    @Measurable _ _ _ (@borel _ (averagedHalfLineTopology E)) (HalfLineCadlag.grid (E := E) hc) := by
  let : MeasurableSpace (IntegerWindowFamily E) := borel _
  let : BorelSpace (IntegerWindowFamily E) := ⟨rfl⟩
  let : MeasurableSpace (CoherentWindowSpace E) := borel _
  let : BorelSpace (CoherentWindowSpace E) := ⟨rfl⟩
  have hW : Measurable (fun (w : ℕ → E) => (gridCoherentWindows hc w).val) := by
    apply measurable_pi_of_mem_finiteMeshPaths windowEnd
    · intro j
      let : MeasurableSpace (D (windowEnd j) E) := borel _
      let : BorelSpace (D (windowEnd j) E) := ⟨rfl⟩
      have he : (fun (w : ℕ → E) => (gridCoherentWindows hc w).val j) = integerGridPath (S := E) c (windowEnd_pos j) :=
        funext fun w => HalfLineCadlag.restrict_grid hc (windowEnd_pos j) w
      rw [he]
      exact measurable_integerGridPath c (windowEnd_pos j)
    · intro w j
      change (HalfLineCadlag.grid hc w).restrict (windowEnd j) ∈ _
      rw [HalfLineCadlag.restrict_grid hc (windowEnd_pos j)]
      exact finiteArrivalPath_mem_finiteMeshPaths (windowEnd_pos j) _ _
  have he : HalfLineCadlag.grid (E := E) hc = reconstructWindows ∘ gridCoherentWindows hc := by
    funext w
    apply Subtype.ext
    funext t
    have ht := (time_lt_timeHorizon t).le
    exact (HalfLineCadlag.eval_ofCoherentWindows (gridCoherentWindows hc w).val
      (gridCoherentWindows hc w).property (timeHorizon t) t ht).symm
  rw [he]
  exact (measurable_reconstructWindows (E := E)).comp
    (measurable_coherent_of_val (f := gridCoherentWindows hc) hW)

theorem FinChain.measurable_observed_grid_borel {S E : Type*}
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) (y : S → E) :
    @Measurable (ℕ → S) _ _ (@borel _ (averagedHalfLineTopology E))
      (fun w => HalfLineCadlag.grid hc (fun n => y (w n))) :=
  (HalfLineCadlag.measurable_grid_borel hc).comp
    (Measurable.of_eval fun n => Measurable.of_discrete.comp (measurable_pi_apply n))

namespace FinChain
variable {S E : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

noncomputable def observedGridBorelLaw (C : FinChain S) {c : ℝ} (hc : 0 < c)
    (x : S) (y : S → E) :
    @Measure (HalfLineCadlag E) (@borel _ (averagedHalfLineTopology E)) :=
  @Measure.map _ _ _ (@borel _ (averagedHalfLineTopology E))
    (fun w => HalfLineCadlag.grid hc (fun n => y (w n))) (C.pathLaw x)

omit [DecidableEq S] in
theorem isProbabilityMeasure_observedGridBorelLaw (C : FinChain S) {c : ℝ}
    (hc : 0 < c) (x : S) (y : S → E) :
    @IsProbabilityMeasure (HalfLineCadlag E) (@borel _ (averagedHalfLineTopology E))
      (C.observedGridBorelLaw hc x y) := by
  let : MeasurableSpace (HalfLineCadlag E) := @borel _ (averagedHalfLineTopology E)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_observed_grid_borel hc y).aemeasurable).2
    inferInstance

omit [DecidableEq S] in
theorem trim_observedGridBorelLaw (C : FinChain S) {c : ℝ}
    (hc : 0 < c) (x : S) (y : S → E) :
    (C.observedGridBorelLaw hc x y).trim cylindrical_le_averagedHalfLineBorel =
      (C.pathLaw x).map (fun w => HalfLineCadlag.grid hc (fun n => y (w n))) := by
  have hm : Measurable (fun (w : ℕ → S) => HalfLineCadlag.grid hc (fun n => y (w n))) :=
    (HalfLineCadlag.measurable_grid hc).comp
      (Measurable.of_eval fun n => Measurable.of_discrete.comp (measurable_pi_apply n))
  ext s hs
  rw [trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel hs, observedGridBorelLaw,
    Measure.map_apply (measurable_observed_grid_borel hc y) (cylindrical_le_averagedHalfLineBorel _ hs),
    Measure.map_apply hm hs]

end FinChain

namespace RateChain
variable {A : Type*} [Fintype A] [DecidableEq A] [MetricSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [BorelSpace A]

open Classical in
private noncomputable def totalCoherentWindows (R : RateChain A) (x : A) (p : HoldInput A) :
    CoherentWindowSpace A :=
  if hp : R.goodHalfLineHoldInput p then ⟨R.halfLineWindows p, R.coherent_halfLineWindows p hp⟩
  else constantCoherentWindows x

omit [DecidableEq A] in
private theorem measurable_totalCoherentWindows (R : RateChain A) (x : A) :
    @Measurable _ _ _ (borel (CoherentWindowSpace A)) (R.totalCoherentWindows x) := by
  classical
  let : MeasurableSpace (IntegerWindowFamily A) := borel _
  let : BorelSpace (IntegerWindowFamily A) := ⟨rfl⟩
  let : MeasurableSpace (CoherentWindowSpace A) := borel _
  let : BorelSpace (CoherentWindowSpace A) := ⟨rfl⟩
  have he : Measurable (fun p => (R.totalCoherentWindows x p).val) := by
    apply measurable_pi_of_mem_finiteMeshPaths windowEnd
    · intro j
      let : MeasurableSpace (D (windowEnd j) A) := borel _
      let : BorelSpace (D (windowEnd j) A) := ⟨rfl⟩
      have hEq : (fun p => (R.totalCoherentWindows x p).val j) =
          Set.piecewise {p | R.goodHalfLineHoldInput p} (fun p => R.halfLineWindows p j)
            (fun _ => (constantCoherentWindows x).val j) := by
        funext p
        by_cases hp : R.goodHalfLineHoldInput p <;>
          simp [totalCoherentWindows, Set.piecewise, hp]
      rw [hEq]
      exact (R.measurable_uncappedJumpHoldPath (windowEnd_pos j) id).piecewise
        R.measurableSet_goodHalfLineHoldInput measurable_const
    · intro p j
      by_cases hp : R.goodHalfLineHoldInput p
      · rw [totalCoherentWindows, dite_eq_left hp]
        change R.uncappedJumpHoldPath (windowEnd_pos j) id p ∈ _
        rw [RateChain.uncappedJumpHoldPath, RateChain.finiteJumpHoldPath]
        exact finiteArrivalPath_mem_finiteMeshPaths (windowEnd_pos j) _ _
      · rw [totalCoherentWindows, dite_eq_right hp]
        exact constantCoherentWindows_mem_mesh x j
  exact measurable_coherent_of_val (f := R.totalCoherentWindows x) he

omit [DecidableEq A] in
theorem measurable_halfLineHoldPath_borel (R : RateChain A) (x : A) :
    @Measurable _ _ _ (@borel _ (averagedHalfLineTopology A)) (R.halfLineHoldPath x) := by
  have heq : (R.halfLineHoldPath x) = reconstructWindows ∘ (R.totalCoherentWindows x) := by
    classical
    funext p
    by_cases hp : R.goodHalfLineHoldInput p
    · simp [halfLineHoldPath, totalCoherentWindows, reconstructWindows, hp]
    · apply Subtype.ext
      funext t
      have ht : (t : ℝ) < windowEnd (timeHorizon t) := time_lt_timeHorizon t
      simp only [halfLineHoldPath, totalCoherentWindows, dite_eq_right hp, Function.comp_apply]
      exact (HalfLineCadlag.eval_ofCoherentWindows (constantCoherentWindows x).val
        (constantCoherentWindows x).property (timeHorizon t) t ht.le).symm
  rw [heq]
  exact measurable_reconstructWindows.comp (R.measurable_totalCoherentWindows x)

noncomputable def halfLinePathBorelLaw (R : RateChain A) (x : A) :
    @Measure (HalfLineCadlag A) (@borel _ (averagedHalfLineTopology A)) :=
  @Measure.map _ _ _ (@borel _ (averagedHalfLineTopology A)) (R.halfLineHoldPath x) (R.jumpHoldLaw x)

theorem trim_halfLinePathBorelLaw (R : RateChain A) (x : A) :
    (R.halfLinePathBorelLaw x).trim cylindrical_le_averagedHalfLineBorel = R.halfLinePathLaw x := by
  ext s hs
  rw [trim_measurableSet_eq cylindrical_le_averagedHalfLineBorel hs, halfLinePathBorelLaw,
    halfLinePathLaw, Measure.map_apply (R.measurable_halfLineHoldPath_borel x)
      (cylindrical_le_averagedHalfLineBorel _ hs), Measure.map_apply (R.measurable_halfLineHoldPath x) hs]

theorem isProbabilityMeasure_halfLinePathBorelLaw (R : RateChain A) (x : A) :
    @IsProbabilityMeasure (HalfLineCadlag A) (@borel _ (averagedHalfLineTopology A))
      (R.halfLinePathBorelLaw x) := by
  let : MeasurableSpace (HalfLineCadlag A) := @borel _ (averagedHalfLineTopology A)
  exact (Measure.isProbabilityMeasure_map_iff (R.measurable_halfLineHoldPath_borel x).aemeasurable).2
    inferInstance

theorem halfLinePathBorelLaw_eval_fdd (R : RateChain A) (x : A) {n : ℕ}
    (t : Fin n → ℝ≥0) (ht : Monotone t) :
    @Measure.map _ _ (@borel _ (averagedHalfLineTopology A)) _
      (fun p i => p.eval (t i)) (R.halfLinePathBorelLaw x) = R.fdd x (fun i => (t i : ℝ)) := by
  rw [← map_trim_averagedHalfLine_finite_eval (R.halfLinePathBorelLaw x) t,
    R.trim_halfLinePathBorelLaw x]
  exact R.halfLinePathLaw_eval_fdd x t ht

end RateChain

end Rhone.MarkovChain
