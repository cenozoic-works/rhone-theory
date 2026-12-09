/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.SkorokhodCadlagOscillation
public import Rhone.MarkovChain.PathConvergence.HalfLineBorelLaw
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1Metric

/-! # Borel reconstruction from deterministic càdlàg grid observations -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal

noncomputable def HalfLineCadlag.gridSpacing (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem HalfLineCadlag.gridSpacing_pos (n : ℕ) : 0 < HalfLineCadlag.gridSpacing n := by
  unfold HalfLineCadlag.gridSpacing
  positivity

noncomputable def HalfLineCadlag.sampleTime (n k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) * HalfLineCadlag.gridSpacing n,
    mul_nonneg (Nat.cast_nonneg _) (HalfLineCadlag.gridSpacing_pos n).le⟩

noncomputable def HalfLineCadlag.gridApprox {E : Type*} [TopologicalSpace E]
    (n : ℕ) (p : HalfLineCadlag E) : HalfLineCadlag E :=
  HalfLineCadlag.grid (HalfLineCadlag.gridSpacing_pos n) (fun k => p.val (HalfLineCadlag.sampleTime n k))

theorem HalfLineCadlag.tendsto_gridApprox {E : Type*} [MetricSpace E] (p : HalfLineCadlag E) :
    Tendsto (fun n => p.gridApprox n) atTop (@nhds _ (averagedHalfLineTopology E) p) := by
  apply averagedHalfLine_iff_compact_continuityCuts.mpr
  intro T hT hTcont
  have hpc : ContinuousAt (fun t : Set.Icc (0 : ℝ) T => p.restrict T t) ⟨T,hT.le,le_rfl⟩ := by
    change ContinuousAt (fun t : Set.Icc (0 : ℝ) T => p.val (HalfLineCadlag.timeFromCompact t))
      ⟨T,hT.le,le_rfl⟩
    exact hTcont.comp HalfLineCadlag.continuous_timeFromCompact.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,happrox⟩ := cadlag_grid_dist_small_at_continuous_cut hT (p.restrict T) hpc hε
  have hspacing : Tendsto HalfLineCadlag.gridSpacing atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hspacing.eventually_lt_const hδ] with n hn
  rw [HalfLineCadlag.gridApprox, HalfLineCadlag.restrict_grid _ hT]
  exact happrox _ (HalfLineCadlag.gridSpacing_pos n) hn _ (fun _ _ => rfl)

theorem measurable_into_averagedHalfLineBorel_iff_eval {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → HalfLineCadlag E} :
    @Measurable _ _ _ (@borel _ (averagedHalfLineTopology E)) X ↔
      ∀ t : ℝ≥0, Measurable (fun ω => (X ω).eval t) := by
  constructor
  · intro h t
    exact (measurable_eval_from_averagedHalfLineBorel t).comp h
  · intro h
    let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
    let : MeasurableSpace (HalfLineCadlag E) := borel _
    let : BorelSpace (HalfLineCadlag E) := ⟨rfl⟩
    let : TopologicalSpace.PseudoMetrizableSpace (HalfLineCadlag E) := ⟨⟨averagedHalfLineUniformity E,
      averagedHalfLineUniformity_toTopology E, averagedHalfLineUniformity_countable E⟩⟩
    apply measurable_of_tendsto_metrizable (f := fun n ω => (X ω).gridApprox n)
    · intro n
      exact (HalfLineCadlag.measurable_grid_borel (HalfLineCadlag.gridSpacing_pos n)).comp
        (Measurable.of_eval fun k => h (HalfLineCadlag.sampleTime n k))
    · exact tendsto_pi_nhds.mpr fun ω => (X ω).tendsto_gridApprox

theorem averagedHalfLineBorel_eq_cylindrical {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    @borel _ (averagedHalfLineTopology E) = (inferInstance : MeasurableSpace (HalfLineCadlag E)) := by
  apply le_antisymm _ cylindrical_le_averagedHalfLineBorel
  have h : @Measurable _ _ (inferInstance : MeasurableSpace (HalfLineCadlag E))
      (@borel _ (averagedHalfLineTopology E)) (id : HalfLineCadlag E → HalfLineCadlag E) :=
    measurable_into_averagedHalfLineBorel_iff_eval.mpr fun t => HalfLineCadlag.measurable_eval t
  simpa only [MeasurableSpace.comap_id] using h.comap_le

theorem averagedHalfLineBorel_eq_rational {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    @borel _ (averagedHalfLineTopology E) =
      ⨆ q : ℚ, (inferInstance : MeasurableSpace E).comap
        (HalfLineCadlag.eval (E := E) (HalfLineCadlag.rationalTime q)) :=
  averagedHalfLineBorel_eq_cylindrical.trans HalfLineCadlag.measurableSpace_eq_rational

theorem averagedHalfLineBorel_eq_cylindrical_of_separable {E : Type*} [MetricSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    @borel _ (averagedHalfLineTopology E) = (inferInstance : MeasurableSpace (HalfLineCadlag E)) := by
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  exact averagedHalfLineBorel_eq_cylindrical

end Rhone.MarkovChain
