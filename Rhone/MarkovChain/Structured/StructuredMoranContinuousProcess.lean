module
public import Rhone.MarkovChain.Structured.StructuredMoranIncrementBound
public import Rhone.Probability.Skorokhod.DyadicFourthMomentContinuity

@[expose] public section
noncomputable section

open scoped NNReal
open MeasureTheory
open Rhone.MarkovChain

namespace Rhone.Probability.StructuredMoranContinuousProcess

open StructuredMoranCompactFDD StructuredMoranProductProcess StructuredMoranIncrementBound

variable {S : Type*} [Fintype S] [DecidableEq S]

def clippedProbability (a : ℝ) : Set.Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 a), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_clippedProbability : Continuous clippedProbability :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clippedProbability_eq (a : Set.Icc (0:ℝ) 1) : clippedProbability a.val=a := by
  apply Subtype.ext
  exact (max_eq_right (by rw [min_eq_right a.property.2]; exact a.property.1)).trans
    (min_eq_right a.property.2)

def continuousVersion (t : ℝ≥0) (p : Path S) : Cube S :=
  fun i => clippedProbability (DyadicFourthMomentContinuity.modification
    (fun s (w : Path S) => (w s i:ℝ)) t p)

omit [Fintype S] [DecidableEq S] in
theorem continuousVersion_continuous (p : Path S) :
    Continuous (fun t => continuousVersion t p) :=
  continuous_pi fun i => continuous_clippedProbability.comp
    (DyadicFourthMomentContinuity.modification_continuous (fun s (w : Path S) => (w s i:ℝ)) p)

omit [Fintype S] [DecidableEq S] in
theorem continuousVersion_measurable (t : ℝ≥0) : Measurable (continuousVersion (S:=S) t) := by
  apply Measurable.of_eval
  intro i
  apply continuous_clippedProbability.measurable.comp
  apply DyadicFourthMomentContinuity.modification_measurable
  intro s
  exact (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply s))).measurable

theorem continuousVersion_same_evaluations (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (P : ProbabilityMeasure (Path S))
    (hP : ∀ o : Observation, P.map (project o) = finiteDimLaw q hq x
      (fun i => (o.2.val i:ℝ)) (fun _ _ hij => o.2.property hij)
      (fun i => (o.2.val i).property)) (t : ℝ≥0) :
    continuousVersion (S:=S) t =ᵐ[(P : Measure _)] (fun p => p t) := by
  have h (i : S) : ∀ᵐ w ∂(P : Measure _), DyadicFourthMomentContinuity.modification
      (fun s (p : Path S) => (p s i:ℝ)) t w = (w t i:ℝ) := by
    let X (s : ℝ≥0) (p : Path S) := (p s i:ℝ)
    have hX (s : ℝ≥0) : Measurable (X s) :=
      (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply s))).measurable
    have hk := path_coordinate_kolmogorov q hq x P hP i
    filter_upwards [DyadicFourthMomentContinuity.ae_good hX hk,
      DyadicFourthMomentContinuity.fixed_time_tendsto hX hk t] with w hw ht
    change DyadicFourthMomentContinuity.modification X t w = X t w
    simp only [DyadicFourthMomentContinuity.modification,hw,ite_true]
    exact tendsto_nhds_unique (DyadicFourthMomentContinuity.limitAt_tendsto _ hw _) ht
  filter_upwards [ae_all_iff.mpr h] with w hw
  funext i
  unfold continuousVersion
  rw [hw i,clippedProbability_eq]

theorem exists_continuous_spatial_frequency_process (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S),
      (∀ t, Measurable (Y t)) ∧ (∀ w, Continuous (fun t => Y t w)) ∧
      ∀ o : Observation, Measure.map (fun w (a : Fin o.1 × S) => Y (o.2.val a.1) w a.2)
        (P : Measure _) = (finiteDimLaw q hq x (fun i => (o.2.val i:ℝ))
          (fun _ _ hij => o.2.property hij) (fun i => (o.2.val i).property) : Measure _) := by
  obtain ⟨P,hP⟩ := exists_product_process q hq x
  refine ⟨P,continuousVersion,continuousVersion_measurable,continuousVersion_continuous,?_⟩
  intro o
  have h (a : Fin o.1) : continuousVersion (S:=S) (o.2.val a) =ᵐ[(P : Measure _)]
      (fun p => p (o.2.val a)) :=
    continuousVersion_same_evaluations q hq x P hP _
  have he : (fun w (a : Fin o.1 × S) => continuousVersion (o.2.val a.1) w a.2) =ᵐ[(P : Measure _)]
      project o := by
    filter_upwards [ae_all_iff.mpr h] with w hw
    funext a
    exact congrFun (hw a.1) a.2
  rw [Measure.map_congr he]
  exact congrArg ProbabilityMeasure.toMeasure (hP o)

theorem exists_continuous_finite_torus_frequency_process {d L : ℕ} [NeZero L] (m : ℝ) (hm : 0≤m)
    (x : Cube (Torus d L)) :
    ∃ (P : ProbabilityMeasure (Path (Torus d L))) (Y : ℝ≥0→Path (Torus d L)→Cube (Torus d L)),
      (∀ t, Measurable (Y t)) ∧ (∀ w, Continuous (fun t => Y t w)) ∧
      ∀ o : Observation, Measure.map (fun w (a : Fin o.1 × Torus d L) => Y (o.2.val a.1) w a.2)
        (P : Measure _) = (finiteDimLaw (torusRates m) (torusRates_nonneg m hm) x
          (fun i => (o.2.val i:ℝ)) (fun _ _ hij => o.2.property hij)
          (fun i => (o.2.val i).property) : Measure _) :=
  exists_continuous_spatial_frequency_process (torusRates m) (torusRates_nonneg m hm) x

end Rhone.Probability.StructuredMoranContinuousProcess
