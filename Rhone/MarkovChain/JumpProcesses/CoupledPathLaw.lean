/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.CoupledRateChain
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw

/-! # Joint path laws for coupled finite rate chains -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory External.RandomTrees.Skorokhod

variable {S : Type*} [Fintype S] [DecidableEq S] [MetricSpace S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {T : ℝ} [MeasurableSpace (D T S)] [BorelSpace (D T S)]
  [MeasurableSpace (D T (S × S))] [BorelSpace (D T (S × S))]

theorem map_coupled_pathProbabilityMeasure_fst (A B : RateChain S)
    (hT : 0 < T) (a b : S) :
    ((A.coupled B).pathProbabilityMeasure (a, b) hT : Measure (D T (S × S))).map
      (skorokhodStateMap (continuous_fst : Continuous (Prod.fst : S × S → S))) =
      (A.pathProbabilityMeasure a hT : Measure (D T S)) :=
  (A.coupled_lumps_fst B).map_uncappedJumpHoldPath hT (a, b)

theorem map_coupled_pathProbabilityMeasure_snd (A B : RateChain S)
    (hT : 0 < T) (a b : S) :
    ((A.coupled B).pathProbabilityMeasure (a, b) hT : Measure (D T (S × S))).map
      (skorokhodStateMap (continuous_snd : Continuous (Prod.snd : S × S → S))) =
      (B.pathProbabilityMeasure b hT : Measure (D T S)) :=
  (A.coupled_lumps_snd B).map_uncappedJumpHoldPath hT (a, b)

theorem exists_coupled_pathProbabilityMeasure (A B : RateChain S)
    (hT : 0 < T) (a b : S) :
    ∃ μ : ProbabilityMeasure (D T S × D T S),
      (μ : Measure (D T S × D T S)).map Prod.fst =
        (A.pathProbabilityMeasure a hT : Measure (D T S)) ∧
      (μ : Measure (D T S × D T S)).map Prod.snd =
        (B.pathProbabilityMeasure b hT : Measure (D T S)) := by
  let f : D T (S × S) → D T S := skorokhodStateMap continuous_fst
  let g : D T (S × S) → D T S := skorokhodStateMap continuous_snd
  have hf : Measurable f := (continuous_skorokhodStateMap_finite hT.le Prod.fst).measurable
  have hg : Measurable g := (continuous_skorokhodStateMap_finite hT.le Prod.snd).measurable
  let M := (A.coupled B).pathProbabilityMeasure (a, b) hT
  refine ⟨M.map (fun p => (f p, g p)), ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (hf.prodMk hg)]
    exact map_coupled_pathProbabilityMeasure_fst A B hT a b
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd (hf.prodMk hg)]
    exact map_coupled_pathProbabilityMeasure_snd A B hT a b

end Rhone.MarkovChain.RateChain
