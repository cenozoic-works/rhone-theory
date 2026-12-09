/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.ContinuumForwardPath
public import Rhone.MarkovChain.JumpProcesses.ExponentialGridLaw

/-! # Deterministic-grid cylinder laws of the continuum SLFV paths -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Rhone.MarkovChain
open Rhone.Probability
open scoped NNReal ENNReal

namespace Rhone.Probability.SpatialLambda

def cadlagGridEvent {S : Type*} [TopologicalSpace S] (t : ℝ≥0) :
    List (GridTest S) → Set (HalfLineCadlag S)
  | [] => Set.univ
  | p :: rest =>
    HalfLineCadlag.eval (t + p.1) ⁻¹' p.2.2 ∩ cadlagGridEvent (t + p.1) rest

private theorem measurableSet_cadlagGridEvent {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] (t : ℝ≥0) (g : List (GridTest S))
    (hg : ∀ p ∈ g, MeasurableSet p.2.2) : MeasurableSet (cadlagGridEvent t g) := by
  induction g generalizing t with
  | nil => exact MeasurableSet.univ
  | cons p g ih =>
    exact ((HalfLineCadlag.measurable_eval _) (hg p (List.mem_cons_self ..))).inter
      (ih _ (fun b hb ↦ hg b (List.mem_cons_of_mem _ hb)))

def pullbackGridTests {S T : Type*} (f : S → T) (g : List (GridTest T)) : List (GridTest S) :=
  g.map (fun p ↦ (p.1, p.2.1, f ⁻¹' p.2.2))

private theorem cadlagGridEvent_iff_read {S T : Type*} [TopologicalSpace T]
    (q : (ℕ → S) × (ℕ → ℝ)) (path : HalfLineCadlag T) (f : S → T)
    (hf : ∀ t : ℝ≥0, path.eval t = f (q.1 (exponentialArrivalCount t q.2)))
    (t : ℝ≥0) (g : List (GridTest T)) :
    path ∈ cadlagGridEvent t g ↔ q ∈ timeGridEvent t (pullbackGridTests f g) := by
  induction g generalizing t with
  | nil => simp [cadlagGridEvent, timeGridEvent, pullbackGridTests]
  | cons p rest ih =>
    simp only [cadlagGridEvent, timeGridEvent, pullbackGridTests, List.map_cons,
      Set.mem_inter_iff, Set.mem_preimage, hf, ih]

private theorem map_cadlagGridEvent_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [TopologicalSpace T] (D : Measure ((ℕ → S) × (ℕ → ℝ)))
    {F : (ℕ → S) × (ℕ → ℝ) → HalfLineCadlag T} (hF : Measurable F) (f : S → T)
    (hf : ∀ᵐ q ∂D, ∀ t : ℝ≥0, (F q).eval t = f (q.1 (exponentialArrivalCount t q.2)))
    (g : List (GridTest T)) (hg : ∀ p ∈ g, MeasurableSet p.2.2) :
    (D.map F) (cadlagGridEvent 0 g) = D (timeGridEvent 0 (pullbackGridTests f g)) := by
  rw [Measure.map_apply hF (measurableSet_cadlagGridEvent 0 g hg)]
  apply measure_congr
  filter_upwards [hf] with q hq
  exact propext (cadlagGridEvent_iff_read q (F q) f hq 0 g)

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
variable (ν : Measure (EventSpec X)) [IsProbabilityMeasure ν]

theorem forwardCadlagLaw_grid {L : Type*} (p : X → ℝ) (hp : Measurable p)
    (hp01 : ∀ x, p x ∈ Set.Icc 0 1) (loc : L → X) {r : ℝ≥0} (hr : 0 < r)
    (g : List (GridTest (L → ℝ))) (hg : ∀ a ∈ g, MeasurableSet a.2.2) :
    let gs := pullbackGridTests (readForwardTrace p loc) g
    (forwardCadlagLaw μ ν p hp hp01 loc r) (cadlagGridEvent 0 g) =
      ∑' ns : {l : List ℕ // l.length = gs.length},
        ((forwardTraceProcess μ ν p hp hp01).pathLaw (emptyForwardTrace X))
          (indexGridEvent 0 (withGridCounts gs ns.1)) *
          (((withGridCounts gs ns.1).map (fun a ↦ poissonMeasure (r * a.1) {a.2.1})).prod) := by
  dsimp only
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hgood : ∀ᵐ q ∂forwardTimedTraceLaw μ ν p hp hp01 r, pairClockGood q.2 := by
    unfold forwardTimedTraceLaw
    exact Measure.quasiMeasurePreserving_snd.ae (exponentialClock_ae_pairClockGood hr)
  have hread : ∀ᵐ q ∂forwardTimedTraceLaw μ ν p hp hp01 r, ∀ t : ℝ≥0,
      (forwardCadlagPath p loc q).eval t =
        readForwardTrace p loc (q.1 (exponentialArrivalCount t q.2)) := by
    filter_upwards [hgood] with q h t
    simp [HalfLineCadlag.eval, forwardCadlagPath, h, forwardTraceAtArrivalTime]
  rw [forwardCadlagLaw, map_cadlagGridEvent_eq _ (measurable_forwardCadlagPath p hp loc) _ hread g hg]
  apply exponentialTimeGrid_apply _ hr
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact (measurable_readForwardTrace p hp loc) (hg a ha)

variable [TopologicalSpace (AncestorState (Fin 2) X)]

theorem pairCadlagLaw_grid (s : AncestorState (Fin 2) X) {r : ℝ≥0} (hr : 0 < r)
    (g : List (GridTest (AncestorState (Fin 2) X))) (hg : ∀ p ∈ g, MeasurableSet p.2.2) :
    (pairCadlagLaw μ ν s r) (cadlagGridEvent 0 g) =
      ∑' ns : {l : List ℕ // l.length = g.length},
        ((pairAncestorProcess μ ν).pathLaw s) (indexGridEvent 0 (withGridCounts g ns.1)) *
          (((withGridCounts g ns.1).map (fun a ↦ poissonMeasure (r * a.1) {a.2.1})).prod) := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hgood : ∀ᵐ q ∂pairTimedPathLaw μ ν s (r : ℝ), pairClockGood q.2 := by
    change ∀ᵐ q ∂(((pairAncestorProcess μ ν).pathLaw s).prod (exponentialClock r)), _
    exact Measure.quasiMeasurePreserving_snd.ae (exponentialClock_ae_pairClockGood hr)
  have hread : ∀ᵐ q ∂pairTimedPathLaw μ ν s (r : ℝ), ∀ t : ℝ≥0,
      (pairCadlagPath q).eval t = id (q.1 (exponentialArrivalCount t q.2)) := by
    filter_upwards [hgood] with q h t
    simp [HalfLineCadlag.eval, pairCadlagPath, h, pairAtArrivalTime]
  have hi : pullbackGridTests (id : AncestorState (Fin 2) X → _) g = g := by
    simp [pullbackGridTests]
  rw [pairCadlagLaw, map_cadlagGridEvent_eq _ measurable_pairCadlagPath _ hread g hg, hi]
  exact exponentialTimeGrid_apply ((pairAncestorProcess μ ν).pathLaw s) hr g hg

end Rhone.Probability.SpatialLambda
