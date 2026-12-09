module
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity
public import Rhone.MarkovChain.JumpProcesses.UncappedHorizonConsistency
public import Mathlib.Topology.Metrizable.Uniformity

/-! # Rate chain global process -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset Set
open scoped NNReal

namespace Rhone.MarkovChain.RateChain

open Rhone.MarkovChain.External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
variable (R : RateChain A)

def timeIn (T : ℝ) (t : ℝ≥0) (ht : (t:ℝ)≤T) : Set.Icc (0:ℝ) T :=
  ⟨t,t.property,ht⟩

def globalPath (t : ℝ≥0) (p : (ℕ→A)×(ℕ→ℝ)) : A :=
  R.uncappedJumpHoldPath (show 0<(t:ℝ)+1 by positivity) id p
    (timeIn ((t:ℝ)+1) t (by linarith))

variable [MeasurableSpace A] [DiscreteMeasurableSpace A]

omit [DiscreteTopology A] in
theorem ae_globalPath_eq_bounded (x : A) :
    ∀ᵐ p ∂R.jumpHoldLaw x, ∀ {T : ℝ} (hT : 0<T) (t : ℝ≥0) (ht : (t:ℝ)≤T),
      R.globalPath t p = R.uncappedJumpHoldPath hT id p (timeIn T t ht) := by
  filter_upwards [R.ae_uncappedJumpHoldPath_apply_eq_on_overlap x id] with p hp T hT t ht
  exact hp (by positivity) hT _ _ rfl

omit [DecidableEq A] in
theorem measurable_globalPath (t : ℝ≥0) : Measurable (R.globalPath t) := by
  let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric _
  let T : ℝ := (t:ℝ)+1
  have hT : 0<T := by dsimp [T]; positivity
  let : MeasurableSpace (D T A) := borel _
  have : BorelSpace (D T A) := ⟨rfl⟩
  exact (measurable_skorokhod_eval_finite (timeIn T t (by dsimp [T]; linarith))).comp
    (R.measurable_uncappedJumpHoldPath hT id)

open scoped Classical in
theorem hasFDD_globalPath (x : A) : R.HasFDD x (R.jumpHoldLaw x) R.globalPath := by
  refine ⟨R.measurable_globalPath,?_⟩
  intro n t ht
  let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric _
  let T := 1+∑ j, (t j:ℝ)
  have hT : 0<T := by dsimp [T]; positivity
  have hle (j : Fin n) : (t j:ℝ) ≤ T := by
    dsimp [T]
    have he : (t j:ℝ)≤∑ i, (t i:ℝ) :=
      Finset.single_le_sum (fun i _ => (t i).property) (mem_univ j)
    linarith
  let : MeasurableSpace (D T A) := borel _
  have : BorelSpace (D T A) := ⟨rfl⟩
  let v : Fin n→Set.Icc (0:ℝ) T := fun j => timeIn T (t j) (hle j)
  have hv : Monotone v := fun _ _ h => ht h
  have he : (fun p j => R.globalPath (t j) p) =ᵐ[R.jumpHoldLaw x]
      (fun p j => R.uncappedJumpHoldPath hT id p (v j)) := by
    filter_upwards [R.ae_globalPath_eq_bounded x] with p hp
    funext j
    exact hp hT (t j) (hle j)
  rw [Measure.map_congr he]
  exact R.map_uncappedJumpHoldPath_eval_eq_fdd x hT v hv

omit [DiscreteTopology A] in
theorem ae_isRightContinuous_globalPath (x : A) :
    ∀ᵐ p ∂R.jumpHoldLaw x, IsRightContinuous (fun t => R.globalPath t p) := by
  filter_upwards [R.ae_globalPath_eq_bounded x] with p hp
  intro t
  let T : ℝ := (t:ℝ)+1
  have hT : 0<T := by dsimp [T]; positivity
  let v := R.uncappedJumpHoldPath hT id p
  let clip (u : ℝ≥0) : Set.Icc (0:ℝ) T :=
    ⟨min (u:ℝ) T,le_min u.property hT.le,min_le_right _ _⟩
  have hclip : Continuous clip := (NNReal.continuous_coe.min continuous_const).subtype_mk _
  have ht : (t:ℝ)<T := by dsimp [T]; linarith
  have hkeep : ∀ᶠ u : ℝ≥0 in 𝓝[Set.Ioi t] t, (u:ℝ)<T :=
    nhdsWithin_le_nhds (NNReal.continuous_coe.continuousAt (gt_mem_nhds ht))
  have hm : MapsTo clip (Set.Ioi t) (Set.Ioi (clip t)) := by
    intro u hu
    change min (t:ℝ) T < min (u:ℝ) T
    rw [min_eq_left ht.le]
    exact lt_min hu ht
  have hv : ContinuousWithinAt (fun u => v (clip u)) (Set.Ioi t) t :=
    (v.isCadlag'.1 (clip t)).comp hclip.continuousWithinAt hm
  have hval : v (clip t)=R.globalPath t p :=
    (congrArg v (Subtype.ext (min_eq_left ht.le))).trans (hp hT t ht.le).symm
  have hEq : (fun u => v (clip u)) =ᶠ[𝓝[Set.Ioi t] t] (fun u => R.globalPath u p) := by
    filter_upwards [hkeep] with u hu
    exact (congrArg v (Subtype.ext (min_eq_left hu.le))).trans (hp hT u hu.le).symm
  exact hv.congr_of_eventuallyEq hEq.symm hval.symm

end Rhone.MarkovChain.RateChain
