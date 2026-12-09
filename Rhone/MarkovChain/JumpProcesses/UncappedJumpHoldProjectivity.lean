/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldFDD
public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw
public import Rhone.MarkovChain.PathConvergence.SkorokhodStateMap

/-! # Uncapped path laws commute with finite-state rate lumping -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open MeasureTheory Filter
open External.RandomTrees.Skorokhod

section

variable {A : Type*} [Fintype A] [DecidableEq A] [MetricSpace A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]
  {T : ℝ} [MeasurableSpace (D T A)] [BorelSpace (D T A)]

theorem map_uncappedJumpHoldPath_eval_eq_fdd (R : RateChain A) (x : A) (hT : 0 < T)
    {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (ht : Monotone t) :
    (R.jumpHoldLaw x).map (fun p i => R.uncappedJumpHoldPath hT id p (t i)) =
      R.fdd x (fun i => (t i : ℝ)) := by
  let v (i : Fin n) : ℝ := t i
  let F (p : (ℕ → A) × (ℕ → ℝ)) (i : Fin n) := R.uncappedJumpHoldPath hT id p (t i)
  have hF : Measurable F :=
    Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp
      (R.measurable_uncappedJumpHoldPath hT id)
  have hMono : Monotone v := fun _ _ hij => ht hij
  have hNonneg (i : Fin n) : 0 ≤ v i := (t i).property.1
  have := R.isProbabilityMeasure_fdd x hMono hNonneg
  apply Measure.ext_of_singleton
  intro z
  cases n with
  | zero =>
    have hz : ({z} : Set (Fin 0 → A)) = Set.univ := by
      ext w
      exact iff_of_true (Subsingleton.elim w z) trivial
    rw [hz, Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ,
      measure_univ, measure_univ]
  | succ n =>
    rw [Measure.map_apply hF (measurableSet_singleton z), R.fdd_apply_singleton]
    have hPre : F ⁻¹' {z} = {p | ∀ i, R.uncappedJumpHoldPath hT id p (t i) = z i} := by
      ext p
      exact ⟨fun hp i => congrFun hp i, fun hp => funext hp⟩
    have he := congrArg ENNReal.ofReal
      (R.jumpHoldLaw_real_uncappedJumpHoldPath_cylinder_fddMass x hT t ht z)
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    rw [hPre]
    exact he

end

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem Lumps.map_uncappedJumpHoldPath {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T A)] [BorelSpace (D T A)]
    [MeasurableSpace (D T B)] [BorelSpace (D T B)]
    {R : RateChain A} {R' : RateChain B} {g : A → B} (hL : R.Lumps g R') (x : A) :
    ((R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT id)).map
      (skorokhodStateMap (continuous_of_discreteTopology : Continuous g)) =
        (R'.jumpHoldLaw (g x)).map (R'.uncappedJumpHoldPath hT id) := by
  let M := skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)
  let X := R.uncappedJumpHoldPath hT id
  let Y := R'.uncappedJumpHoldPath hT id
  have hM : Measurable M := (continuous_skorokhodStateMap_finite hT.le g).measurable
  have hX : Measurable X := R.measurable_uncappedJumpHoldPath hT id
  have hY : Measurable Y := R'.measurable_uncappedJumpHoldPath hT id
  change ((R.jumpHoldLaw x).map X).map M = (R'.jumpHoldLaw (g x)).map Y
  rw [Measure.map_map hM hX]
  apply map_eq_of_skorokhodOrderedEvalMarginals hT.le (hM.comp hX) hY
  · exact Eventually.of_forall fun p => by
      apply skorokhodStateMap_mem_finiteMeshPaths (continuous_of_discreteTopology : Continuous g)
      change R.uncappedJumpHoldPath hT id p ∈ finiteMeshPaths T A
      rw [RateChain.uncappedJumpHoldPath]
      exact finiteArrivalPath_mem_finiteMeshPaths hT _ _
  · exact Eventually.of_forall fun p => by
      change R'.uncappedJumpHoldPath hT id p ∈ finiteMeshPaths T B
      rw [RateChain.uncappedJumpHoldPath]
      exact finiteArrivalPath_mem_finiteMeshPaths hT _ _
  · intro n t ht
    let F (p : (ℕ → A) × (ℕ → ℝ)) (i : Fin n) := X p (t i)
    let G (w : Fin n → A) (i : Fin n) := g (w i)
    have hF : Measurable F :=
      Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hX
    have hG : Measurable G :=
      Measurable.of_eval fun i => (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i)
    change (R.jumpHoldLaw x).map (G ∘ F) = (R'.jumpHoldLaw (g x)).map (fun p i => Y p (t i))
    rw [← Measure.map_map hG hF,
      show (R.jumpHoldLaw x).map F = _ from
        R.map_uncappedJumpHoldPath_eval_eq_fdd x hT t ht.monotone,
      hL.map_fdd x (fun _ _ hij => ht.monotone hij) (fun i => (t i).property.1),
      R'.map_uncappedJumpHoldPath_eval_eq_fdd (g x) hT t ht.monotone]

end Rhone.MarkovChain.RateChain
