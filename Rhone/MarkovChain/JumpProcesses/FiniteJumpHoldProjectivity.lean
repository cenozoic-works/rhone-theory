/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FiniteDimLaw
public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw
public import Rhone.MarkovChain.JumpProcesses.RateLumpingCylinder
public import Rhone.MarkovChain.PathConvergence.SkorokhodStateMap

/-! # Compact path projectivity from finite-dimensional laws -/

@[expose] public section

namespace Rhone.MarkovChain.RateChain

open Filter MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem Lumps.map_finiteJumpHoldPath_of_fdd {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T A)] [BorelSpace (D T A)]
    [MeasurableSpace (D T B)] [BorelSpace (D T B)]
    {R : RateChain A} {R' : RateChain B} {g : A → B} (hL : R.Lumps g R')
    (x : A) {k l : ℕ}
    (hFdd : ∀ (n : ℕ) (t : Fin n → Set.Icc (0 : ℝ) T), StrictMono t →
      (R.jumpHoldLaw x).map (fun p i => R.finiteJumpHoldPath (k := k) hT id p (t i)) =
        R.fdd x (fun i => (t i : ℝ)))
    (hFdd' : ∀ (n : ℕ) (t : Fin n → Set.Icc (0 : ℝ) T), StrictMono t →
      (R'.jumpHoldLaw (g x)).map (fun p i => R'.finiteJumpHoldPath (k := l) hT id p (t i)) =
        R'.fdd (g x) (fun i => (t i : ℝ))) :
    ((R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := k) hT id)).map
      (skorokhodStateMap (continuous_of_discreteTopology : Continuous g)) =
        (R'.jumpHoldLaw (g x)).map (R'.finiteJumpHoldPath (k := l) hT id) := by
  let M := skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)
  let L := R.finiteJumpHoldPath (k := k) hT id
  let Y := R'.finiteJumpHoldPath (k := l) hT id
  have hM : Measurable M := (continuous_skorokhodStateMap_finite hT.le g).measurable
  have hLmeas : Measurable L := R.measurable_finiteJumpHoldPath hT id
  have hY : Measurable Y := R'.measurable_finiteJumpHoldPath hT id
  change ((R.jumpHoldLaw x).map L).map M = (R'.jumpHoldLaw (g x)).map Y
  rw [Measure.map_map hM hLmeas]
  apply map_eq_of_skorokhodOrderedEvalMarginals hT.le (hM.comp hLmeas) hY
  · exact Eventually.of_forall fun p =>
      skorokhodStateMap_mem_finiteMeshPaths (continuous_of_discreteTopology : Continuous g)
        (finiteArrivalPath_mem_finiteMeshPaths hT _ _)
  · exact Eventually.of_forall fun p => finiteArrivalPath_mem_finiteMeshPaths hT _ _
  · intro n t ht
    let F (p : (ℕ → A) × (ℕ → ℝ)) (i : Fin n) := L p (t i)
    let G (w : Fin n → A) (i : Fin n) := g (w i)
    have hF : Measurable F :=
      Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hLmeas
    have hG : Measurable G :=
      Measurable.of_eval fun i => (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i)
    have hMono : Monotone (fun i => (t i : ℝ)) := fun i j hij => ht.monotone hij
    change (R.jumpHoldLaw x).map (G ∘ F) =
      (R'.jumpHoldLaw (g x)).map (fun p i => Y p (t i))
    rw [← Measure.map_map hG hF, show (R.jumpHoldLaw x).map F = _ from hFdd n t ht,
      hL.map_fdd x hMono (fun i => (t i).property.1), hFdd' n t ht]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_finiteJumpHoldPath_of_ordered_cylinders {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T A)] [BorelSpace (D T A)]
    [MeasurableSpace (D T B)] [BorelSpace (D T B)]
    (R : RateChain A) (R' : RateChain B) (g : A → B) (x : A) {k l : ℕ}
    (hCyl : ∀ (n : ℕ) (t : Fin n → Set.Icc (0 : ℝ) T), StrictMono t →
      ∀ z : Fin n → B,
        (R.jumpHoldLaw x).real {p | ∀ i, R.finiteJumpHoldPath (k := k) hT g p (t i) = z i} =
          (R'.jumpHoldLaw (g x)).real
            {p | ∀ i, R'.finiteJumpHoldPath (k := l) hT id p (t i) = z i}) :
    ((R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := k) hT id)).map
      (skorokhodStateMap (continuous_of_discreteTopology : Continuous g)) =
        (R'.jumpHoldLaw (g x)).map (R'.finiteJumpHoldPath (k := l) hT id) := by
  let M := skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)
  let L := R.finiteJumpHoldPath (k := k) hT id
  let X := R.finiteJumpHoldPath (k := k) hT g
  let Y := R'.finiteJumpHoldPath (k := l) hT id
  have hM : Measurable M := (continuous_skorokhodStateMap_finite hT.le g).measurable
  have hL : Measurable L := R.measurable_finiteJumpHoldPath hT id
  have hX : Measurable X := R.measurable_finiteJumpHoldPath hT g
  have hY : Measurable Y := R'.measurable_finiteJumpHoldPath hT id
  have hEq : M ∘ L = X := funext fun p =>
    R.skorokhodStateMap_finiteJumpHoldPath (continuous_of_discreteTopology : Continuous g) hT id p
  change ((R.jumpHoldLaw x).map L).map M = (R'.jumpHoldLaw (g x)).map Y
  rw [Measure.map_map hM hL, hEq]
  apply map_eq_of_skorokhodOrderedEvalMarginals hT.le hX hY
  · exact Eventually.of_forall fun _ => finiteArrivalPath_mem_finiteMeshPaths hT _ _
  · exact Eventually.of_forall fun _ => finiteArrivalPath_mem_finiteMeshPaths hT _ _
  · intro n t ht
    have hF : Measurable (fun p i => X p (t i)) :=
      Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hX
    have hG : Measurable (fun p i => Y p (t i)) :=
      Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hY
    apply Measure.ext_of_singleton
    intro z
    rw [Measure.map_apply hF (measurableSet_singleton z),
      Measure.map_apply hG (measurableSet_singleton z)]
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hFset : (fun p i => X p (t i)) ⁻¹' {z} = {p | ∀ i, X p (t i) = z i} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    have hGset : (fun p i => Y p (t i)) ⁻¹' {z} = {p | ∀ i, Y p (t i) = z i} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    rw [hFset, hGset]
    exact hCyl n t ht z

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem Lumps.map_finiteJumpHoldPath_of_strict_ranks {A B U V : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B]
    [PartialOrder U] [PartialOrder V]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T A)] [BorelSpace (D T A)]
    [MeasurableSpace (D T B)] [BorelSpace (D T B)]
    {R : RateChain A} {R' : RateChain B} {g : A → B} (hL : R.Lumps g R')
    (rank : A → U) (rank' : B → V)
    (hR : ∀ a b, a ≠ b → R.Q a b ≠ 0 → rank a < rank b)
    (hR' : ∀ a b, a ≠ b → R'.Q a b ≠ 0 → rank' a < rank' b)
    (x : A) {k l : ℕ} (hk : Fintype.card A ≤ k + 1) (hl : Fintype.card B ≤ l + 1) :
    ((R.jumpHoldLaw x).map (R.finiteJumpHoldPath (k := k) hT id)).map
      (skorokhodStateMap (continuous_of_discreteTopology : Continuous g)) =
        (R'.jumpHoldLaw (g x)).map (R'.finiteJumpHoldPath (k := l) hT id) := by
  apply map_finiteJumpHoldPath_of_ordered_cylinders hT R R' g x
  intro n t ht z
  cases n with
  | zero => simp
  | succ n =>
    exact hL.jumpHoldLaw_real_finiteJumpHoldPath_cylinder_lumps rank rank' hR hR' x hT hk hl
      t ht.monotone z

end Rhone.MarkovChain.RateChain
