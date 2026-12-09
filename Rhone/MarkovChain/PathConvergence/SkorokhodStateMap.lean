/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath

/-! # Relabeling states in compact Skorokhod paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def skorokhodStateMap {T : ℝ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hg : Continuous g) (f : D T A) : D T B :=
  ⟨g ∘ f, (External.RandomTrees.Skorokhod.isCadlag f).continuous_comp hg⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
@[simp] theorem skorokhodStateMap_apply {T : ℝ} {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {g : A → B} (hg : Continuous g) (f : D T A)
    (t : Set.Icc (0 : ℝ) T) : skorokhodStateMap hg f t = g (f t) := rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_skorokhodStateMap {T : ℝ} {A B : Type*} [MetricSpace A] [MetricSpace B]
    (hT : 0 ≤ T) {g : A → B} (hg : UniformContinuous g) :
    Continuous (skorokhodStateMap (T := T) hg.continuous) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, ht, hv⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D T A → D T A) (𝓝 f) (𝓝 f))
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  let F := skorokhodStateMap (T := T) hg.continuous
  change Tendsto F (𝓝 f) (𝓝 (F f))
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨σ, ht, ?_⟩
  have hBound (u : D T B) (σ' : TimeChange T) :
      BddAbove (Set.range fun t => dist (u (σ' t)) (F f t)) := by
    simpa only [dist_comm] using bddAbove_range_dist (F f) u σ'
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun u => ha.trans_le (le_ciSup_of_le (hBound (F u) (σ u))
      ⟨0, le_rfl, hT⟩ dist_nonneg)
  · intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hg (ε / 2) (by positivity)
    filter_upwards [hv.eventually_lt_const hδ] with u hu
    have hsup : (⨆ t, dist (F u (σ u t)) (F f t)) ≤ ε / 2 := by
      apply ciSup_le
      intro t
      have hb : BddAbove (Set.range fun s => dist (u (σ u s)) (f s)) := by
        simpa only [dist_comm] using bddAbove_range_dist f u (σ u)
      exact (hmod ((le_ciSup hb t).trans_lt hu)).le
    exact hsup.trans_lt (by linarith)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_skorokhodStateMap_finite {T : ℝ} {A B : Type*}
    [MetricSpace A] [MetricSpace B] [Finite A] (hT : 0 ≤ T) (g : A → B) :
    Continuous (skorokhodStateMap (T := T) (continuous_of_discreteTopology : Continuous g)) :=
  continuous_skorokhodStateMap hT
    (CompactSpace.uniformContinuous_of_continuous
      (continuous_of_discreteTopology : Continuous g))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem skorokhodStateMap_mem_finiteMeshPaths {T : ℝ} {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {g : A → B} (hg : Continuous g)
    {f : D T A} (hf : f ∈ finiteMeshPaths T A) :
    skorokhodStateMap hg f ∈ finiteMeshPaths T B := by
  obtain ⟨n, ⟨a, z⟩, rfl⟩ := Set.mem_iUnion.mp hf
  refine Set.mem_iUnion.mpr ⟨n, ⟨⟨a, g ∘ z⟩, ?_⟩⟩
  exact External.RandomTrees.Skorokhod.ext fun _ => rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem skorokhodStateMap_finiteArrivalPath {T : ℝ} {A B : Type*} {k : ℕ}
    [TopologicalSpace A] [TopologicalSpace B] {g : A → B} (hg : Continuous g) (hT : 0 < T)
    (a : Fin k → WithTop ℝ) (z : Fin (k + 1) → A) :
    skorokhodStateMap hg (finiteArrivalPath hT a z) = finiteArrivalPath hT a (g ∘ z) := by
  classical
  unfold finiteArrivalPath
  split
  · rename_i h
    let n := h.choose
    have hz : arrivalPrefixMarks T a (g ∘ z) n =
        g ∘ arrivalPrefixMarks T a z n := by
      funext i
      induction i using Fin.lastCases with
      | cast i => simp only [arrivalPrefixMarks, Fin.lastCases_castSucc, Function.comp_def]
      | last =>
        simp only [arrivalPrefixMarks, Fin.lastCases_last, Function.comp_def]
        split_ifs <;> rfl
    unfold finiteArrivalPiece
    rw [show arrivalPrefixMarks T a (g ∘ z) h.choose =
      g ∘ arrivalPrefixMarks T a z h.choose from hz]
    exact External.RandomTrees.Skorokhod.ext fun _ => rfl
  · exact External.RandomTrees.Skorokhod.ext fun _ => rfl

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem RateChain.skorokhodStateMap_finiteJumpHoldPath {T : ℝ} {A B S : Type*} {k : ℕ}
    [Fintype A] [TopologicalSpace B] [TopologicalSpace S] {g : B → S} (hg : Continuous g)
    (R : RateChain A) (hT : 0 < T) (label : A → B) (p : (ℕ → A) × (ℕ → ℝ)) :
    skorokhodStateMap hg (R.finiteJumpHoldPath (k := k) hT label p) =
      R.finiteJumpHoldPath (k := k) hT (g ∘ label) p :=
  skorokhodStateMap_finiteArrivalPath hg hT _ _

end Rhone.MarkovChain
