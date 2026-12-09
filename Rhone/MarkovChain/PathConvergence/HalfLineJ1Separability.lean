/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1BorelEquality
public import Mathlib.Topology.UniformSpace.Cauchy

/-! # Separability of half-line J1 for separable metric states -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology TopologicalSpace
open scoped NNReal

private def prefixWithTail {E : Type*} (e : E) {m : ℕ} (a : Fin (m + 1) → E)
    (k : ℕ) : E :=
  if hk : k < m + 1 then a ⟨k,hk⟩ else e

private noncomputable def finiteGridFamily {E : Type*} [TopologicalSpace E]
    (S : Set E) (e : E) : Set (HalfLineCadlag E) :=
  ⋃ n : ℕ, ⋃ m : ℕ,
    Set.range (fun a : Fin (m + 1) → S =>
      HalfLineCadlag.grid (HalfLineCadlag.gridSpacing_pos n) (prefixWithTail e (fun j => (a j).val)))

theorem separableSpace_averagedHalfLineTopology (E : Type*) [MetricSpace E] [SeparableSpace E] :
    @SeparableSpace (HalfLineCadlag E) (averagedHalfLineTopology E) := by
  classical
  let : MetricSpace (HalfLineCadlag E) := averagedHalfLineMetric E
  let : TopologicalSpace (HalfLineCadlag E) :=
    (averagedHalfLineMetric E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hSep : SeparableSpace (HalfLineCadlag E) := by
    by_cases hE : Nonempty E
    · obtain ⟨e⟩ := hE
      obtain ⟨S,hS,hDense⟩ := exists_countable_dense E
      let : Countable S := hS.to_subtype
      refine ⟨⟨finiteGridFamily S e, ?_, ?_⟩⟩
      · exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_range _
      · intro p
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        have hhalf : 0 < ε / 2 := by positivity
        have ht : Tendsto (fun n => p.gridApprox n) atTop (𝓝 p) := by
          change Tendsto (fun n => p.gridApprox n) atTop (@nhds _
            (averagedHalfLineMetric E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p)
          rw [averagedHalfLineMetric_topology]
          exact p.tendsto_gridApprox
        obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht (ε / 2) hhalf).exists
        obtain ⟨H,_,δ,hδ,hBridge⟩ :=
          exists_horizon_for_averagedHalfLineMetric (E := E) hhalf
        let c := HalfLineCadlag.gridSpacing n
        have hc : 0 < c := HalfLineCadlag.gridSpacing_pos n
        let m := ⌊(H : ℝ) / c⌋₊
        have ha (j : Fin (m + 1)) :
            ∃ a : S, dist (p.val (HalfLineCadlag.sampleTime n j.val)) a.val < δ := by
          obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp (hDense _) δ hδ
          exact ⟨⟨z,hz⟩,by simpa only [dist_comm] using hd⟩
        choose a ha' using ha
        let q := HalfLineCadlag.grid (HalfLineCadlag.gridSpacing_pos n)
          (prefixWithTail e (fun j => (a j).val))
        have hq : q ∈ finiteGridFamily S e :=
          Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨m,Set.mem_range_self a⟩⟩
        have hg : dist (p.gridApprox n) q < ε / 2 := by
          apply hBridge
          intro t htH
          let k := ⌊(t : ℝ) / c⌋₊
          have hk : k < m+1 := Nat.lt_succ_of_le
            (Nat.floor_mono (div_le_div_of_nonneg_right htH hc.le))
          change dist (p.val (HalfLineCadlag.sampleTime n k))
            (prefixWithTail e (fun j => (a j).val) k) ≤ δ
          rw [prefixWithTail, dite_eq_left hk]
          exact (ha' ⟨k,hk⟩).le
        refine ⟨q,hq,?_⟩
        exact (dist_triangle p (p.gridApprox n) q).trans_lt
          (add_lt_add (by simpa only [dist_comm] using hn) hg |>.trans_eq (by ring))
    · have : IsEmpty (HalfLineCadlag E) := ⟨fun p => hE ⟨p.val 0⟩⟩
      refine ⟨⟨∅,Set.countable_empty,?_⟩⟩
      intro p
      exact isEmptyElim p
  change @SeparableSpace (HalfLineCadlag E)
    (averagedHalfLineMetric E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace at hSep
  rwa [averagedHalfLineMetric_topology] at hSep

theorem secondCountable_averagedHalfLineTopology (E : Type*) [MetricSpace E] [SeparableSpace E] :
    @SecondCountableTopology (HalfLineCadlag E) (averagedHalfLineTopology E) := by
  have hSep := separableSpace_averagedHalfLineTopology E
  rw [← averagedHalfLineUniformity_toTopology] at hSep ⊢
  exact @UniformSpace.secondCountable_of_separable (HalfLineCadlag E)
    (averagedHalfLineUniformity E) (averagedHalfLineUniformity_countable E) hSep

end Rhone.MarkovChain
