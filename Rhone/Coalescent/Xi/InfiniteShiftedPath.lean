/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.InfinitePathKernel

/-! # Shifting coarsening partition paths to a new starting time -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Filter Topology
open Rhone.MarkovChain Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal

private local instance shiftedPrefixTopology (n : ℕ) :
    TopologicalSpace (Setoid (Fin n)) := ⊥
private local instance shiftedPrefixDiscreteTopology (n : ℕ) :
    DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

private theorem rationalRightEnvelope_eq_of_rightContinuous {X : ℝ≥0 → EInf}
    (hX : Monotone X) (hcont : ∀ t, ContinuousWithinAt X (Set.Ioi t) t)
    (t : ℝ≥0) : rationalRightEnvelope X t = X t := by
  apply Setoid.ext
  intro i j
  rw [rationalRightEnvelope_rel]
  constructor
  · intro h
    let n := max i j + 1
    let a : Fin n := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let b : Fin n := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have hc : ContinuousWithinAt (fun s => restrictInf n (X s)) (Set.Ioi t) t :=
      (continuous_restrictInf n).continuousAt.comp_continuousWithinAt (hcont t)
    have hloc : ∀ᶠ s in 𝓝[>] t, restrictInf n (X s) = restrictInf n (X t) :=
      hc (mem_nhds_discrete.mpr (Set.mem_singleton _))
    obtain ⟨v, hv, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hloc
    obtain ⟨q, htq, hqv⟩ := exists_rat_btwn (show (t : ℝ) < (v : ℝ) from hv)
    have hnn : (0 : ℝ) ≤ (q : ℝ) := t.coe_nonneg.trans htq.le
    have hmem : Real.toNNReal (q : ℝ) ∈ Set.Ioo t v := by
      change (t : ℝ) < (Real.toNNReal (q : ℝ) : ℝ) ∧
        (Real.toNNReal (q : ℝ) : ℝ) < v
      rw [Real.coe_toNNReal _ hnn]
      exact ⟨htq, hqv⟩
    have he := hI hmem
    change restrictInf n (X (Real.toNNReal q)) = restrictInf n (X t) at he
    change (restrictInf n (X t)).r a b
    rw [← he]
    exact h q htq
  · intro h q hq
    have hnn : (0 : ℝ) ≤ (q : ℝ) := t.coe_nonneg.trans hq.le
    apply hX _ h
    change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
    rw [Real.coe_toNNReal _ hnn]
    exact hq.le

variable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
noncomputable def xiShiftedPath (z : GlobalPartitionPath × ℝ≥0) : GlobalPartitionPath :=
  xiGlobalPartitionPath Ξ fun s => z.1.val (z.2 + s)

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem measurable_xiShiftedPath [∀ n, MetricSpace (XiPrefixState n)] :
    Measurable (xiShiftedPath Ξ) := by
  apply (measurable_xiGlobalPartitionPath Ξ).comp
  apply measurable_pi_iff.2
  intro s
  exact measurable_globalPartitionPath_jointEval.comp
    (measurable_fst.prodMk (measurable_snd.add_const s))

/-- Source: ethier_kurtz1986, ch. 4, sec. 2. -/
theorem xiShiftedPath_apply (p : GlobalPartitionPath) (hp : Monotone p.val) (t s : ℝ≥0) :
    (xiShiftedPath Ξ (p, t)).val s = p.val (t + s) := by
  rw [xiShiftedPath, xiGlobalPartitionPath_apply]
  change rationalRightEnvelope (fun u => p.val (t + u)) s = p.val (t + s)
  apply rationalRightEnvelope_eq_of_rightContinuous
  · exact hp.comp (fun _ _ h => add_le_add_right h t)
  · intro u
    apply (p.property.isRightContinuous (t + u)).comp
    · exact (continuous_const.add continuous_id).continuousWithinAt
    · exact fun _ h => add_lt_add_right h t

/-- Source: schweinsberg2000, sec. 3, Prop. 12, pp. 11–12. -/
theorem monotone_xiGlobalPartitionPath (p : ℝ≥0 → EInf) :
    Monotone (xiGlobalPartitionPath Ξ p).val := by
  intro s t hst
  rw [xiGlobalPartitionPath_apply, xiGlobalPartitionPath_apply]
  exact (xiProcess_correct Ξ).2.2.1 p hst

end Rhone.Coalescent.ExchangeablePartition
