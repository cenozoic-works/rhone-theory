/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Rhone.Probability.Skorokhod.FiniteTimeAlignment
public import Rhone.External.RandomTrees.Skorokhod.Basic

/-! # Skorokhod convergence of finite marked meshes -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology
open Rhone.MarkovChain.External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_j1_timeMeshStep {n : ℕ} {T : ℝ} {S ι : Type*} [MetricSpace S] {f : Filter ι}
    (a : Fin (n + 2) → Set.Icc (0 : ℝ) T) (b : ι → Fin (n + 2) → Set.Icc (0 : ℝ) T)
    (ha : StrictMono a) (hb : ∀ m, StrictMono (b m))
    (ha₀ : (a 0 : ℝ) = 0) (hb₀ : ∀ m, (b m 0 : ℝ) = 0)
    (ha₁ : (a (Fin.last (n + 1)) : ℝ) = T) (hb₁ : ∀ m, (b m (Fin.last (n + 1)) : ℝ) = T)
    (z : Fin (n + 2) → S)
    (h : ∀ i, Tendsto (fun m => (b m i : ℝ)) f (𝓝 (a i : ℝ))) :
    Tendsto (fun m => (⟨timeMeshStep (b m) (hb₀ m) z,
      isCadlag_timeMeshStep (b m) (hb₀ m) z⟩ : D T S)) f
      (𝓝 (⟨timeMeshStep a ha₀ z, isCadlag_timeMeshStep a ha₀ z⟩ : D T S)) := by
  obtain ⟨σ, hpath, hshift⟩ := convergent_timeMeshStep_alignment a b ha hb ha₀ hb₀ ha₁ hb₁ z h
  refine tendsto_iff_exists_timeChange.2 ⟨σ, hshift, ?_⟩
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨a 0⟩
  simpa only [coe_mk, hpath, dist_self, ciSup_const] using
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) f (𝓝 0))

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
abbrev StrictTimeMesh (n : ℕ) (T : ℝ) :=
  {a : Fin (n + 2) → Set.Icc (0 : ℝ) T //
    StrictMono a ∧ (a 0 : ℝ) = 0 ∧ (a (Fin.last (n + 1)) : ℝ) = T}

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def timeMeshPath {n : ℕ} {T : ℝ} {S : Type*} [TopologicalSpace S]
    (a : StrictTimeMesh n T) (z : Fin (n + 2) → S) : D T S :=
  ⟨timeMeshStep a.val a.property.2.1 z, isCadlag_timeMeshStep a.val a.property.2.1 z⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem dist_timeMeshPath_same_mesh_le {n : ℕ} {T : ℝ} {S : Type*} [MetricSpace S]
    (a : StrictTimeMesh n T) (z w : Fin (n + 2) → S) :
    dist (timeMeshPath a z) (timeMeshPath a w) ≤ ∑ i, dist (z i) (w i) := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨a.val 0⟩
  apply (dist_le_iSup_dist _ _).trans
  apply ciSup_le
  intro x
  simp only [timeMeshPath, coe_mk, timeMeshStep]
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ _)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendsto_timeMeshPath {n : ℕ} {T : ℝ} {S ι : Type*} [MetricSpace S] {f : Filter ι}
    {a : StrictTimeMesh n T} {b : ι → StrictTimeMesh n T}
    {z : Fin (n + 2) → S} {w : ι → Fin (n + 2) → S}
    (hb : Tendsto b f (𝓝 a)) (hw : Tendsto w f (𝓝 z)) :
    Tendsto (fun m => timeMeshPath (b m) (w m)) f (𝓝 (timeMeshPath a z)) := by
  have htime (i : Fin (n + 2)) : Tendsto (fun m => ((b m).val i : ℝ)) f (𝓝 (a.val i : ℝ)) := by
    have hcont : Continuous fun c : StrictTimeMesh n T => (c.val i : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    exact hcont.continuousAt.tendsto.comp hb
  have hm : Tendsto (fun m => timeMeshPath (b m) z) f (𝓝 (timeMeshPath a z)) :=
    tendsto_j1_timeMeshStep a.val (fun m => (b m).val) a.property.1 (fun m => (b m).property.1)
      a.property.2.1 (fun m => (b m).property.2.1) a.property.2.2
      (fun m => (b m).property.2.2) z htime
  have hmark (i : Fin (n + 2)) : Tendsto (fun m => dist (w m i) (z i)) f (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((continuous_apply i).continuousAt.tendsto.comp hw)
  have hsum : Tendsto (fun m => ∑ i, dist (w m i) (z i)) f (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hmark i)
  have hupper : Tendsto (fun m => (∑ i, dist (w m i) (z i)) +
      dist (timeMeshPath (b m) z) (timeMeshPath a z)) f (𝓝 0) := by
    simpa only [add_zero] using hsum.add (tendsto_iff_dist_tendsto_zero.1 hm)
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) hupper
  exact (dist_triangle _ (timeMeshPath (b m) z) _).trans
    (add_le_add_left (dist_timeMeshPath_same_mesh_le (b m) (w m) z) _)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_timeMeshPath {n : ℕ} {T : ℝ} {S : Type*} [MetricSpace S] :
    Continuous (fun p : StrictTimeMesh n T × (Fin (n + 2) → S) => timeMeshPath p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_timeMeshPath continuous_fst.continuousAt continuous_snd.continuousAt

open MeasureTheory in
/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_timeMeshPath_of_ae_tendsto {n : ℕ} {T : ℝ}
    {S ι Ω : Type*} [MetricSpace S] [MeasurableSpace Ω]
    [MeasurableSpace (StrictTimeMesh n T × (Fin (n + 2) → S))]
    [OpensMeasurableSpace (StrictTimeMesh n T × (Fin (n + 2) → S))]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    {f : Filter ι} [f.IsCountablyGenerated] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a : Ω → StrictTimeMesh n T × (Fin (n + 2) → S)}
    {b : ι → Ω → StrictTimeMesh n T × (Fin (n + 2) → S)}
    (ha : AEMeasurable a μ) (hb : ∀ m, AEMeasurable (b m) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun m => b m ω) f (𝓝 (a ω))) :
    TendstoInDistribution (fun m ω => timeMeshPath (b m ω).1 (b m ω).2) f
      (fun ω => timeMeshPath (a ω).1 (a ω).2) (fun _ => μ) μ := by
  refine tendstoInDistribution_of_ae_tendsto
    (fun m => continuous_timeMeshPath.measurable.comp_aemeasurable (hb m))
    (continuous_timeMeshPath.measurable.comp_aemeasurable ha) ?_
  exact h.mono fun ω hω => continuous_timeMeshPath.continuousAt.tendsto.comp hω

end Rhone.MarkovChain
