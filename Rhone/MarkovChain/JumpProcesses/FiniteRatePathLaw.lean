/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity
public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness

/-! # The uncapped probability law of a finite rate chain -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Topology External.RandomTrees.Skorokhod
open scoped ENNReal

theorem measurableSet_finiteMeshPaths {T : ℝ} {A : Type*} [MetricSpace A] [Finite A]
    [MeasurableSpace (D T A)] [BorelSpace (D T A)] : MeasurableSet (finiteMeshPaths T A) := by
  let d (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let K (j : ℕ) := {f : D T A | ∃ n ≤ j, ∃ a : StrictTimeMesh n T, ∃ z : Fin (n + 2) → A,
    (∀ i k, i < k → (a.val i : ℝ) + d j ≤ (a.val k : ℝ)) ∧ f = timeMeshPath a z}
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hK (j : ℕ) : IsCompact (K j) :=
    isCompact_separated_timeMeshPaths (by dsimp [d]; positivity) j
  have he : finiteMeshPaths T A = ⋃ j : ℕ, K j := by
    ext f
    constructor
    · intro hf
      obtain ⟨n, ⟨a, z⟩, rfl⟩ := Set.mem_iUnion.mp hf
      have hsmall : ∀ᶠ j in atTop, ∀ i k : Fin (n + 2), i < k →
          (a.val i : ℝ) + d j ≤ (a.val k : ℝ) := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
        by_cases hik : i < k
        · have hgap : 0 < (a.val k : ℝ) - (a.val i : ℝ) := sub_pos.mpr (a.property.1 hik)
          exact (hd.eventually_lt_const hgap).mono fun j hj _ => by linarith
        · exact Eventually.of_forall fun _ hl => (hik hl).elim
      obtain ⟨j, hjn, hj⟩ := ((eventually_ge_atTop n).and hsmall).exists
      exact Set.mem_iUnion.mpr ⟨j, n, hjn, a, z, hj, rfl⟩
    · intro hf
      obtain ⟨j, n, _, a, z, _, rfl⟩ := Set.mem_iUnion.mp hf
      exact Set.mem_iUnion.mpr ⟨n, (a, z), rfl⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => (hK j).isClosed.measurableSet

namespace RateChain

variable {A : Type*} [Fintype A] [DecidableEq A] [MetricSpace A]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]
  {T : ℝ} [MeasurableSpace (D T A)] [BorelSpace (D T A)]

noncomputable def pathProbabilityMeasure (R : RateChain A) (x : A) (hT : 0 < T) :
    ProbabilityMeasure (D T A) :=
  ⟨(R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT id),
    (Measure.isProbabilityMeasure_map_iff
      (R.measurable_uncappedJumpHoldPath hT id).aemeasurable).mpr inferInstance⟩

theorem pathProbabilityMeasure_real_cylinder (R : RateChain A) (x : A) (hT : 0 < T)
    {n : ℕ} (t : Fin n → Set.Icc (0 : ℝ) T) (ht : Monotone t) (y : Fin n → A) :
    (R.pathProbabilityMeasure x hT : Measure (D T A)).real {p | ∀ i, p (t i) = y i} =
      R.fddMass x (fun i => (t i : ℝ)) y := by
  let E (p : D T A) (i : Fin n) := p (t i)
  have hE : Measurable E := measurable_pi_iff.2 fun i => measurable_skorokhod_eval_finite (t i)
  have hpre : E ⁻¹' ({y} : Set (Fin n → A)) = {p | ∀ i, p (t i) = y i} := by
    ext p
    change E p = y ↔ ∀ i, p (t i) = y i
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [← hpre, ← map_measureReal_apply hE (measurableSet_singleton _)]
  have he : (R.pathProbabilityMeasure x hT : Measure (D T A)).map E =
      R.fdd x (fun i => (t i : ℝ)) := by
    change ((R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT id)).map E = _
    rw [Measure.map_map hE (R.measurable_uncappedJumpHoldPath hT id)]
    exact R.map_uncappedJumpHoldPath_eval_eq_fdd x hT t ht
  rw [he, measureReal_def, R.fdd_apply_singleton, ENNReal.toReal_ofReal]
  exact R.fddMass_nonneg x (fun _ _ h => ht h) (fun i => (t i).property.1) y

theorem pathProbabilityMeasure_ae_finiteMesh (R : RateChain A) (x : A) (hT : 0 < T) :
    ∀ᵐ p ∂(R.pathProbabilityMeasure x hT : Measure (D T A)), p ∈ finiteMeshPaths T A := by
  change ∀ᵐ p ∂(R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT id), p ∈ finiteMeshPaths T A
  apply (ae_map_iff (p := fun p : D T A => p ∈ finiteMeshPaths T A)
    (R.measurable_uncappedJumpHoldPath hT id).aemeasurable measurableSet_finiteMeshPaths).2
  refine Eventually.of_forall fun p => ?_
  rw [RateChain.uncappedJumpHoldPath]
  exact finiteArrivalPath_mem_finiteMeshPaths hT _ _

end RateChain

end Rhone.MarkovChain
