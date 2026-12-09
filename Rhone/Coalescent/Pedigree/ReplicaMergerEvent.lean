/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaHazard
public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart

/-! # A pathwise probability bound for mergers during replica overlaps -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset Function

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem mendelReplicaChain_kernel_eq_stepLaw (s : MendelReplicaState I A B) :
    (mendelReplicaChain I A B).kernel s = mendelReplicaStepLaw s := by
  apply Measure.ext_of_singleton
  intro y
  rw [FinChain.kernel_apply_singleton]
  change ENNReal.ofReal ((mendelReplicaStepLaw s).real {y}) = _
  rw [ofReal_measureReal]

theorem mendelReplicaChain_real_overlap_merger_at_eq_integral
    (s : MendelReplicaState I A B) (t : ℕ) :
    ((mendelReplicaChain I A B).pathLaw s).real {w |
      (∃ a b, (w t).1 a = (w t).2 b) ∧ mendelReplicaNewMerger (w t) (w (t + 1))} =
      ∫ w, mendelReplicaOverlapMergerHazard (w t) ∂(mendelReplicaChain I A B).pathLaw s := by
  classical
  let S := MendelReplicaState I A B
  let C := mendelReplicaChain I A B
  let U (r : S) : Set (ℕ → S) := {w | w t = r}
  let V (r : S) : Set S := if ∃ a b, r.1 a = r.2 b then {z | mendelReplicaNewMerger r z} else ∅
  let W (r : S) : Set (ℕ → S) := U r ∩ (fun w => w (t + 1)) ⁻¹' V r
  have hW : {w : ℕ → S | (∃ a b, (w t).1 a = (w t).2 b) ∧
      mendelReplicaNewMerger (w t) (w (t + 1))} = ⋃ r, W r := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨w t, rfl, by simp [V, hw.1, hw.2]⟩
    · intro hw
      obtain ⟨r, hr, hw⟩ := Set.mem_iUnion.mp hw
      have hr' : w t = r := hr
      subst r
      by_cases h : ∃ a b, (w t).1 a = (w t).2 b
      · exact ⟨h, by simpa [V, h] using hw⟩
      · simp [V, h] at hw
  have hDis : Pairwise (Disjoint on W) := by
    intro r q hrq
    exact Set.disjoint_left.mpr fun w hr hq => hrq
      ((show w t = r from hr.1).symm.trans hq.1)
  have hMeas (r : S) : MeasurableSet (W r) := by
    change MeasurableSet ((fun w : ℕ → S => w t) ⁻¹' {r} ∩
      (fun w => w (t + 1)) ⁻¹' V r)
    exact (measurable_pi_apply t (measurableSet_singleton r)).inter
      (measurable_pi_apply (t + 1) MeasurableSet.of_discrete)
  rw [hW, measureReal_iUnion_fintype hDis hMeas, C.integral_eval, C.expectN_apply]
  apply sum_congr rfl
  intro r _
  have hRaw := C.toProcess.pathLaw_real_inter_eval_succ_of_state s t
    (DiscreteProcess.measurable_eval_piLE t (measurableSet_singleton r))
    r (fun _ h => h) (A := V r) MeasurableSet.of_discrete
  change (C.pathLaw s).real (W r) = (C.pathLaw s).real (U r) * (C.kernel r).real (V r) at hRaw
  rw [hRaw, C.pathLaw_real_eval, mendelReplicaChain_kernel_eq_stepLaw]
  have hHaz : (mendelReplicaStepLaw r).real (V r) = mendelReplicaOverlapMergerHazard r := by
    by_cases h : ∃ a b, r.1 a = r.2 b <;> simp [V, mendelReplicaOverlapMergerHazard,
      mendelAnyCrossSlot, h]; rfl
  rw [hHaz]

theorem mendelReplicaChain_real_exists_overlap_merger_le
    (s : MendelReplicaState I A B) (T : ℕ) :
    ((mendelReplicaChain I A B).pathLaw s).real {w | ∃ t < T,
      (∃ a b, (w t).1 a = (w t).2 b) ∧ mendelReplicaNewMerger (w t) (w (t + 1))} ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (2 * (Fintype.card I : ℝ))) *
        (2 * mendelCrossSlotCount s +
          (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ)) := by
  let C := mendelReplicaChain I A B
  let E (t : ℕ) : Set (ℕ → MendelReplicaState I A B) :=
    {w | (∃ a b, (w t).1 a = (w t).2 b) ∧ mendelReplicaNewMerger (w t) (w (t + 1))}
  have hEvent : {w | ∃ t < T,
      (∃ a b, (w t).1 a = (w t).2 b) ∧ mendelReplicaNewMerger (w t) (w (t + 1))} =
      ⋃ t ∈ range T, E t := by
    ext w
    simp [E, and_left_comm]
  rw [hEvent]
  calc
    _ ≤ ∑ t ∈ range T, (C.pathLaw s).real (E t) := measureReal_biUnion_finset_le _ _
    _ = ∫ w, ∑ t ∈ range T, mendelReplicaOverlapMergerHazard (w t) ∂C.pathLaw s := by
      rw [integral_finsetSum _ (fun t _ => C.integrable_eval mendelReplicaOverlapMergerHazard t s)]
      exact sum_congr rfl fun t _ => mendelReplicaChain_real_overlap_merger_at_eq_integral s t
    _ ≤ _ := integral_mendelReplicaChain_cumulative_overlap_merger_hazard_le s T

end Rhone.Coalescent.PedigreeConditioning
