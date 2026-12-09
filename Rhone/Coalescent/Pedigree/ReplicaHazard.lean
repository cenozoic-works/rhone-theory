/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaOverlap

/-! # Cumulative merger hazard during shared-pedigree replica overlaps -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I]

def mendelReplicaNewMerger (s r : MendelReplicaState I A B) : Prop :=
  (∃ a a', s.1 a ≠ s.1 a' ∧ r.1 a = r.1 a') ∨
    (∃ b b', s.2 b ≠ s.2 b' ∧ r.2 b = r.2 b')

variable [Fintype A] [Fintype B]

theorem mendelReplicaRow_real_new_merger_le (s : MendelReplicaState I A B)
    (μ : Measure (MendelReplicaState I A B)) [IsProbabilityMeasure μ]
    (hFst : μ.map Prod.fst = annealedMendelSampleStepLaw s.1)
    (hSnd : μ.map Prod.snd = annealedMendelSampleStepLaw s.2) :
    μ.real {r | mendelReplicaNewMerger s r} ≤
      ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) /
        (2 * (Fintype.card I : ℝ)) := by
  let E (ab : A × A) : Set (MendelReplicaState I A B) :=
    {r | s.1 ab.1 ≠ s.1 ab.2 ∧ r.1 ab.1 = r.1 ab.2}
  let F (ab : B × B) : Set (MendelReplicaState I A B) :=
    {r | s.2 ab.1 ≠ s.2 ab.2 ∧ r.2 ab.1 = r.2 ab.2}
  let p : ℝ := 1 / (2 * (Fintype.card I : ℝ))
  have hEvent : {r | mendelReplicaNewMerger s r} = (⋃ ab, E ab) ∪ (⋃ ab, F ab) := by
    ext r
    simp [mendelReplicaNewMerger, E, F]
  have hE (ab : A × A) : μ.real (E ab) ≤ p := by
    by_cases h : s.1 ab.1 = s.1 ab.2
    · have hZero : E ab = ∅ := by ext r; simp [E, h]
      rw [hZero, measureReal_empty]
      positivity
    · have hEq : E ab = Prod.fst ⁻¹' {r : A → GeneSlot I | r ab.1 = r ab.2} := by
        ext r
        simp [E, h]
      rw [hEq, ← map_measureReal_apply measurable_fst MeasurableSet.of_discrete,
        hFst,
        annealedMendelSampleStepLaw_real_same_pair_of_distinct s.1 h]
  have hF (ab : B × B) : μ.real (F ab) ≤ p := by
    by_cases h : s.2 ab.1 = s.2 ab.2
    · have hZero : F ab = ∅ := by ext r; simp [F, h]
      rw [hZero, measureReal_empty]
      positivity
    · have hEq : F ab = Prod.snd ⁻¹' {r : B → GeneSlot I | r ab.1 = r ab.2} := by
        ext r
        simp [F, h]
      rw [hEq, ← map_measureReal_apply measurable_snd MeasurableSet.of_discrete,
        hSnd,
        annealedMendelSampleStepLaw_real_same_pair_of_distinct s.2 h]
  rw [hEvent]
  calc
    _ ≤ μ.real (⋃ ab, E ab) + μ.real (⋃ ab, F ab) := measureReal_union_le _ _
    _ ≤ (∑ ab, μ.real (E ab)) + (∑ ab, μ.real (F ab)) :=
      add_le_add (measureReal_iUnion_fintype_le E) (measureReal_iUnion_fintype_le F)
    _ ≤ (∑ _ : A × A, p) + (∑ _ : B × B, p) :=
      add_le_add (sum_le_sum fun ab _ => hE ab) (sum_le_sum fun ab _ => hF ab)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, p]
      ring

theorem mendelReplicaStepLaw_real_new_merger_le (s : MendelReplicaState I A B) :
    (mendelReplicaStepLaw s).real {r | mendelReplicaNewMerger s r} ≤
      ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) /
        (2 * (Fintype.card I : ℝ)) :=
  mendelReplicaRow_real_new_merger_le s _ (map_mendelReplicaStepLaw_fst s)
    (map_mendelReplicaStepLaw_snd s)

variable [DecidableEq A] [DecidableEq B]

noncomputable def mendelReplicaOverlapMergerHazard (s : MendelReplicaState I A B) : ℝ :=
  mendelAnyCrossSlot s * (mendelReplicaStepLaw s).real {r | mendelReplicaNewMerger s r}

theorem integral_mendelReplicaChain_cumulative_overlap_merger_hazard_le
    (s : MendelReplicaState I A B) (T : ℕ) :
    (∫ w, ∑ t ∈ range T, mendelReplicaOverlapMergerHazard (w t)
        ∂(mendelReplicaChain I A B).pathLaw s) ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (2 * (Fintype.card I : ℝ))) *
        (2 * mendelCrossSlotCount s +
          (T : ℝ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / (Fintype.card I : ℝ)) := by
  let C := mendelReplicaChain I A B
  let K : ℝ := ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) /
    (2 * (Fintype.card I : ℝ))
  have hK : 0 ≤ K := by positivity
  have hPoint (r : MendelReplicaState I A B) :
      mendelReplicaOverlapMergerHazard r ≤ K * mendelAnyCrossSlot r := by
    have hOverlap : 0 ≤ mendelAnyCrossSlot r := by
      simp only [mendelAnyCrossSlot]
      split_ifs <;> norm_num
    rw [mendelReplicaOverlapMergerHazard, mul_comm K]
    exact mul_le_mul_of_nonneg_left (mendelReplicaStepLaw_real_new_merger_le r) hOverlap
  change (∫ w, ∑ t ∈ range T, mendelReplicaOverlapMergerHazard (w t) ∂C.pathLaw s) ≤ K * _
  rw [integral_finsetSum _ (fun t _ => C.integrable_eval mendelReplicaOverlapMergerHazard t s)]
  simp_rw [C.integral_eval]
  calc
    _ ≤ ∑ t ∈ range T, C.expectN t (K • mendelAnyCrossSlot) s :=
      sum_le_sum fun t _ => C.expectN_mono t hPoint s
    _ = K * ∑ t ∈ range T, C.expectN t mendelAnyCrossSlot s := by
      simp only [C.expectN_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mendelReplicaChain_sum_expectN_anyCrossSlot_le s T) hK

end Rhone.Coalescent.PedigreeConditioning
