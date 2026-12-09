/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaRealization
public import Mathlib.Probability.Moments.Variance

/-! # Conditional partition-event variance from the paired path comparison -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Rhone.MarkovChain

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [DecidableEq A]

def mendelPartitionPrefixEvent (T : ℕ) (E : Set (Fin T → Setoid A)) :
    Set (ℕ → A → GeneSlot I) :=
  {w | (fun i : Fin T => Setoid.ker (w i.val)) ∈ E}

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A] in
theorem measurableSet_mendelPartitionPrefixEvent [Finite I] [Finite A] (T : ℕ)
    (E : Set (Fin T → Setoid A)) :
    MeasurableSet (mendelPartitionPrefixEvent (I := I) T E) := by
  let F : Set (Fin T → A → GeneSlot I) := {z | (fun i => Setoid.ker (z i)) ∈ E}
  change MeasurableSet ((fun (w : ℕ → A → GeneSlot I) (i : Fin T) => w i.val) ⁻¹' F)
  exact (Measurable.of_eval fun i : Fin T => measurable_pi_apply i.val) MeasurableSet.of_discrete

noncomputable def mendelQuenchedPartitionProbability (x : A → GeneSlot I) (T : ℕ)
    (E : Set (Fin T → Setoid A)) (G : ℕ → PedigreeLayer I) : ℝ :=
  (mendelSamplePathLaw G 0 x).real (mendelPartitionPrefixEvent T E)

omit [Nonempty I] [DecidableEq A] in
theorem measurable_mendelQuenchedPartitionProbability (x : A → GeneSlot I) (T : ℕ)
    (E : Set (Fin T → Setoid A)) : Measurable (mendelQuenchedPartitionProbability x T E) := by
  have hMap : mendelQuenchedPartitionProbability x T E =
      fun G => ((mendelSampleKernel 0 x G) (mendelPartitionPrefixEvent T E)).toReal := by
    funext G
    rw [mendelSampleKernel_apply]
    rfl
  rw [hMap]
  exact (Kernel.measurable_coe _ (measurableSet_mendelPartitionPrefixEvent T E)).ennreal_toReal

omit [Nonempty I] [DecidableEq A] in
theorem mendelQuenchedPartitionProbability_mem_Icc (x : A → GeneSlot I) (T : ℕ)
    (E : Set (Fin T → Setoid A)) (G : ℕ → PedigreeLayer I) :
    mendelQuenchedPartitionProbability x T E G ∈ Set.Icc 0 1 := by
  have := isProbabilityMeasure_mendelSamplePathLaw G 0 x
  exact ⟨measureReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using
      (prob_le_one (μ := mendelSamplePathLaw G 0 x) (s := mendelPartitionPrefixEvent T E)))⟩

private theorem measureReal_prod_eq_integral_section {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (E : Set (X × Y)) (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ := by
  have hm : Measurable (fun x => ν (Prod.mk x ⁻¹' E)) := measurable_measure_prodMk_left hE
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal hm.aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

omit [Nonempty I] [DecidableEq A] in
private theorem mask_event_real (G : ℕ → PedigreeLayer I) (x : A → GeneSlot I) (T : ℕ)
    (E : Set (Fin T → Setoid A)) :
    (mendelMaskLaw I).real ((mendelSampleTrace G 0 x) ⁻¹' mendelPartitionPrefixEvent T E) =
      mendelQuenchedPartitionProbability x T E G := by
  rw [mendelQuenchedPartitionProbability, mendelSamplePathLaw,
    map_measureReal_apply (measurable_mendelSampleTrace G 0 x)
      (measurableSet_mendelPartitionPrefixEvent T E)]

theorem mendelSharedReplica_partitionEvent_second_moment (x : A → GeneSlot I)
    (T : ℕ) (E : Set (Fin T → Setoid A)) :
    ((mendelReplicaChain I A A).pathLaw (x, x)).real
      {w | (fun i : Fin T => Setoid.ker (w i.val).1) ∈ E ∧
        (fun i : Fin T => Setoid.ker (w i.val).2) ∈ E} =
      ∫ G, (mendelQuenchedPartitionProbability x T E G) ^ 2 ∂mendelPedigreeLaw I := by
  let F : Set (ℕ → A → GeneSlot I) := mendelPartitionPrefixEvent T E
  let B : Set (ℕ → MendelReplicaState I A A) :=
    {w | (fun t => (w t).1) ∈ F ∧ (fun t => (w t).2) ∈ F}
  have hF : MeasurableSet F := measurableSet_mendelPartitionPrefixEvent T E
  have h₁ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t)
  have h₂ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  have hB : MeasurableSet B := (h₁ hF).inter (h₂ hF)
  change ((mendelReplicaChain I A A).pathLaw (x, x)).real B = _
  rw [← map_mendelSharedReplicaPath_eq_pathLaw (x, x),
    map_measureReal_apply (measurable_mendelSharedReplicaPath (x, x)) hB]
  rw [measureReal_prod_eq_integral_section _ _ _
    ((measurable_mendelSharedReplicaPath (x, x)) hB)]
  apply integral_congr_ae
  refine ae_of_all _ fun G => ?_
  let H := (mendelSampleTrace G 0 x) ⁻¹' F
  change ((mendelMaskLaw I).prod (mendelMaskLaw I)).real (H ×ˢ H) = _
  rw [measureReal_prod_prod, mask_event_real G x T E]
  simp only [pow_two]

theorem mendelIndependentReplica_partitionEvent_first_moment_sq (x : A → GeneSlot I)
    (T : ℕ) (E : Set (Fin T → Setoid A)) :
    ((mendelIndependentReplicaChain I A A).pathLaw (x, x)).real
      {w | (fun i : Fin T => Setoid.ker (w i.val).1) ∈ E ∧
        (fun i : Fin T => Setoid.ker (w i.val).2) ∈ E} =
      (∫ G, mendelQuenchedPartitionProbability x T E G ∂mendelPedigreeLaw I) ^ 2 := by
  let F : Set (ℕ → A → GeneSlot I) := mendelPartitionPrefixEvent T E
  let B : Set (ℕ → MendelReplicaState I A A) :=
    {w | (fun t => (w t).1) ∈ F ∧ (fun t => (w t).2) ∈ F}
  let S (p : MendelSampleInput I) := mendelSampleTrace p.1 0 x p.2
  let H := S ⁻¹' F
  let P := (mendelPedigreeLaw I).prod (mendelMaskLaw I)
  have hF : MeasurableSet F := measurableSet_mendelPartitionPrefixEvent T E
  have h₁ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t)
  have h₂ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  have hB : MeasurableSet B := (h₁ hF).inter (h₂ hF)
  have hS : Measurable S := measurable_mendelSampleTrace_pedigree_mask 0 x
  have hPair : Measurable (mendelIndependentReplicaPath (x, x)) := by
    exact Measurable.of_eval fun t => (((measurable_pi_apply t).comp hS).comp measurable_fst).prodMk
      (((measurable_pi_apply t).comp hS).comp measurable_snd)
  change ((mendelIndependentReplicaChain I A A).pathLaw (x, x)).real B = _
  rw [← map_mendelIndependentReplicaPath_eq_pathLaw (x, x), map_measureReal_apply hPair hB]
  change (P.prod P).real (H ×ˢ H) = _
  rw [measureReal_prod_prod, ← pow_two, measureReal_prod_eq_integral_section _ _ _ (hS hF)]
  apply congrArg (fun z : ℝ => z ^ 2)
  exact integral_congr_ae (ae_of_all _ fun G => mask_event_real G x T E)

omit [DecidableEq A] in
theorem mendelQuenchedPartitionProbability_variance_le (x : A → GeneSlot I)
    (T : ℕ) (E : Set (Fin T → Setoid A)) :
    (∫ G, (mendelQuenchedPartitionProbability x T E G) ^ 2 ∂mendelPedigreeLaw I) -
        (∫ G, mendelQuenchedPartitionProbability x T E G ∂mendelPedigreeLaw I) ^ 2 ≤
      (2 * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount (x, x) +
          (T : ℝ) * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ)) := by
  classical
  let event : Set (Fin T → Setoid A × Setoid A) :=
    {w | (fun i => (w i).1) ∈ E ∧ (fun i => (w i).2) ∈ E}
  have h := abs_mendelReplica_partition_prefix_probability_sub_independent_le (x, x) T event
  change |((mendelReplicaChain I A A).pathLaw (x, x)).real
      {w | (fun i : Fin T => Setoid.ker (w i.val).1) ∈ E ∧
        (fun i : Fin T => Setoid.ker (w i.val).2) ∈ E} -
    ((mendelIndependentReplicaChain I A A).pathLaw (x, x)).real
      {w | (fun i : Fin T => Setoid.ker (w i.val).1) ∈ E ∧
        (fun i : Fin T => Setoid.ker (w i.val).2) ∈ E}| ≤ _ at h
  rw [mendelSharedReplica_partitionEvent_second_moment,
    mendelIndependentReplica_partitionEvent_first_moment_sq] at h
  simpa only [← pow_two, ← two_mul] using (le_abs_self _).trans h

omit [DecidableEq A] in
theorem integral_mendelQuenchedPartitionProbability_eq_input
    (x : A → GeneSlot I) (T : ℕ) (E : Set (Fin T → Setoid A)) :
    (∫ G, mendelQuenchedPartitionProbability x T E G ∂mendelPedigreeLaw I) =
      ((mendelPedigreeLaw I).prod (mendelMaskLaw I)).real
        ((fun p : MendelSampleInput I => mendelSampleTrace p.1 0 x p.2) ⁻¹'
          mendelPartitionPrefixEvent T E) := by
  rw [measureReal_prod_eq_integral_section _ _ _
    ((measurable_mendelSampleTrace_pedigree_mask 0 x)
      (measurableSet_mendelPartitionPrefixEvent T E))]
  exact integral_congr_ae (ae_of_all _ fun G => (mask_event_real G x T E).symm)

omit [DecidableEq A] in
theorem mendelQuenchedPartitionProbability_deviation_le (x : A → GeneSlot I)
    (T : ℕ) (E : Set (Fin T → Setoid A)) (ε : ℝ) (hε : 0 < ε) :
    (mendelPedigreeLaw I).real {G |
      ε ≤ |mendelQuenchedPartitionProbability x T E G -
        (∫ P, mendelQuenchedPartitionProbability x T E P ∂mendelPedigreeLaw I)|} ≤
      (2 * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount (x, x) +
          (T : ℝ) * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ)) / ε ^ 2 := by
  let p := mendelQuenchedPartitionProbability x T E
  let μ := mendelPedigreeLaw I
  have hp : MemLp p 2 μ := memLp_of_bounded
    (ae_of_all _ (mendelQuenchedPartitionProbability_mem_Icc x T E))
    (measurable_mendelQuenchedPartitionProbability x T E).aestronglyMeasurable 2
  have h := meas_ge_le_variance_div_sq hp hε
  have hVar : 0 ≤ variance p μ := variance_nonneg p μ
  refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg hVar (sq_nonneg _)) h).trans ?_
  rw [variance_eq_sub hp]
  exact div_le_div_of_nonneg_right (mendelQuenchedPartitionProbability_variance_le x T E)
    (sq_nonneg _)

end Rhone.Coalescent.PedigreeConditioning
