/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.ParentBirthday
public import Rhone.Coalescent.ExchangeablePartition.UniformPaintboxMergerProbabilities
public import Rhone.Combinatorics.StirlingSetPartitions

/-! # Census information in the complete neutral parent-sharing partition -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture Rhone.Coalescent
open scoped ENNReal
variable {N m : ℕ}
local notation "Parts" n => Finpartition (univ : Finset (Fin n))

noncomputable def parentPartitionLikelihood (N m k : ℕ) : ℝ :=
  (N.descFactorial k : ℝ) / (N : ℝ)^m

theorem physical_parent_event_card (hN : 0<N) (x : Fin N → Bool) (s : ℝ)
    (E : Set (Fin m → Fin N)) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x
    (Measure.pi (fun _ : Fin m => μ)).real {y | (fun i => (y i).1) ∈ E} =
      (Nat.card E : ℝ)/(N : ℝ)^m := by
  classical
  let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x
  let : IsProbabilityMeasure μ := recombiningChild_probability _ _ _
  let F := fun (y : Fin m → Fin N × Bool) i => (y i).1
  have hmap : (Measure.pi (fun _ : Fin m => μ)).map F = Measure.pi (fun _ : Fin m => uniformParent N hN) := by
    rw [Measure.pi_map_pi (f:=fun _ : Fin m => (Prod.fst : Fin N × Bool → Fin N)) (fun _ => measurable_fst.aemeasurable)]
    simp only [μ,physicalChild_unit_donor_parent]
  have hs (v : Fin m → Fin N) : (Measure.pi (fun _ : Fin m => uniformParent N hN)).real {v} = (N:ℝ)⁻¹^m := by
    simp [measureReal_def,Measure.pi_singleton,uniformParent_singleton]
  change (Measure.pi (fun _ : Fin m => μ)).real (F ⁻¹' E) = _
  rw [← map_measureReal_apply (measurable_of_countable F) MeasurableSet.of_discrete,hmap,
    ← Set.coe_toFinset E,← sum_measureReal_singleton,Finset.sum_congr rfl (fun v _ => hs v)]
  simp [div_eq_mul_inv,Set.toFinset_card,Nat.card_eq_fintype_card]

theorem physical_parent_partition (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (π : Parts m) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x
    (Measure.pi (fun _ : Fin m => μ)).real {y | kerPartition (fun i => (y i).1) = π} =
      parentPartitionLikelihood N m π.parts.card := by
  have ha := physical_parent_event_card hN x s {f : Fin m → Fin N | kerPartition f = π}
  change _ = (Nat.card {f : Fin m → Fin N // kerPartition f = π} : ℝ)/(N:ℝ)^m at ha
  rw [card_uniformPaintbox_kernel] at ha
  exact ha

theorem physical_occupied_parent_count (hN : 0<N) (x : Fin N → Bool) (s : ℝ) (k : ℕ) :
    let μ := physicalLinkedChild hN (Real.exp s) (Real.exp_pos s) 1 x
    (Measure.pi (fun _ : Fin m => μ)).real {y | (kerPartition (fun i => (y i).1)).parts.card = k} =
      (Nat.stirlingSecond m k : ℝ) * parentPartitionLikelihood N m k := by
  classical
  let S := univ.filter (fun π : Parts m => π.parts.card=k)
  have he : {f : Fin m → Fin N | (kerPartition f).parts.card=k} = {f | kerPartition f ∈ S} := by
    ext f
    simp [S]
  have hcard : S.card=Nat.stirlingSecond m k := by
    simpa [S,Fintype.card_subtype] using Rhone.Combinatorics.card_finpartition_eq_stirlingSecond m k
  have ha := physical_parent_event_card hN x s {f : Fin m → Fin N | (kerPartition f).parts.card=k}
  rw [he] at ha
  change _ = (Nat.card {f : Fin m → Fin N // kerPartition f ∈ S} : ℝ)/(N:ℝ)^m at ha
  rw [card_uniformPaintbox_kernel_mem,Finset.sum_congr rfl (fun π hπ =>
    congrArg N.descFactorial (Finset.mem_filter.mp hπ).2),sum_const,nsmul_eq_mul,hcard,Nat.cast_mul] at ha
  rw [mul_div_assoc] at ha
  simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,Nat.cast_id,parentPartitionLikelihood] using ha

theorem parentPartitionLikelihood_monotone_ratio {N M k l : ℕ} (h : N≤M) (hkl : k≤l) (m : ℕ) :
    parentPartitionLikelihood N m l * parentPartitionLikelihood M m k ≤
      parentPartitionLikelihood N m k * parentPartitionLikelihood M m l := by
  have hc : N.descFactorial l * M.descFactorial k ≤ N.descFactorial k * M.descFactorial l := by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
      calc
        _ = (N-l)*(N.descFactorial l*M.descFactorial k) := by ring
        _ ≤ (M-l)*(N.descFactorial k*M.descFactorial l) := Nat.mul_le_mul (Nat.sub_le_sub_right h l) ih
        _ = _ := by ring
  simp only [parentPartitionLikelihood,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

noncomputable def parentPartitionRejection (N : ℕ) (test : (Parts m) → ℝ) : ℝ :=
  ∑ π, parentPartitionLikelihood N m π.parts.card * test π

theorem linkedGeneration_parent_partition (hN : 0<N) (z : LinkedGeneration N) (s : ℝ)
    (e : Fin m ↪ Fin N) (π : Parts m) :
    (linkedGenerationRow hN s 1 z).real {v | kerPartition (fun i => (v (e i)).1) = π} =
      parentPartitionLikelihood N m π.parts.card := by
  let E := {y : Fin m → Fin N × Bool | kerPartition (fun i => (y i).1) = π}
  change (linkedGenerationRow hN s 1 z).real ((fun v i => v (e i)) ⁻¹' E) = _
  rw [← map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,linkedGeneration_phased_sample]
  exact physical_parent_partition hN (fun j => (z j).2) s π

theorem linkedGeneration_parent_partition_test (hN : 0<N) (z : LinkedGeneration N) (s : ℝ)
    (e : Fin m ↪ Fin N) (test : (Parts m) → ℝ) :
    (∫ v, test (kerPartition (fun i => (v (e i)).1)) ∂linkedGenerationRow hN s 1 z) =
      parentPartitionRejection N test := by
  classical
  let event := fun π : Parts m => {v : LinkedGeneration N | kerPartition (fun i => (v (e i)).1) = π}
  have hf (v : LinkedGeneration N) : test (kerPartition (fun i => (v (e i)).1)) =
      ∑ π, (event π).indicator (fun _ => test π) v := by
    simp [event,Set.indicator,eq_comm]
  simp_rw [hf]
  rw [integral_finsetSum _ (fun π _ => (integrable_const (test π)).indicator MeasurableSet.of_discrete)]
  simp only [integral_indicator_const _ MeasurableSet.of_discrete,event,linkedGeneration_parent_partition,
    smul_eq_mul,parentPartitionRejection]

theorem parentPartition_threshold_optimal {M N k : ℕ} (hNM : N≤M)
    (hpos : 0<parentPartitionLikelihood M m k)
    (test threshold : (Parts m) → ℝ) (ht : ∀ π, test π∈Set.Icc 0 1)
    (hlo : ∀ π : Parts m, π.parts.card<k → threshold π=1)
    (hhi : ∀ π : Parts m, k<π.parts.card → threshold π=0)
    (hsize : parentPartitionRejection M test ≤ parentPartitionRejection M threshold) :
    parentPartitionRejection N test ≤ parentPartitionRejection N threshold := by
  let a := parentPartitionLikelihood N m k
  let b := parentPartitionLikelihood M m k
  have ha : 0≤a := by dsimp [a,parentPartitionLikelihood]; positivity
  have hpoint (π : Parts m) :
      b*(parentPartitionLikelihood N m π.parts.card*test π)
        - b*(parentPartitionLikelihood N m π.parts.card*threshold π) ≤
      a*(parentPartitionLikelihood M m π.parts.card*test π)
        - a*(parentPartitionLikelihood M m π.parts.card*threshold π) := by
    have h : (b*parentPartitionLikelihood N m π.parts.card - a*parentPartitionLikelihood M m π.parts.card)*
        (test π-threshold π) ≤ 0 := by
      rcases lt_trichotomy π.parts.card k with hl | he | hg
      · have hr := parentPartitionLikelihood_monotone_ratio hNM hl.le m
        apply mul_nonpos_of_nonneg_of_nonpos
        · dsimp [a,b]; linarith only [hr]
        · rw [hlo π hl]; exact sub_nonpos.mpr (ht π).2
      · rw [he]; dsimp [a,b]; ring_nf; simp
      · have hr := parentPartitionLikelihood_monotone_ratio hNM hg.le m
        apply mul_nonpos_of_nonpos_of_nonneg
        · dsimp [a,b]; linarith only [hr]
        · rw [hhi π hg,sub_zero]; exact (ht π).1
    linarith only [h]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun π _ => hpoint π)
  simp only [sum_sub_distrib,← mul_sum] at hsum
  change b*parentPartitionRejection N test - b*parentPartitionRejection N threshold ≤
    a*parentPartitionRejection M test - a*parentPartitionRejection M threshold at hsum
  have hs := mul_le_mul_of_nonneg_left hsize ha
  exact (mul_le_mul_iff_right₀ hpos).mp (by linarith only [hsum,hs])

end Rhone.MarkovChain.TwoTypeAugmented
