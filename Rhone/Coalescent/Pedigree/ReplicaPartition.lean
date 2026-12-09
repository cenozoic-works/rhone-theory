/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaIndependent

/-! # Partition invariance and one-step comparison for Mendelian replicas -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory Rhone.MarkovChain Finset Matrix

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I]

def MendelReplicaSamePartition (s r : MendelReplicaState I A B) : Prop :=
  Setoid.ker s.1 = Setoid.ker r.1 ∧ Setoid.ker s.2 = Setoid.ker r.2

def MendelReplicaPartitionObservable (f : MendelReplicaState I A B → ℝ) : Prop :=
  ∀ s r, MendelReplicaSamePartition s r → f s = f r

theorem annealedMendelSampleStepLaw_eq_of_ker [Finite A] {x y : A → GeneSlot I}
    (h : Setoid.ker x = Setoid.ker y) :
    annealedMendelSampleStepLaw x = annealedMendelSampleStepLaw y := by
  classical
  let Q := Quotient (Setoid.ker x)
  let : Fintype Q := Fintype.ofFinite Q
  let q : A → Q := Quotient.mk _
  let gx := Setoid.kerLift x
  let gy : Q → GeneSlot I := Quotient.lift y (show Setoid.ker x ≤ Setoid.ker y from h.le)
  have hy : Function.Injective gy := (Setoid.lift_injective_iff_ker_eq_of_le h.le).2 h.symm
  exact (annealedMendelSampleStepLaw_eq_map_occupied gx (Setoid.kerLift_injective x) q).trans
    (annealedMendelSampleStepLaw_eq_map_occupied gy hy q).symm

theorem annealedMendelSampleStepLaw_apply_singleton_eq_zero_of_split [Finite A]
    (x y : A → GeneSlot I) {a b : A} (hx : x a = x b) (hy : y a ≠ y b) :
    annealedMendelSampleStepLaw x {y} = 0 := by
  have hE : (fun p : PedigreeLayer I × SegregationMask I => mendelSampleStep p.1 x p.2) ⁻¹'
      {y} = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hw
    apply hy
    rw [← hw]
    simp only [mendelSampleStep, hx]
  rw [annealedMendelSampleStepLaw,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton y), hE, measure_empty]

private theorem replicaRow_apply_singleton_eq_zero_of_split_fst [Finite A] [Finite B]
    (s r : MendelReplicaState I A B) (μ : Measure (MendelReplicaState I A B))
    (hFst : μ.map Prod.fst = annealedMendelSampleStepLaw s.1)
    {a b : A} (hx : s.1 a = s.1 b) (hy : r.1 a ≠ r.1 b) : μ {r} = 0 := by
  have h := annealedMendelSampleStepLaw_apply_singleton_eq_zero_of_split s.1 r.1 hx hy
  rw [← hFst, Measure.map_apply measurable_fst
    (measurableSet_singleton r.1)] at h
  apply bot_unique
  exact (measure_mono (show {r} ⊆ Prod.fst ⁻¹' {r.1} from fun z hz =>
    congrArg Prod.fst hz)).trans_eq h

private theorem replicaRow_apply_singleton_eq_zero_of_split_snd [Finite A] [Finite B]
    (s r : MendelReplicaState I A B) (μ : Measure (MendelReplicaState I A B))
    (hSnd : μ.map Prod.snd = annealedMendelSampleStepLaw s.2)
    {a b : B} (hx : s.2 a = s.2 b) (hy : r.2 a ≠ r.2 b) : μ {r} = 0 := by
  have h := annealedMendelSampleStepLaw_apply_singleton_eq_zero_of_split s.2 r.2 hx hy
  rw [← hSnd, Measure.map_apply measurable_snd
    (measurableSet_singleton r.2)] at h
  apply bot_unique
  exact (measure_mono (show {r} ⊆ Prod.snd ⁻¹' {r.2} from fun z hz =>
    congrArg Prod.snd hz)).trans_eq h

section Chain

variable [Fintype A] [Fintype B]

noncomputable instance (x : A → GeneSlot I) :
    IsProbabilityMeasure (annealedMendelSampleStepLaw x) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

noncomputable instance (s : MendelReplicaState I A B) :
    IsProbabilityMeasure (mendelIndependentReplicaStepLaw s) := by
  unfold mendelIndependentReplicaStepLaw
  infer_instance

variable [DecidableEq A] [DecidableEq B]

noncomputable def mendelIndependentReplicaChain (I A B : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    FinChain (MendelReplicaState I A B) where
  P := Matrix.of fun s r => (mendelIndependentReplicaStepLaw s).real {r}
  nonneg := fun _ _ => measureReal_nonneg
  row_sum := by
    intro s
    change (∑ r, (mendelIndependentReplicaStepLaw s).real {r}) = 1
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem mendelIndependentReplicaChain_kernel_eq_stepLaw (s : MendelReplicaState I A B) :
    (mendelIndependentReplicaChain I A B).kernel s = mendelIndependentReplicaStepLaw s := by
  apply Measure.ext_of_singleton
  intro y
  rw [FinChain.kernel_apply_singleton]
  change ENNReal.ofReal ((mendelIndependentReplicaStepLaw s).real {y}) = _
  rw [ofReal_measureReal]

theorem mendelIndependentReplicaChain_expect_partitionObservable
    {f : MendelReplicaState I A B → ℝ} :
    MendelReplicaPartitionObservable ((mendelIndependentReplicaChain I A B).expect f) := by
  intro s r h
  rw [← FinChain.integral_kernel, ← FinChain.integral_kernel,
    mendelIndependentReplicaChain_kernel_eq_stepLaw,
    mendelIndependentReplicaChain_kernel_eq_stepLaw]
  simp only [mendelIndependentReplicaStepLaw, annealedMendelSampleStepLaw_eq_of_ker h.1,
    annealedMendelSampleStepLaw_eq_of_ker h.2]

omit [DecidableEq A] [DecidableEq B] in
private theorem abs_integral_replicaRow_sub_le
    (s : MendelReplicaState I A B) (μ : Measure (MendelReplicaState I A B)) [IsProbabilityMeasure μ]
    (hFst : μ.map Prod.fst = annealedMendelSampleStepLaw s.1)
    (hSnd : μ.map Prod.snd = annealedMendelSampleStepLaw s.2)
    (f : MendelReplicaState I A B → ℝ) (hInv : MendelReplicaPartitionObservable f)
    (hf : ∀ r, f r ∈ Set.Icc 0 1) :
    |(∫ r, f r ∂μ) - f s| ≤ ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) /
      (2 * (Fintype.card I : ℝ)) := by
  classical
  let E : Set (MendelReplicaState I A B) := {r | mendelReplicaNewMerger s r}
  have hMeas : MeasurableSet E := MeasurableSet.of_discrete
  have hSame (r : MendelReplicaState I A B) (hW : μ {r} ≠ 0) (hE : r ∉ E) :
      MendelReplicaSamePartition s r := by
    constructor
    · apply Setoid.ext
      intro a b
      change (s.1 a = s.1 b) ↔ (r.1 a = r.1 b)
      exact ⟨fun hx => not_not.mp (fun hy =>
        hW (replicaRow_apply_singleton_eq_zero_of_split_fst s r μ hFst hx hy)),
        fun hr => not_not.mp (fun hs => hE (Or.inl ⟨a, b, hs, hr⟩))⟩
    · apply Setoid.ext
      intro a b
      change (s.2 a = s.2 b) ↔ (r.2 a = r.2 b)
      exact ⟨fun hx => not_not.mp (fun hy =>
        hW (replicaRow_apply_singleton_eq_zero_of_split_snd s r μ hSnd hx hy)),
        fun hr => not_not.mp (fun hs => hE (Or.inr ⟨a, b, hs, hr⟩))⟩
  have he : (∫ _ : MendelReplicaState I A B, f s ∂μ) = f s := by simp
  rw [← he, ← integral_sub Integrable.of_finite Integrable.of_finite]
  calc
    _ ≤ ∫ r, |f r - f s| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ r, E.indicator (fun _ => (1 : ℝ)) r ∂μ := by
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
      apply sum_le_sum
      intro r _
      by_cases hW : μ {r} = 0
      · simp [hW, measureReal_def]
      by_cases hE : r ∈ E
      · rw [Set.indicator_of_mem hE]
        apply smul_le_smul_of_nonneg_left _ measureReal_nonneg
        apply abs_le.2
        exact ⟨by linarith [(hf r).1, (hf s).2], by linarith [(hf r).2, (hf s).1]⟩
      · rw [Set.indicator_of_notMem hE, ← hInv s r (hSame r hW hE), sub_self, abs_zero]
    _ = μ.real E := integral_indicator_one hMeas
    _ ≤ _ := mendelReplicaRow_real_new_merger_le s μ hFst hSnd

theorem abs_mendelReplicaChain_expect_sub_independent_le
    (f : MendelReplicaState I A B → ℝ) (hInv : MendelReplicaPartitionObservable f)
    (hf : ∀ r, f r ∈ Set.Icc 0 1) (s : MendelReplicaState I A B) :
    |(mendelReplicaChain I A B).expect f s - (mendelIndependentReplicaChain I A B).expect f s| ≤
      (((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) / (Fintype.card I : ℝ)) *
        mendelAnyCrossSlot s := by
  rw [← FinChain.integral_kernel, ← FinChain.integral_kernel,
    mendelReplicaChain_kernel_eq_stepLaw, mendelIndependentReplicaChain_kernel_eq_stepLaw]
  by_cases h : ∃ a b, s.1 a = s.2 b
  · have hFst : (mendelIndependentReplicaStepLaw s).map Prod.fst =
        annealedMendelSampleStepLaw s.1 := by
      simp [mendelIndependentReplicaStepLaw]
    have hSnd : (mendelIndependentReplicaStepLaw s).map Prod.snd =
        annealedMendelSampleStepLaw s.2 := by
      simp [mendelIndependentReplicaStepLaw]
    have h₁ := abs_integral_replicaRow_sub_le s _ (map_mendelReplicaStepLaw_fst s)
      (map_mendelReplicaStepLaw_snd s) f hInv hf
    have h₂ := abs_integral_replicaRow_sub_le s _ hFst hSnd f hInv hf
    apply (abs_sub_le _ (f s) _).trans
    rw [abs_sub_comm (f s), mendelAnyCrossSlot, ite_eq_left h, mul_one]
    have hM : (Fintype.card I : ℝ) ≠ 0 := by positivity
    refine (add_le_add h₁ h₂).trans_eq ?_
    field_simp
    ring
  · have hDis (a : A) (b : B) : s.1 a ≠ s.2 b := fun hab => h ⟨a, b, hab⟩
    rw [mendelReplicaStepLaw_eq_independent_of_disjoint s hDis]
    simp [mendelAnyCrossSlot, h]

end Chain

end Rhone.Coalescent.PedigreeConditioning
