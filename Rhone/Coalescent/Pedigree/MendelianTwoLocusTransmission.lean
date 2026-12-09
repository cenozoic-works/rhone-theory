/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.Sample
public import Mathlib.Probability.Distributions.Bernoulli

/-! # Linked Mendelian transmission with independent homolog switches -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory

abbrev CrossoverMask (I : Type*) := GeneSlot I → Bool

variable {I A : Type*}

def switchSegregation (R : CrossoverMask I) (M : SegregationMask I) : SegregationMask I :=
  fun s => if R s then 1 - M s else M s

theorem switchSegregation_involutive (R : CrossoverMask I) :
    Function.Involutive (switchSegregation R) := by
  intro M
  funext s
  simp only [switchSegregation]
  split <;> simp

theorem switchSegregation_eq_iff (R : CrossoverMask I) (M : SegregationMask I)
    (s : GeneSlot I) : switchSegregation R M s = M s ↔ R s = false := by
  unfold switchSegregation
  generalize M s = c
  cases R s <;> fin_cases c <;> decide

def mendelLinkedTrace (G : ℕ → PedigreeLayer I) (start : ℕ) (x y : A → GeneSlot I)
    (M : ℕ → SegregationMask I) (R : ℕ → CrossoverMask I) :
    ℕ → (A → GeneSlot I) × (A → GeneSlot I) :=
  fun t => (mendelSampleTrace G start x M t,
    mendelSampleTrace G start y (fun j => switchSegregation (R j) (M j)) t)

theorem mendelLinkedTrace_agree_through_iff (G : ℕ → PedigreeLayer I) (start : ℕ)
    (x : A → GeneSlot I) (M : ℕ → SegregationMask I) (R : ℕ → CrossoverMask I)
    (a : A) (n : ℕ) :
    (∀ t ≤ n, (mendelLinkedTrace G start x x M R t).1 a =
      (mendelLinkedTrace G start x x M R t).2 a) ↔
    ∀ t < n, R t (mendelSampleTrace G start x M t a) = false := by
  induction n with
  | zero => simp [mendelLinkedTrace, mendelSampleTrace]
  | succ n ih =>
    rw [show (∀ t ≤ n + 1, (mendelLinkedTrace G start x x M R t).1 a =
        (mendelLinkedTrace G start x x M R t).2 a) ↔
        ((∀ t ≤ n, (mendelLinkedTrace G start x x M R t).1 a =
          (mendelLinkedTrace G start x x M R t).2 a) ∧
          (mendelLinkedTrace G start x x M R (n + 1)).1 a =
          (mendelLinkedTrace G start x x M R (n + 1)).2 a) by
      constructor
      · intro h
        exact ⟨fun t ht => h t (by omega), h _ le_rfl⟩
      · rintro ⟨h, hlast⟩ t ht
        rcases Nat.lt_or_eq_of_le ht with ht | rfl
        · exact h t (by omega)
        · exact hlast]
    constructor
    · rintro ⟨h, hlast⟩ t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht | rfl
      · exact ih.mp h t ht
      · have heq := h t le_rfl
        simp only [mendelLinkedTrace] at heq hlast
        simp only [mendelSampleTrace, mendelSampleStep, ← heq, Prod.mk.injEq,
          true_and] at hlast
        exact (switchSegregation_eq_iff _ _ _).mp hlast.symm
    · intro h
      have hold := ih.mpr (fun t ht => h t (by omega))
      refine ⟨hold, ?_⟩
      have heq := hold n le_rfl
      simp only [mendelLinkedTrace] at heq ⊢
      simp only [mendelSampleTrace, mendelSampleStep, ← heq, Prod.mk.injEq, true_and]
      exact ((switchSegregation_eq_iff _ _ _).mpr (h n (by omega))).symm

variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem map_uniform_switchSegregation (R : CrossoverMask I) :
    (PMF.uniformOfFintype (SegregationMask I)).toMeasure.map (switchSegregation R) =
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure := by
  apply Measure.ext_of_singleton
  intro M
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton M)]
  have hR := switchSegregation_involutive R
  rw [show switchSegregation R ⁻¹' {M} = {switchSegregation R M} by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => (hR m).symm.trans (congrArg (switchSegregation R) h),
      fun h => (congrArg (switchSegregation R) h).trans (hR M)⟩]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem map_mendelMaskLaw_switchSegregation (R : ℕ → CrossoverMask I) :
    (mendelMaskLaw I).map (fun M t => switchSegregation (R t) (M t)) = mendelMaskLaw I := by
  unfold mendelMaskLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)]
  simp only [map_uniform_switchSegregation]

theorem map_mendelLinkedTrace_snd [Finite A] (G : ℕ → PedigreeLayer I) (start : ℕ)
    (x y : A → GeneSlot I) (R : ℕ → CrossoverMask I) :
    (mendelMaskLaw I).map (fun M t => (mendelLinkedTrace G start x y M R t).2) =
      mendelSamplePathLaw G start y := by
  have hSwitch : Measurable (fun M : ℕ → SegregationMask I => fun t =>
      switchSegregation (R t) (M t)) :=
    Measurable.of_eval fun t =>
      (show Measurable (switchSegregation (R t)) from Measurable.of_discrete).comp
        (measurable_pi_apply t)
  change (mendelMaskLaw I).map (mendelSampleTrace G start y ∘ _) = _
  rw [← Measure.map_map (measurable_mendelSampleTrace G start y) hSwitch,
    map_mendelMaskLaw_switchSegregation]
  rfl

noncomputable def mendelCrossoverLaw (r : Set.Icc (0 : ℝ) 1) :
    Measure (ℕ → CrossoverMask I) :=
  Measure.infinitePi fun _ : ℕ =>
    Measure.infinitePi fun _ : GeneSlot I => bernoulliMeasure true false r

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem map_mendelCrossoverLaw_eval (r : Set.Icc (0 : ℝ) 1) (q : ℕ → GeneSlot I) :
    (mendelCrossoverLaw (I := I) r).map (fun R t => R t (q t)) =
      Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false r) := by
  unfold mendelCrossoverLaw
  rw [Measure.infinitePi_map_pi _ (fun t => measurable_pi_apply (q t))]
  simp only [Measure.infinitePi_map_eval]

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem mendelCrossoverLaw_real_linkedTrace_agree_through (r : Set.Icc (0 : ℝ) 1)
    (G : ℕ → PedigreeLayer I) (start : ℕ) (x : A → GeneSlot I)
    (M : ℕ → SegregationMask I) (a : A) (n : ℕ) :
    (mendelCrossoverLaw r).real {R | ∀ t ≤ n,
      (mendelLinkedTrace G start x x M R t).1 a =
        (mendelLinkedTrace G start x x M R t).2 a} = (1 - (r : ℝ)) ^ n := by
  let q (t : ℕ) := mendelSampleTrace G start x M t a
  let S : Set (ℕ → Bool) := (Finset.range n : Set ℕ).pi (fun _ => {false})
  have hS : MeasurableSet S :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
  have hEval : Measurable (fun R : ℕ → CrossoverMask I => fun t => R t (q t)) :=
    Measurable.of_eval fun t => (measurable_pi_apply (q t)).comp (measurable_pi_apply t)
  rw [show {R | ∀ t ≤ n, (mendelLinkedTrace G start x x M R t).1 a =
        (mendelLinkedTrace G start x x M R t).2 a} = (fun R t => R t (q t)) ⁻¹' S by
          ext R
          rw [Set.mem_ofPred_eq, mendelLinkedTrace_agree_through_iff]
          simp [q, S, Set.mem_pi],
    measureReal_def, ← Measure.map_apply hEval hS, map_mendelCrossoverLaw_eval]
  unfold S
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  exact congrArg (fun y : ℝ => y ^ n)
    (bernoulliMeasure_real_apply_of_notMem_of_mem r (measurableSet_singleton false)
      (by decide) (by simp))

end Rhone.Coalescent.PedigreeConditioning
