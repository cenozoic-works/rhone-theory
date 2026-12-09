/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.TreePIMMutation
public import Rhone.Coalescent.TypedSampling.TreeMRCAReconstruction
public import Rhone.Coalescent.TypedSampling.SmcPrimeTwoLocusMutation
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Joint shared-draw events from pairwise MRCA times -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open MeasureTheory ProbabilityTheory Finset IntervalProcess
open scoped ENNReal NNReal

theorem treePIMSharedDrawLaw_all_true_mrcaTable {N : ℕ} (θ : ℝ≥0) (T : Tree N)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T)
    (hu : TreeActiveUnique T) (P : Finset (Fin N × Fin N)) :
    treePIMSharedDrawLaw θ T {x | ∀ p ∈ P, x p = true} =
      ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ c ∈ univ.filter (fun c : Finset (Fin N) => ∃ p ∈ P, ¬ (p.1 ∈ c ↔ p.2 ∈ c)),
          mrcaCladeLength (treePairMRCA T) c)) := by
  classical
  rw [treePIMSharedDrawLaw_all_true θ T hn hp hc P,
    tree_length_by_clade_predicate_eq_mrcaCladeLength T hn hp hc hu
      (fun c => ∃ p ∈ P, ¬ (p.1 ∈ c ↔ p.2 ∈ c))]

private theorem measure_eq_of_all_true {I : Type*} [Finite I]
    {μ ν : Measure (I → Bool)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Finset I, μ {z | ∀ i ∈ A, z i = true} = ν {z | ∀ i ∈ A, z i = true}) :
    μ = ν := by
  classical
  let := Fintype.ofFinite I
  let cylinder (A B : Finset I) : Set (I → Bool) :=
    {z | (∀ i ∈ A, z i = true) ∧ ∀ i ∈ B, z i = false}
  have hmix (B A : Finset I) : μ (cylinder A B) = ν (cylinder A B) := by
    induction B using Finset.induction_on generalizing A with
    | empty => simpa [cylinder] using h A
    | @insert i B hi ih =>
      have hd : Disjoint (cylinder A (insert i B)) (cylinder (insert i A) B) := by
        rw [Set.disjoint_left]
        intro z hz hw
        exact Bool.noConfusion ((hz.2 i (mem_insert_self ..)).symm.trans
          (hw.1 i (mem_insert_self ..)))
      have he : cylinder A (insert i B) ∪ cylinder (insert i A) B = cylinder A B := by
        ext z
        simp only [Set.mem_union, cylinder, Set.mem_ofPred_eq, forall_mem_insert]
        cases z i <;> simp
      have ha (m : Measure (I → Bool)) :
          m (cylinder A (insert i B)) + m (cylinder (insert i A) B) = m (cylinder A B) := by
        rw [← measure_union hd MeasurableSet.of_discrete, he]
      rw [← ENNReal.add_left_inj (measure_ne_top μ (cylinder (insert i A) B)), ha μ,
        ih A, ih (insert i A), ha ν]
  apply Measure.ext_of_singleton
  intro z
  let A : Finset I := univ.filter (fun i => z i = true)
  let B : Finset I := univ.filter (fun i => z i = false)
  have he : cylinder A B = {z} := by
    ext w
    simp only [cylinder, Set.mem_ofPred_eq, Set.mem_singleton_iff, A, B, mem_filter, mem_univ,
      true_and]
    constructor
    · intro hw
      funext i
      cases e : z i with
      | false => exact hw.2 i e
      | true => exact hw.1 i e
    · rintro rfl
      exact ⟨fun _ hi => hi, fun _ hi => hi⟩
  rw [← he]
  exact hmix B A

theorem treePIMSharedDrawLaw_eq_of_treePairMRCA_eq {N : ℕ}
    (θ : ℝ≥0) (T U : Tree N)
    (hnT : TreeNormalized T) (hpT : TreeNonnegative T) (hcT : TreeChronology T)
    (huT : TreeActiveUnique T) (hnU : TreeNormalized U) (hpU : TreeNonnegative U)
    (hcU : TreeChronology U) (huU : TreeActiveUnique U)
    (he : treePairMRCA T = treePairMRCA U) :
    treePIMSharedDrawLaw θ T = treePIMSharedDrawLaw θ U := by
  apply measure_eq_of_all_true
  intro P
  rw [treePIMSharedDrawLaw_all_true_mrcaTable θ T hnT hpT hcT huT,
    treePIMSharedDrawLaw_all_true_mrcaTable θ U hnU hpU hcU huU, he]

theorem treePIMMutationKernel_eq_of_treePairMRCA_eq {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T U : Tree N)
    (hnT : TreeNormalized T) (hpT : TreeNonnegative T) (hcT : TreeChronology T)
    (huT : TreeActiveUnique T) (hnU : TreeNormalized U) (hpU : TreeNonnegative U)
    (hcU : TreeChronology U) (huU : TreeActiveUnique U)
    (he : treePairMRCA T = treePairMRCA U) :
    treePIMMutationKernel π θ T = treePIMMutationKernel π θ U :=
  treePIMMutationKernel_eq_of_sharedDrawLaw_eq π θ T U
    (treePIMSharedDrawLaw_eq_of_treePairMRCA_eq θ T U hnT hpT hcT huT hnU hpU hcU huU he)

private theorem positiveCanonicalClade_mem_timeClades {N : ℕ} (T : Tree N)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T)
    (b : Fin (canonicalMRCATree (treePairMRCA T)).1)
    (hb : 0 < branchLength ((canonicalMRCATree (treePairMRCA T)).2 b)) :
    ∃ q, 0 ≤ q ∧ ((canonicalMRCATree (treePairMRCA T)).2 b).1 ∈ timeClades T q := by
  let c := (Fintype.equivFin (Finset (Fin N))).symm b
  let d := treePairMRCA T
  change ∃ q, 0 ≤ q ∧ c ∈ timeClades T q
  rw [canonicalMRCATree_branchLength] at hb
  have hc' : ¬ (c = ∅ ∨ c = univ) := by
    intro hh
    have hzero : mrcaCladeLength d c = 0 := ite_eq_left hh
    exact (not_lt_of_ge hzero.le) hb
  have hne := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hc').1
  have hlo : mrcaCladeBirth d c ≠ ⊤ := mrcaCladeBirth_ne_top (treePairMRCA_ne_top T) c
  have hhi : mrcaCladeDeath d c ≠ ⊤ :=
    mrcaCladeDeath_ne_top (treePairMRCA_ne_top T) hne (not_or.mp hc').2
  have hL : mrcaCladeLength d c =
      max 0 ((mrcaCladeDeath d c).toReal - (mrcaCladeBirth d c).toReal) := ite_eq_right hc'
  change 0 < mrcaCladeLength d c at hb
  rw [hL, lt_max_iff] at hb
  have hab := sub_pos.mp (hb.resolve_left (lt_irrefl _))
  refine ⟨(mrcaCladeBirth d c).toReal, ENNReal.toReal_nonneg, ?_⟩
  rw [mem_timeClades_iff_mrca_interval T hn hp hc hne ENNReal.toReal_nonneg]
  change mrcaCladeBirth d c ≤ ENNReal.ofReal (mrcaCladeBirth d c).toReal ∧
      ENNReal.ofReal (mrcaCladeBirth d c).toReal < mrcaCladeDeath d c
  rw [ENNReal.ofReal_toReal hlo]
  refine ⟨le_rfl, ?_⟩
  rw [← ENNReal.ofReal_toReal hlo, ← ENNReal.ofReal_toReal hhi]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hab

private theorem canonicalPositiveCarriers_laminar {N : ℕ} (T : Tree N)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T) :
    let V := canonicalMRCATree (treePairMRCA T)
    ∀ b c : Fin V.1, (positiveCarrier (V.2 b) ∩ positiveCarrier (V.2 c)).Nonempty →
      positiveCarrier (V.2 b) ⊆ positiveCarrier (V.2 c) ∨
        positiveCarrier (V.2 c) ⊆ positiveCarrier (V.2 b) := by
  intro V b c h
  have hb : 0 < branchLength (V.2 b) := by
    by_contra hneg
    simp [positiveCarrier, hneg] at h
  have hq : 0 < branchLength (V.2 c) := by
    by_contra hneg
    simp [positiveCarrier, hneg] at h
  simp only [positiveCarrier, ite_eq_left hb, ite_eq_left hq] at h ⊢
  obtain ⟨q,hq',hbq⟩ := positiveCanonicalClade_mem_timeClades T hn hp hc b hb
  obtain ⟨r,hr',hcr⟩ := positiveCanonicalClade_mem_timeClades T hn hp hc c hq
  rcases le_total q r with hqr | hrq
  · exact Or.inl (chronology_clade_subset_of_intersection T hc q r hq' hqr _ _ hbq hcr h)
  · exact Or.inr (chronology_clade_subset_of_intersection T hc r q hr' hrq _ _ hcr hbq
      (by simpa [inter_comm] using h))

noncomputable def pairTablePIMMutationKernel {N K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0) :
    ProbabilityTheory.Kernel (PairMRCATable N) (Fin N → Fin K) :=
  (treePIMMutationKernel π θ).comap canonicalMRCATree (measurable_canonicalMRCATree N)

theorem pairTablePIMMutationKernel_isMarkov {N K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0) :
    ProbabilityTheory.IsMarkovKernel (pairTablePIMMutationKernel (N := N) π θ) := by
  let := treePIMMutationKernel_isMarkov (N := N) π θ
  unfold pairTablePIMMutationKernel
  infer_instance

theorem pairTablePIMMutationKernel_treePairMRCA {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T)
    (hu : TreeActiveUnique T) :
    pairTablePIMMutationKernel π θ (treePairMRCA T) = treePIMMutationKernel π θ T := by
  classical
  let V := canonicalMRCATree (treePairMRCA T)
  change treePIMMutationKernel π θ V = treePIMMutationKernel π θ T
  apply treePIMMutationKernel_eq_of_sharedDrawLaw_eq
  apply measure_eq_of_all_true
  intro P
  rw [treePIMSharedDrawLaw_all_true_of_laminar θ V (canonicalPositiveCarriers_laminar T hn hp hc),
    treePIMSharedDrawLaw_all_true_mrcaTable θ T hn hp hc hu]
  congr 3
  dsimp only [V]
  simp only [sum_filter, canonicalMRCATree_branchLength]
  exact (Fintype.equivFin (Finset (Fin N))).symm.sum_comp
    (fun c => if ∃ p ∈ P, ¬ (p.1 ∈ c ↔ p.2 ∈ c) then mrcaCladeLength (treePairMRCA T) c else 0)

noncomputable def probePIMObservationKernel {N K : ℕ} (q : GenomicProbe)
    (π : PMF (Fin K)) (θ : ℝ≥0) : Kernel (Genealogy N) (Fin N → Fin K) :=
  (pairTablePIMMutationKernel π θ).comap (fun g => g q) (measurable_pi_apply q)

theorem probePIMObservationKernel_isMarkov {N K : ℕ} (q : GenomicProbe)
    (π : PMF (Fin K)) (θ : ℝ≥0) : IsMarkovKernel (probePIMObservationKernel (N := N) q π θ) := by
  let := pairTablePIMMutationKernel_isMarkov (N := N) π θ
  unfold probePIMObservationKernel
  infer_instance

noncomputable def twoProbePIMObservationKernel {N KA KB : ℕ} (x y : GenomicProbe)
    (πA : PMF (Fin KA)) (πB : PMF (Fin KB)) (θA θB : ℝ≥0) :
    Kernel (Genealogy N) ((Fin N → Fin KA) × (Fin N → Fin KB)) :=
  (probePIMObservationKernel x πA θA).prod (probePIMObservationKernel y πB θB)

theorem twoProbePIMObservationKernel_isMarkov {N KA KB : ℕ} (x y : GenomicProbe)
    (πA : PMF (Fin KA)) (πB : PMF (Fin KB)) (θA θB : ℝ≥0) :
    IsMarkovKernel (twoProbePIMObservationKernel (N := N) x y πA πB θA θB) := by
  let := probePIMObservationKernel_isMarkov (N := N) x πA θA
  let := probePIMObservationKernel_isMarkov (N := N) y πB θB
  unfold twoProbePIMObservationKernel
  infer_instance

open Rhone.Probability SmcBound in
theorem twoProbePIMObservation_ARG_smcPrime_tv {N KA KB : ℕ}
    (x y : GenomicProbe) (hN : 1 ≤ N) (R : ℝ) (hR : 0 ≤ R)
    (πA : PMF (Fin KA)) (πB : PMF (Fin KB)) (θA θB : ℝ≥0) :
    eventTV ((fullARGGenealogyLaw N R).bind (twoProbePIMObservationKernel x y πA πB θA θB))
      ((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y πA πB θA θB)) ≤
      ENNReal.ofReal (min 1 (R ^ 2 * quadraticCoefficient (N - 1))) := by
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y πA πB θA θB
  exact fullARG_smcPrime_observation_tv N hN R hR _

end Rhone.Coalescent.SmcPrime
