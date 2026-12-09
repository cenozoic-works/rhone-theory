/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart

/-! # Pairs of rare observable transitions in a finite Markov chain -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory Finset Function ProbabilityTheory

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

def transitionEvent (J : S → S → Prop) (i : ℕ) : Set (ℕ → S) :=
  {ω | J (ω i) (ω (i + 1))}

omit [Fintype S] in
theorem measurableSet_transitionEvent_piLE [Countable S] (J : S → S → Prop) (i : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) (i + 1)] (transitionEvent J i) := by
  let F := Filtration.piLE (X := fun _ : ℕ => S)
  have he : transitionEvent J i =
      ⋃ y : S, ((fun ω => ω i) ⁻¹' {y}) ∩ ((fun ω => ω (i + 1)) ⁻¹' {z | J y z}) := by
    ext ω
    simp only [transitionEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨ω i, rfl, h⟩, by rintro ⟨y, rfl, h⟩; exact h⟩
  rw [he]
  refine MeasurableSet.iUnion fun y => ?_
  have h := F.mono (Nat.le_succ i) _
    (DiscreteProcess.measurable_eval_piLE i (measurableSet_singleton y))
  exact h.inter (DiscreteProcess.measurable_eval_piLE (i + 1) MeasurableSet.of_discrete)

theorem pathLaw_real_inter_transitionEvent_le (A : FinChain S) (x : S) (J : S → S → Prop)
    (p : ℝ) (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p) (i : ℕ) (B : Set (ℕ → S))
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => S) i] B) :
    (A.pathLaw x).real (B ∩ transitionEvent J i) ≤ (A.pathLaw x).real B * p := by
  let F := Filtration.piLE (X := fun _ : ℕ => S)
  let L (s : S) := B ∩ (fun ω : ℕ → S => ω i) ⁻¹' {s}
  let E (s : S) := L s ∩ (fun ω : ℕ → S => ω (i + 1)) ⁻¹' {t | J s t}
  have hL (s : S) : MeasurableSet[F i] (L s) :=
    hB.inter (DiscreteProcess.measurable_eval_piLE _ (measurableSet_singleton _))
  have hE (s : S) : MeasurableSet (E s) := ((F.le i) _ (hL s)).inter
    (measurable_pi_apply _ MeasurableSet.of_discrete)
  have hD : Pairwise (Disjoint on L) := by
    intro s t hst
    exact Set.disjoint_left.2 fun _ hs ht => hst (hs.2.symm.trans ht.2)
  have hDE : Pairwise (Disjoint on E) := by
    intro s t hst
    exact (hD hst).mono Set.inter_subset_left Set.inter_subset_left
  have hsteps : B ∩ transitionEvent J i = ⋃ s : S, E s := by
    ext ω
    simp only [transitionEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, E, L,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨ω i, ⟨h.1, rfl⟩, h.2⟩, by rintro ⟨s, ⟨h, rfl⟩, h'⟩; exact ⟨h, h'⟩⟩
  have hmarks : B = ⋃ s : S, L s := by
    ext ω
    simp only [L, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨ω i, h, rfl⟩, by rintro ⟨s, h, rfl⟩; exact h⟩
  have hm (s : S) : (A.pathLaw x).real (E s) = (A.pathLaw x).real (L s) *
      (A.kernel s).real {t | J s t} :=
    A.toProcess.pathLaw_real_inter_eval_succ_of_state x i (hL s) s (fun _ h => h.2)
      MeasurableSet.of_discrete
  rw [hsteps, measureReal_iUnion_fintype hDE hE]
  calc
    _ ≤ ∑ s : S, (A.pathLaw x).real (L s) * p := by
      exact sum_le_sum fun s _ =>
        (hm s).le.trans (mul_le_mul_of_nonneg_left (hp s) measureReal_nonneg)
    _ = _ := by
      rw [← sum_mul, ← measureReal_iUnion_fintype hD (fun s => (F.le i) _ (hL s)), ← hmarks]

theorem pathLaw_real_transitionEvent_le (A : FinChain S) (x : S) (J : S → S → Prop)
    (p : ℝ) (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p) (i : ℕ) :
    (A.pathLaw x).real (transitionEvent J i) ≤ p := by
  simpa only [Set.univ_inter, probReal_univ, one_mul] using
    A.pathLaw_real_inter_transitionEvent_le x J p hp i Set.univ MeasurableSet.univ

theorem pathLaw_real_two_transitionEvents_le (A : FinChain S) (x : S) (J : S → S → Prop)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p)
    {i j : ℕ} (hij : i < j) :
    (A.pathLaw x).real (transitionEvent J i ∩ transitionEvent J j) ≤ p ^ 2 := by
  have hB := (Filtration.piLE (X := fun _ : ℕ => S)).mono (Nat.succ_le_of_lt hij) _
    (measurableSet_transitionEvent_piLE J i)
  apply (A.pathLaw_real_inter_transitionEvent_le x J p hp j (transitionEvent J i) hB).trans
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (A.pathLaw_real_transitionEvent_le x J p hp i) hp₀

theorem pathLaw_real_biUnion_two_transitionEvents_le (A : FinChain S) (x : S) (J : S → S → Prop)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p)
    (I : Finset (ℕ × ℕ)) (hI : ∀ i ∈ I, i.1 < i.2) :
    (A.pathLaw x).real (⋃ i ∈ I, transitionEvent J i.1 ∩ transitionEvent J i.2) ≤
      (I.card : ℝ) * p ^ 2 := by
  apply (measureReal_biUnion_finset_le I _).trans
  calc
    _ ≤ ∑ _ ∈ I, p ^ 2 := by
      exact sum_le_sum fun i hi => A.pathLaw_real_two_transitionEvents_le x J p hp₀ hp (hI i hi)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

theorem pathLaw_real_iUnion_transitionEvent_le (A : FinChain S) (x : S) (J : S → S → Prop)
    (p : ℝ) (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p)
    {I : Type*} [Fintype I] (i : I → ℕ) :
    (A.pathLaw x).real (⋃ k : I, transitionEvent J (i k)) ≤ (Fintype.card I : ℝ) * p := by
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : I, p := by
      exact sum_le_sum fun k _ => A.pathLaw_real_transitionEvent_le x J p hp (i k)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

theorem pathLaw_real_iUnion_close_transitionEvents_le (A : FinChain S) (x : S)
    (J : S → S → Prop) (p : ℝ) (hp₀ : 0 ≤ p)
    (hp : ∀ s, (A.kernel s).real {t | J s t} ≤ p) (m d : ℕ) :
    (A.pathLaw x).real (⋃ i : Fin m, ⋃ k : Fin d,
      transitionEvent J i.val ∩ transitionEvent J (i.val + k.val + 1)) ≤
      (m : ℝ) * (d : ℝ) * p ^ 2 := by
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin m, (d : ℝ) * p ^ 2 := by
      apply sum_le_sum
      intro i _
      apply (measureReal_iUnion_fintype_le _).trans
      calc
        _ ≤ ∑ _ : Fin d, p ^ 2 := by
          exact sum_le_sum fun k _ => A.pathLaw_real_two_transitionEvents_le x J p hp₀ hp (by omega)
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Rhone.MarkovChain.FinChain
