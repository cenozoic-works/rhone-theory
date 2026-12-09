/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionRestart
public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.MarkovChain.PathProduct

/-! # Aggregate departures that could contain two observed changes -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

open MeasureTheory ProbabilityTheory Finset Function

variable {S T O : Type*} [Fintype S] [Fintype T] [DecidableEq T]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]

private theorem pathLaw_real_evalOne (A : FinChain S) (x : S) (B : Set S) :
    (A.pathLaw x).real ((fun ω => ω 1) ⁻¹' B) = (A.kernel x).real B := by
  change (A.toProcess.pathLaw x).real ((fun ω => ω (0 + 1)) ⁻¹' B) = _
  rw [← map_measureReal_apply (measurable_pi_apply _) MeasurableSet.of_discrete,
    A.toProcess.map_eval_succ, A.toProcess.map_eval_zero, Measure.dirac_bind (Kernel.measurable _)]
  rfl

private theorem pathLaw_real_twoStep (A : FinChain S) (x : S) (F : Finset S) (G : S → Set S) :
    (A.pathLaw x).real {ω | ω 1 ∈ F ∧ ω 2 ∈ G (ω 1)} =
      ∑ y ∈ F, A.P x y * (A.kernel y).real (G y) := by
  let B (y : S) : Set (ℕ → S) := (fun ω => ω 1) ⁻¹' {y} ∩ (fun ω => ω 2) ⁻¹' G y
  have h : {ω : ℕ → S | ω 1 ∈ F ∧ ω 2 ∈ G (ω 1)} = ⋃ y ∈ F, B y := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, B]
    exact ⟨fun h => ⟨ω 1, h.1, rfl, h.2⟩, by rintro ⟨y, hF, h₁, h₂⟩; subst y; exact ⟨hF, h₂⟩⟩
  have hB (y : S) : MeasurableSet (B y) :=
    (measurable_pi_apply _ (measurableSet_singleton _)).inter
      (measurable_pi_apply _ MeasurableSet.of_discrete)
  have hd : (↑F : Set S).PairwiseDisjoint B := by
    intro y _ z _ hne
    exact Set.disjoint_left.2 fun _ hy hz => hne (hy.1.symm.trans hz.1)
  rw [h, measureReal_biUnion_finset hd (fun y _ => hB y)]
  apply sum_congr rfl
  intro y _
  have hp := A.toProcess.pathLaw_real_inter_eval_succ_of_state x 1
    (DiscreteProcess.measurable_eval_piLE 1 (measurableSet_singleton y)) y
    (fun ω hω => hω) (A := G y) MeasurableSet.of_discrete
  change (A.pathLaw x).real (B y) = _ at hp
  rw [hp]
  change (A.pathLaw x).real ((fun ω => ω 1) ⁻¹' {y}) * (A.kernel y).real (G y) = _
  rw [pathLaw_real_evalOne, A.kernel_real_singleton]

def badSingletonExcursion (f : S → T) (q a : T) (obs : S → O) : Set (ℕ → S) :=
  {ω | f (ω 0) = q ∧ f (ω 1) ≠ q ∧
    (¬ (f (ω 1) = a ∧ f (ω 2) = q) ∨ (f (ω 2) = q ∧ obs (ω 1) ≠ obs (ω 2)))}

omit [Fintype S] [Fintype T] [DecidableEq T] in
theorem measurableSet_badSingletonExcursion [Countable S] (f : S → T) (q a : T) (obs : S → O) :
    MeasurableSet (badSingletonExcursion f q a obs) := by
  let B (x : S) : Set S := {y | ¬ (f x = a ∧ f y = q) ∨ (f y = q ∧ obs x ≠ obs y)}
  have h : badSingletonExcursion f q a obs = (fun ω => ω 0) ⁻¹' {x | f x = q} ∩
      ⋃ x : S, ((fun ω => ω 1) ⁻¹' ({x} ∩ {x | f x ≠ q})) ∩ (fun ω => ω 2) ⁻¹' B x := by
    ext ω
    simp only [badSingletonExcursion, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, B]
    exact and_congr_right' ⟨fun h => ⟨ω 1, ⟨rfl, h.1⟩, h.2⟩, by
      rintro ⟨x, ⟨h₁, h₂⟩, h₃⟩
      subst x
      exact ⟨h₂, h₃⟩⟩
  rw [h]
  exact (measurable_pi_apply _ MeasurableSet.of_discrete).inter
    (MeasurableSet.iUnion fun _ => (measurable_pi_apply _ MeasurableSet.of_discrete).inter
      (measurable_pi_apply _ MeasurableSet.of_discrete))

theorem pathLaw_real_badSingletonExcursion_le (A : FinChain S) (R : FinChain T) (f : S → T)
    (hL : A.Lumps f R) (q a : T) (ha : a ≠ q) (obs : S → O) (δ : ℝ) (hδ : 0 ≤ δ)
    (hreturn : ∀ y : S, (A.kernel y).real {z | f z = q ∧ obs y ≠ obs z} ≤ δ)
    (x : S) :
    (A.pathLaw x).real (badSingletonExcursion f q a obs) ≤
      (1 - R.P q q - R.P q a * R.P a q) + (1 - R.P q q) * δ := by
  classical
  let D : Set (ℕ → S) := {ω | f (ω 1) ≠ q}
  let G : Set (ℕ → S) := {ω | f (ω 1) = a ∧ f (ω 2) = q}
  let E : Set (ℕ → S) := {ω | f (ω 1) ≠ q ∧ f (ω 2) = q ∧ obs (ω 1) ≠ obs (ω 2)}
  have hG : MeasurableSet G := by
    change MeasurableSet ((fun ω : ℕ → S => ω 1) ⁻¹' {y | f y = a} ∩
      (fun ω : ℕ → S => ω 2) ⁻¹' {y | f y = q})
    exact (measurable_pi_apply _ MeasurableSet.of_discrete).inter
      (measurable_pi_apply _ MeasurableSet.of_discrete)
  have hGD : G ⊆ D := fun ω hω => fun h => ha (hω.1.symm.trans h)
  have hsum (b : T) : ∑ y ∈ univ.filter (fun y : S => f y = b), A.P x y = R.P (f x) b :=
    hL x b
  have hprod : (A.pathLaw x).real G = R.P (f x) a * R.P a q := by
    have he : G = {ω | ω 1 ∈ univ.filter (fun y : S => f y = a) ∧ ω 2 ∈ {z | f z = q}} := by
      ext ω
      simp [G]
    rw [he]
    rw [A.pathLaw_real_twoStep x (univ.filter (fun y : S => f y = a))
      (fun _ => {z | f z = q})]
    simp_rw [hL.kernel_real_fibre]
    calc
      _ = ∑ y ∈ univ.filter (fun y : S => f y = a), A.P x y * R.P a q := by
        exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
      _ = _ := by rw [← sum_mul, hsum]
  have hdep : (A.pathLaw x).real D = 1 - R.P (f x) q := by
    change (A.pathLaw x).real ((fun ω => ω 1) ⁻¹' ({z | f z = q} : Set S)ᶜ) = _
    rw [pathLaw_real_evalOne, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      hL.kernel_real_fibre]
  have hextra : (A.pathLaw x).real E ≤ (1 - R.P (f x) q) * δ := by
    have he : E = {ω | ω 1 ∈ univ.filter (fun y : S => f y ≠ q) ∧
        ω 2 ∈ {z | f z = q ∧ obs (ω 1) ≠ obs z}} := by ext ω; simp [E]
    rw [he]
    rw [pathLaw_real_twoStep A x (univ.filter (fun y : S => f y ≠ q))
      (fun y => {z | f z = q ∧ obs y ≠ obs z})]
    have hs : (∑ y ∈ univ.filter (fun y : S => f y ≠ q), A.P x y) = 1 - R.P (f x) q := by
      have hF : (↑(univ.filter (fun y : S => f y ≠ q)) : Set S) = {z | f z = q}ᶜ := by
        ext y
        simp
      rw [← hdep]
      simp_rw [← A.kernel_real_singleton]
      rw [sum_measureReal_singleton, hF]
      exact (pathLaw_real_evalOne A x _).symm
    calc
      _ ≤ ∑ y ∈ univ.filter (fun y : S => f y ≠ q), A.P x y * δ := by
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hreturn y) (A.nonneg x y)
      _ = _ := by rw [← sum_mul, hs]
  by_cases hx : f x = q
  · have hE : badSingletonExcursion f q a obs =ᵐ[A.pathLaw x] (D \ G) ∪ E := by
      filter_upwards [A.ae_eval_zero x] with ω hω
      simp only [badSingletonExcursion, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, D, G, E,
        hω, hx, true_and]
      exact propext and_or_left
    rw [measureReal_congr hE]
    refine le_trans (measureReal_union_le _ _) (add_le_add ?_ ?_)
    · rw [measureReal_sdiff hGD hG, hdep, hprod, hx]
    · rwa [hx] at hextra
  · have hE : badSingletonExcursion f q a obs =ᵐ[A.pathLaw x] ∅ := by
      filter_upwards [A.ae_eval_zero x] with ω hω
      simp [badSingletonExcursion, hω, hx]
    rw [measureReal_congr hE, measureReal_empty]
    have hle (i j : T) : R.P i j ≤ 1 :=
      (single_le_sum (fun z _ => R.nonneg i z) (mem_univ j)).trans_eq (R.row_sum i)
    have hleft : R.P q a ≤ 1 - R.P q q := by
      have h₁ := single_le_sum (f := fun z => R.P q z) (fun z _ => R.nonneg q z)
        (mem_erase.2 ⟨ha, mem_univ _⟩)
      have h₂ := sum_erase_add univ (fun z => R.P q z) (mem_univ q)
      rw [R.row_sum q] at h₂
      linarith
    have hmul : R.P q a * R.P a q ≤ 1 - R.P q q :=
      (mul_le_of_le_one_right (R.nonneg _ _) (hle _ _)).trans hleft
    exact add_nonneg (sub_nonneg.2 hmul) (mul_nonneg (sub_nonneg.2 (hle _ _)) hδ)

theorem pathLaw_real_iUnion_badSingletonExcursion_le (A : FinChain S) (R : FinChain T) (f : S → T)
    (hL : A.Lumps f R) (q a : T) (ha : a ≠ q) (obs : S → O) (δ : ℝ) (hδ : 0 ≤ δ)
    (hreturn : ∀ y : S, (A.kernel y).real {z | f z = q ∧ obs y ≠ obs z} ≤ δ)
    (x : S) (m : ℕ) :
    (A.pathLaw x).real
      (⋃ i : Fin m, {ω | (fun k => ω (i.val + k)) ∈ badSingletonExcursion f q a obs}) ≤
      (m : ℝ) * ((1 - R.P q q - R.P q a * R.P a q) + (1 - R.P q q) * δ) := by
  classical
  let b := (1 - R.P q q - R.P q a * R.P a q) + (1 - R.P q q) * δ
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, b := by
      apply sum_le_sum
      intro i _
      rw [A.pathLaw_real_shift x i.val (measurableSet_badSingletonExcursion f q a obs)]
      calc
        _ ≤ ∑ y, A.stepN i.val x y * b := by
          exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (A.pathLaw_real_badSingletonExcursion_le R f hL q a ha obs δ hδ hreturn y)
            (A.stepN_nonneg i.val x y)
        _ = b := by rw [← sum_mul, A.stepN_row_sum, one_mul]
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, b]

omit [Fintype S] [Fintype T] [DecidableEq T] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem mem_badSingletonExcursion_of_twoChanges (f : S → T) (q a : T) (obs : S → O)
    (ω : ℕ → S) {i j k l : ℕ} (hstart : f (ω i) = q) (hdepart : f (ω (i + 1)) ≠ q)
    (hnoReturn : ∀ t, i < t → t < j → f (ω t) ≠ q)
    (hik : i ≤ k) (hkl : k < l) (hlj : l < j)
    (hl : obs (ω l) ≠ obs (ω (l + 1))) :
    (fun s => ω (i + s)) ∈ badSingletonExcursion f q a obs := by
  change f (ω i) = q ∧ f (ω (i + 1)) ≠ q ∧
    (¬ (f (ω (i + 1)) = a ∧ f (ω (i + 2)) = q) ∨
      (f (ω (i + 2)) = q ∧ obs (ω (i + 1)) ≠ obs (ω (i + 2))))
  refine ⟨hstart, hdepart, ?_⟩
  by_cases h : f (ω (i + 1)) = a ∧ f (ω (i + 2)) = q
  · have hj : j ≤ i + 2 := by
      by_contra! hj
      exact hnoReturn (i + 2) (by omega) hj h.2
    have he : l = i + 1 := by omega
    subst l
    exact Or.inr ⟨h.2, hl⟩
  · exact Or.inl h

end Rhone.MarkovChain.FinChain
