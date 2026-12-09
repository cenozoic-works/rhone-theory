/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ThreeCollision

/-! # Quantitative multiple-merger control for arbitrary finite Mendelian samples -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [DiscreteMeasurableSpace I]

theorem annealedMendelSampleStepLaw_real_triple_at (x : A → GeneSlot I)
    (hx : Function.Injective x) (g : Fin 3 ↪ A) :
    (annealedMendelSampleStepLaw x).real {z | ∀ j, z (g j) = z (g 0)} =
      (1 / (2 * (Fintype.card I : ℝ))) ^ 2 := by
  let R (z : A → GeneSlot I) := z ∘ g
  have hR : Measurable R := Measurable.of_eval fun a => measurable_pi_apply (g a)
  let E : Set (Fin 3 → GeneSlot I) := {z | ∀ j, z j = z 0}
  change (annealedMendelSampleStepLaw x).real (R ⁻¹' E) = _
  rw [← map_measureReal_apply hR MeasurableSet.of_discrete,
    map_annealedMendelSampleStepLaw_restrict x g]
  exact annealedMendelSampleStepLaw_real_triple _ (hx.comp g.injective)

theorem annealedMendelSampleStepLaw_real_disjoint_double_pair
    (x : A → GeneSlot I) (hx : Function.Injective x) (g : Fin 2 ⊕ Fin 2 ↪ A) :
    (annealedMendelSampleStepLaw x).real {z |
      z (g (Sum.inl 0)) = z (g (Sum.inl 1)) ∧ z (g (Sum.inr 0)) = z (g (Sum.inr 1))} =
      (1 / (2 * (Fintype.card I : ℝ))) ^ 2 := by
  let F (z : A → GeneSlot I) := z ∘ g
  let R (z : Fin 2 ⊕ Fin 2 → GeneSlot I) := (fun a => z (Sum.inl a), fun b => z (Sum.inr b))
  let E : Set (Fin 2 → GeneSlot I) := {z | z 0 = z 1}
  let y (a : Fin 2) := x (g (Sum.inl a))
  let v (b : Fin 2) := x (g (Sum.inr b))
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply (g i)
  have hR : Measurable R := Measurable.of_discrete
  have hSep : Sum.elim y v = x ∘ g := by
    funext i
    cases i <;> rfl
  have hInj : Function.Injective (Sum.elim y v) := hSep ▸ (hx.comp g.injective)
  change (annealedMendelSampleStepLaw x).real ((R ∘ F) ⁻¹' (E ×ˢ E)) = _
  rw [← map_measureReal_apply (hR.comp hF) MeasurableSet.of_discrete,
    ← Measure.map_map hR hF, map_annealedMendelSampleStepLaw_restrict x g, ← hSep,
    map_annealedMendelSampleStepLaw_split_of_disjoint y v hInj,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change (annealedMendelSampleStepLaw y).real E * (annealedMendelSampleStepLaw v).real E = _
  rw [annealedMendelSampleStepLaw_real_same_pair y (hx.comp (g.injective.comp Sum.inl_injective))
      (by decide : (0 : Fin 2) ≠ 1),
    annealedMendelSampleStepLaw_real_same_pair v (hx.comp (g.injective.comp Sum.inr_injective))
      (by decide : (0 : Fin 2) ≠ 1), pow_two]

def mendelMultipleCollision (z : A → GeneSlot I) : Prop :=
  (∃ g : Fin 3 ↪ A, ∀ j, z (g j) = z (g 0)) ∨
    ∃ g : Fin 2 ⊕ Fin 2 ↪ A,
      z (g (Sum.inl 0)) = z (g (Sum.inl 1)) ∧ z (g (Sum.inr 0)) = z (g (Sum.inr 1))

def mendelOnlyPairCollision (z : A → GeneSlot I) (a b : A) : Prop :=
  z a = z b ∧ ∀ i j, i ≠ j → z i = z j → (i = a ∧ j = b) ∨ (i = b ∧ j = a)

omit [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private theorem mendelMultipleCollision_of_two_pairs (z : A → GeneSlot I)
    {a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) (h₁ : z a = z b) (h₂ : z c = z d)
    (hDifferent : ¬ ((c = a ∧ d = b) ∨ (c = b ∧ d = a))) :
    mendelMultipleCollision z := by
  have hTriple (r : A) (ha : a ≠ r) (hb : b ≠ r) (hEq : z r = z a) :
      mendelMultipleCollision z := by
    let g : Fin 3 → A := Fin.cons a (Fin.cons b (fun _ => r))
    have hg : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (hab hij).elim
        | exact (hab hij.symm).elim
        | exact (ha hij).elim
        | exact (ha hij.symm).elim
        | exact (hb hij).elim
        | exact (hb hij.symm).elim
    left
    refine ⟨⟨g, hg⟩, fun j => ?_⟩
    fin_cases j
    · rfl
    · exact h₁.symm
    · exact hEq
  have hDisjoint (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
      mendelMultipleCollision z := by
    let g : Fin 2 ⊕ Fin 2 → A := Sum.elim
      (Fin.cons a (fun _ => b)) (Fin.cons c (fun _ => d))
    have hg : Function.Injective g := by
      intro i j hij
      cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
        simp_all [g, Ne.symm hab, Ne.symm hcd, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]
    exact Or.inr ⟨⟨g, hg⟩, h₁, h₂⟩
  by_cases hc : c = a ∨ c = b
  · by_cases hd : d = a ∨ d = b
    · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
    · have hEq : z c = z a := hc.elim (fun h => congrArg z h)
        (fun h => (congrArg z h).trans h₁.symm)
      exact hTriple d (fun h => hd (Or.inl h.symm)) (fun h => hd (Or.inr h.symm))
        (h₂.symm.trans hEq)
  · by_cases hd : d = a ∨ d = b
    · have hEq : z d = z a := hd.elim (fun h => congrArg z h)
        (fun h => (congrArg z h).trans h₁.symm)
      exact hTriple c (fun h => hc (Or.inl h.symm)) (fun h => hc (Or.inr h.symm))
        (h₂.trans hEq)
    · exact hDisjoint (fun h => hc (Or.inl h.symm)) (fun h => hd (Or.inl h.symm))
        (fun h => hc (Or.inr h.symm)) (fun h => hd (Or.inr h.symm))

theorem annealedMendelSampleStepLaw_real_multiple_collision_le [Fintype A]
    (x : A → GeneSlot I) (hx : Function.Injective x) :
    (annealedMendelSampleStepLaw x).real {z | mendelMultipleCollision z} ≤
      ((Fintype.card A).descFactorial 3 + (Fintype.card A).descFactorial 4 : ℝ) *
        (1 / (2 * (Fintype.card I : ℝ))) ^ 2 := by
  classical
  let E (g : Fin 3 ↪ A) : Set (A → GeneSlot I) := {z | ∀ j, z (g j) = z (g 0)}
  let F (g : Fin 2 ⊕ Fin 2 ↪ A) : Set (A → GeneSlot I) := {z |
    z (g (Sum.inl 0)) = z (g (Sum.inl 1)) ∧ z (g (Sum.inr 0)) = z (g (Sum.inr 1))}
  let μ := annealedMendelSampleStepLaw x
  have hEvent : {z | mendelMultipleCollision z} =
      (⋃ g, E g) ∪ (⋃ g, F g) := by
    ext z
    simp [mendelMultipleCollision, E, F]
  rw [hEvent]
  calc
    _ ≤ μ.real (⋃ g, E g) + μ.real (⋃ g, F g) := measureReal_union_le _ _
    _ ≤ (∑ g, μ.real (E g)) + (∑ g, μ.real (F g)) :=
      add_le_add (measureReal_iUnion_fintype_le E) (measureReal_iUnion_fintype_le F)
    _ = _ := by
      simp_rw [show ∀ g, μ.real (E g) = (1 / (2 * (Fintype.card I : ℝ))) ^ 2 from
        annealedMendelSampleStepLaw_real_triple_at x hx,
        show ∀ g, μ.real (F g) = (1 / (2 * (Fintype.card I : ℝ))) ^ 2 from
          annealedMendelSampleStepLaw_real_disjoint_double_pair x hx]
      simp [Fintype.card_embedding_eq, add_mul, nsmul_eq_mul]

theorem annealedMendelSampleStepLaw_real_only_pair_error [Fintype A] (x : A → GeneSlot I)
    (hx : Function.Injective x) {a b : A} (hab : a ≠ b) :
    let p : ℝ := 1 / (2 * (Fintype.card I : ℝ))
    let ε := p - (annealedMendelSampleStepLaw x).real {z | mendelOnlyPairCollision z a b}
    0 ≤ ε ∧
      ε ≤ ((Fintype.card A).descFactorial 3 + (Fintype.card A).descFactorial 4 : ℝ) * p ^ 2 := by
  classical
  let μ := annealedMendelSampleStepLaw x
  let C : Set (A → GeneSlot I) := {z | z a = z b}
  let B : Set (A → GeneSlot I) := {z | mendelOnlyPairCollision z a b}
  have hBC : B ⊆ C := fun _ hz => hz.1
  have hSub : C \ B ⊆ {z | mendelMultipleCollision z} := by
    intro z hz
    have h₁ : z a = z b := hz.1
    have hB : ¬ mendelOnlyPairCollision z a b := hz.2
    simp only [mendelOnlyPairCollision, h₁, true_and] at hB
    push Not at hB
    obtain ⟨c, d, hcd, h₂, hOther⟩ := hB
    exact mendelMultipleCollision_of_two_pairs z hab hcd h₁ h₂
      (fun h => h.elim (fun h => hOther.1 h.1 h.2) (fun h => hOther.2 h.1 h.2))
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    rw [annealedMendelSampleStepLaw_eq_uniform x hx]
    infer_instance
  have hPair : μ.real C = 1 / (2 * (Fintype.card I : ℝ)) :=
    annealedMendelSampleStepLaw_real_same_pair x hx hab
  have hErr : 1 / (2 * (Fintype.card I : ℝ)) - μ.real B = μ.real (C \ B) := by
    rw [measureReal_sdiff hBC MeasurableSet.of_discrete, hPair]
  change 0 ≤ 1 / (2 * (Fintype.card I : ℝ)) - μ.real B ∧ _
  rw [hErr]
  exact ⟨measureReal_nonneg,
    (measureReal_mono hSub).trans (annealedMendelSampleStepLaw_real_multiple_collision_le x hx)⟩

end Rhone.Coalescent.PedigreeConditioning
