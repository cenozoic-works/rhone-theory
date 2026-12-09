/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-! # Extending cylindrical laws through their countable realizations -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Rhone.Probability

variable {K S : Type*} [MeasurableSpace S] [Nonempty K] [Nonempty S]

theorem exists_projectiveLimit_of_sequenceLaws
    (P : ∀ J : Finset K, Measure (J → S))
    [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : K ↦ S) P)
    (hseq : ∀ e : ℕ → K, ∃ L : Measure (ℕ → S),
      ∀ (J : Finset K) (j : J → ℕ), (∀ i, e (j i) = i.1) →
        L.map (fun x i ↦ x (j i)) = P J) :
    ∃! L : Measure (K → S), IsProjectiveLimit (α := fun _ : K ↦ S) L P := by
  classical
  let C := measurableCylinders (fun _ : K ↦ S)
  let c := projectiveFamilyContent hP
  have hc : c.IsSigmaSubadditive := by
    intro A hA hU
    obtain ⟨J, U, hUm, hUeq⟩ := (mem_measurableCylinders _).mp hU
    choose I V hVm hVeq using fun n ↦ (mem_measurableCylinders _).mp (hA n)
    let W : Set K := (J : Set K) ∪ ⋃ n : ℕ, (I n : Set K)
    have hW : W.Countable := J.finite_toSet.countable.union
      (Set.countable_iUnion fun n ↦ (I n).finite_toSet.countable)
    obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp hW
    obtain ⟨L, hL⟩ := hseq e
    have hrep (i : K) (hi : i ∈ W) : ∃ k : ℕ, e k = i := he hi
    choose k hk using hrep
    let f : (ℕ → S) → (K → S) := fun x i ↦ if hi : i ∈ W then x (k i hi) else Classical.choice ‹Nonempty S›
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i ∈ W
      · simpa only [f, dite_eq_left hi] using (measurable_pi_apply (X := fun _ : ℕ ↦ S) (k i hi))
      · simpa only [f, dite_eq_right hi] using
          (measurable_const (a := Classical.choice ‹Nonempty S›) : Measurable (fun _ : ℕ → S ↦ _))
    let M := L.map f
    have hp (J' : Finset K) (hJ' : (J' : Set K) ⊆ W) : M.map J'.restrict = P J' := by
      have hm : Measurable (J'.restrict : (K → S) → (J' → S)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      rw [Measure.map_map hm hf]
      let j (i : J') := k i.1 (hJ' i.2)
      have heq : J'.restrict ∘ f = (fun x i ↦ x (j i)) := by
        funext x i
        change f x i.1 = _
        simp only [f, j, dite_eq_left (hJ' i.2)]
      rw [heq]
      exact hL J' j (fun i ↦ hk i.1 (hJ' i.2))
    have hval (J' : Finset K) (hJ' : (J' : Set K) ⊆ W) {V : Set (J' → S)}
        (hV : MeasurableSet V) : c (cylinder J' V) = M (cylinder J' V) := by
      have hm : Measurable (J'.restrict : (K → S) → (J' → S)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      rw [show c (cylinder J' V) = P J' V from projectiveFamilyContent_cylinder hP hV]
      rw [cylinder, ← Measure.map_apply hm hV, hp J' hJ']
    have hleft : c (⋃ n, A n) = M (⋃ n, A n) := by
      rw [hUeq]
      exact hval J (fun _ hi ↦ Or.inl hi) hUm
    have hright (n : ℕ) : c (A n) = M (A n) := by
      rw [hVeq n]
      exact hval (I n) (fun _ hi ↦ Or.inr (Set.mem_iUnion_of_mem n hi)) (hVm n)
    simpa only [hleft, hright] using (measure_iUnion_le (μ := M) A)
  let L := c.measure isSetSemiring_measurableCylinders generateFrom_measurableCylinders.symm.le hc
  have hL : IsProjectiveLimit (α := fun _ : K ↦ S) L P := by
    intro J
    ext U hU
    have hmr : Measurable (J.restrict : (K → S) → (J → S)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    rw [Measure.map_apply hmr hU]
    change L (cylinder J U) = _
    rw [show L (cylinder J U) = c (cylinder J U) from
      c.measure_eq isSetSemiring_measurableCylinders generateFrom_measurableCylinders.symm hc
        ((mem_measurableCylinders _).mpr ⟨J, U, hU, rfl⟩)]
    exact projectiveFamilyContent_cylinder hP hU
  exact ⟨L, hL, fun M hM ↦ hM.unique hL⟩

end Rhone.Probability
