/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CaptureCoupling
public import Mathlib.MeasureTheory.Measure.Real

/-! # A quantitative bound for disagreement with the marked merger -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeCapture

open Finset Function MeasureTheory

def WrongMerger {b : ℕ} (L H : ℕ → Fin b → Parent) (Q : Fin b → ℕ) (n : ℕ) : Prop :=
  ∃ i j, ¬ (finalAssignment (assignment L H (n + 1)) Q i =
      finalAssignment (assignment L H (n + 1)) Q j ↔
    i = j ∨ (Marked L (n + 1) i ∧ Marked L (n + 1) j))

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {n b : ℕ} (L H : Ω → ℕ → Fin b → Parent) (Q : Ω → Fin b → ℕ)

theorem wrongMerger_prob_le (cL dH : Fin (n + 1) → ℝ) (cQ : ℝ)
    (hcL : ∀ t, 0 ≤ cL t) (hcQ : 0 ≤ cQ)
    (hFounderL : ∀ ω, SingletonHigh (L ω n)) (hFounderH : ∀ ω, SingletonHigh (H ω n))
    (hLprob : ∀ (t : Fin (n + 1)) (i j : Fin b), i ≠ j →
      μ.real {ω | high (L ω t i) = false ∧ L ω t i = L ω t j} ≤ cL t)
    (hHprob : ∀ (t : Fin (n + 1)) (i : Fin b), 0 < t.val →
      μ.real {ω | high (H ω t i) ≠ true} ≤ dH t)
    (hQprob : ∀ (i j : Fin b), i ≠ j → μ.real {ω | Q ω i = Q ω j} ≤ cQ) :
    μ.real {ω | WrongMerger (L ω) (H ω) (Q ω) n} ≤
      (∑ t : Fin (n + 1), (b : ℝ) ^ 2 * cL t) +
        (∑ t : Fin (n + 1), if t.val = 0 then 0 else (b : ℝ) * dH t) +
        (b : ℝ) ^ 2 * cQ := by
  classical
  let B (t : Fin (n + 1)) (i j : Fin b) : Set Ω :=
    if i = j then ∅ else {ω | high (L ω t i) = false ∧ L ω t i = L ω t j}
  let C (t : Fin (n + 1)) (i : Fin b) : Set Ω :=
    if t.val = 0 then ∅ else {ω | high (H ω t i) ≠ true}
  let D (i j : Fin b) : Set Ω := if i = j then ∅ else {ω | Q ω i = Q ω j}
  let BadL := ⋃ t, ⋃ i, ⋃ j, B t i j
  let BadH := ⋃ t, ⋃ i, C t i
  let BadQ := ⋃ i, ⋃ j, D i j
  have hsub : {ω | WrongMerger (L ω) (H ω) (Q ω) n} ⊆ (BadL ∪ BadH) ∪ BadQ := by
    intro ω hω
    by_contra! h
    have hL : ∀ t < n + 1, LowDistinct (L ω t) := by
      intro t ht i j hi hij
      by_contra! hne
      apply h
      exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨⟨t, ht⟩, Set.mem_iUnion.2 ⟨i,
        Set.mem_iUnion.2 ⟨j, by simpa [B, hne] using And.intro hi hij⟩⟩⟩))
    have hH : ∀ t < n + 1, 0 < t → ∀ i, high (H ω t i) = true := by
      intro t ht hpos i
      by_contra! hbad
      apply h
      exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨t, ht⟩, Set.mem_iUnion.2 ⟨i,
        by simpa [C, Nat.ne_of_gt hpos] using hbad⟩⟩))
    have hQ : Injective (Q ω) := by
      intro i j hij
      by_contra! hne
      apply h
      exact Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j,
        by simpa [D, hne] using hij⟩⟩)
    obtain ⟨i, j, hij⟩ := hω
    exact hij (fixedWord_joint_capture (L ω) (H ω) (Q ω) n hL hH (hFounderL ω) (hFounderH ω) hQ i j)
  have hB (t : Fin (n + 1)) (i j : Fin b) : μ.real (B t i j) ≤ cL t := by
    by_cases hij : i = j
    · simpa [B, hij] using hcL t
    · simpa [B, hij] using hLprob t i j hij
  have hD (i j : Fin b) : μ.real (D i j) ≤ cQ := by
    by_cases hij : i = j
    · simpa [D, hij] using hcQ
    · simpa [D, hij] using hQprob i j hij
  have hL : μ.real BadL ≤ ∑ t : Fin (n + 1), (b : ℝ) ^ 2 * cL t := by
    refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun t _ => ?_)
    calc
      _ ≤ ∑ i : Fin b, μ.real (⋃ j, B t i j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin b, ∑ _ : Fin b, cL t := sum_le_sum fun i _ =>
        (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun j _ => hB t i j)
      _ = _ := by simp [pow_two, mul_assoc]
  have hH : μ.real BadH ≤ ∑ t : Fin (n + 1), if t.val = 0 then 0 else (b : ℝ) * dH t := by
    refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun t _ => ?_)
    by_cases ht : t.val = 0
    · simp only [C, ht, ite_true, Set.iUnion_empty, measureReal_empty, le_refl]
    · simp only [ite_eq_right ht]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc
        _ ≤ ∑ _ : Fin b, dH t := sum_le_sum fun i _ => by
          simpa only [C, ite_eq_right ht] using hHprob t i (Nat.pos_of_ne_zero ht)
        _ = _ := by simp
  have hQ : μ.real BadQ ≤ (b : ℝ) ^ 2 * cQ := by
    calc
      _ ≤ ∑ i : Fin b, μ.real (⋃ j, D i j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin b, ∑ _ : Fin b, cQ := sum_le_sum fun i _ =>
        (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun j _ => hD i j)
      _ = _ := by simp [pow_two, mul_assoc]
  calc
    _ ≤ μ.real ((BadL ∪ BadH) ∪ BadQ) := measureReal_mono hsub
    _ ≤ μ.real (BadL ∪ BadH) + μ.real BadQ := measureReal_union_le _ _
    _ ≤ (μ.real BadL + μ.real BadH) + μ.real BadQ :=
      add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hL hH) hQ

theorem jointMerger_event_diff_le (A : Set (Fin b → Fin b → Prop)) :
    |μ.real {ω | (fun i j => finalAssignment (assignment (L ω) (H ω) (n + 1)) (Q ω) i =
        finalAssignment (assignment (L ω) (H ω) (n + 1)) (Q ω) j) ∈ A} -
      μ.real {ω | (fun i j => i = j ∨ (Marked (L ω) (n + 1) i ∧ Marked (L ω) (n + 1) j)) ∈ A}| ≤
     μ.real {ω | WrongMerger (L ω) (H ω) (Q ω) n} := by
  classical
  let E : Set Ω := {ω | (fun i j => finalAssignment (assignment (L ω) (H ω) (n + 1)) (Q ω) i =
      finalAssignment (assignment (L ω) (H ω) (n + 1)) (Q ω) j) ∈ A}
  let F : Set Ω := {ω |
    (fun i j => i = j ∨ (Marked (L ω) (n + 1) i ∧ Marked (L ω) (n + 1) j)) ∈ A}
  let G : Set Ω := {ω | WrongMerger (L ω) (H ω) (Q ω) n}
  have heq (ω : Ω) (h : ω ∉ G) : ω ∈ E ↔ ω ∈ F := by
    have hp : (fun i j => finalAssignment (assignment (L ω) (H ω) (n + 1)) (Q ω) i =
        finalAssignment (assignment (L ω) (H ω) (n + 1)) (Q ω) j) =
        (fun i j => i = j ∨ (Marked (L ω) (n + 1) i ∧ Marked (L ω) (n + 1) j)) := by
      funext i j
      exact propext (not_not.mp (fun hf => h ⟨i, j, hf⟩))
    change (_ ∈ A) ↔ (_ ∈ A)
    rw [hp]
  have h₁ : E ⊆ F ∪ G := by
    intro ω hω
    by_cases h : ω ∈ G
    · exact Or.inr h
    · exact Or.inl ((heq ω h).mp hω)
  have h₂ : F ⊆ E ∪ G := by
    intro ω hω
    by_cases h : ω ∈ G
    · exact Or.inr h
    · exact Or.inl ((heq ω h).mpr hω)
  have hu : μ.real E ≤ μ.real F + μ.real G :=
    (measureReal_mono h₁).trans (measureReal_union_le _ _)
  have hl : μ.real F ≤ μ.real E + μ.real G :=
    (measureReal_mono h₂).trans (measureReal_union_le _ _)
  change |μ.real E - μ.real F| ≤ μ.real G
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Probability

end Rhone.MarkovChain.TwoTypeCapture
