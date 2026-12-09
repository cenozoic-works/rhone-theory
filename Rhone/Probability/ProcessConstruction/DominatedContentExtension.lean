/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Finite-measure domination upgrades an algebra content to a measure -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Filter Set Finset
open scoped ENNReal Topology

namespace Rhone.Probability

variable {X : Type*} [MeasurableSpace X] {C : Set (Set X)}

theorem addContent_isSigmaSubadditive_of_dominated (hC : IsSetRing C)
    (hmC : ∀ A ∈ C, MeasurableSet A) (μ : Measure X) [IsFiniteMeasure μ]
    (m : AddContent ℝ≥0∞ C) (hm : ∀ A ∈ C, m A ≤ μ A) : m.IsSigmaSubadditive := by
  classical
  intro A hA hUnion
  let U := ⋃ n, A n
  let B (n : ℕ) := ⋃ i ∈ Finset.range n, A i
  let S (n : ℕ) := U \ B n
  have hB (n : ℕ) : B n ∈ C := hC.biUnion_mem _ (fun i _ ↦ hA i)
  have hS (n : ℕ) : S n ∈ C := hC.sdiff_mem hUnion (hB n)
  have hBS (n : ℕ) : B n ⊆ U := fun _ hx ↦ by
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion_of_mem i hi
  have hMono : Monotone B := by
    intro i j hij x hx
    obtain ⟨k,hk,hxk⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij),hxk⟩
  have hAnti : Antitone S := fun i j hij ↦ Set.sdiff_subset_sdiff (subset_refl _) (hMono hij)
  have hEmpty : (⋂ n, S n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := Set.mem_iInter.mp hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hh 0).1
    exact (hh (i+1)).2 (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self i),hi⟩)
  have hlim : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hEmpty, measure_empty] using tendsto_measure_iInter_atTop
      (fun n ↦ (hmC _ (hS n)).nullMeasurableSet) hAnti ⟨0, measure_ne_top μ _⟩
  have hBd (n : ℕ) : m U ≤ (∑' i, m (A i)) + μ (S n) := by
    have hDis : Disjoint (B n) (S n) := Set.disjoint_sdiff_right
    have hUnion' : B n ∪ S n = U := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hBS n hx
        · exact hx.1
      · intro hx
        by_cases hb : x ∈ B n
        · exact Or.inl hb
        · exact Or.inr ⟨hx,hb⟩
    calc
      m U = m (B n) + m (S n) := by rw [← hUnion', addContent_union hC (hB n) (hS n) hDis]
      _ ≤ (∑ i ∈ Finset.range n, m (A i)) + μ (S n) :=
        add_le_add (addContent_biUnion_le hC (fun i _ ↦ hA i)) (hm _ (hS n))
      _ ≤ _ := add_le_add_left (ENNReal.sum_le_tsum _) (μ (S n))
  have hlim' : Tendsto (fun n ↦ (∑' i, m (A i)) + μ (S n))
      atTop (𝓝 (∑' i, m (A i))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ∑' i, m (A i))).add hlim
  exact ge_of_tendsto hlim' (Eventually.of_forall hBd)

theorem existsUnique_measure_of_dominated_content (hC : IsSetRing C) (hu : (Set.univ : Set X) ∈ C)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (μ : Measure X) [IsFiniteMeasure μ] (m : AddContent ℝ≥0∞ C)
    (hm : ∀ A ∈ C, m A ≤ μ A) :
    ∃! η : Measure X, ∀ A ∈ C, η A = m A := by
  have hmC : ∀ A ∈ C, MeasurableSet A := by
    rw [hgen]
    exact fun _ hA ↦ MeasurableSpace.measurableSet_generateFrom hA
  have hs := addContent_isSigmaSubadditive_of_dominated hC hmC μ m hm
  let η := m.measure hC.isSetSemiring hgen.le hs
  have hη (A : Set X) (hA : A ∈ C) : η A = m A := m.measure_eq hC.isSetSemiring hgen hs hA
  refine ⟨η,hη,?_⟩
  intro ξ hξ
  let _ : IsFiniteMeasure ξ := ⟨by rw [hξ Set.univ hu]; exact (hm _ hu).trans_lt (measure_lt_top μ _)⟩
  apply ext_of_generate_finite C hgen hC.isSetSemiring.isPiSystem
  · exact fun A hA ↦ (hξ A hA).trans (hη A hA).symm
  · exact (hξ Set.univ hu).trans (hη Set.univ hu).symm

theorem existsUnique_submeasure_of_dominated_content (hC : IsSetRing C)
    (hu : (Set.univ : Set X) ∈ C) (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (μ : Measure X) [IsFiniteMeasure μ] (m : AddContent ℝ≥0∞ C)
    (hm : ∀ A ∈ C, m A ≤ μ A) :
    ∃! η : Measure X, η ≤ μ ∧ ∀ A ∈ C, η A = m A := by
  have hmC : ∀ A ∈ C, MeasurableSet A := by
    rw [hgen]
    exact fun _ hA ↦ MeasurableSpace.measurableSet_generateFrom hA
  have hc (A B : Set X) (hA : A ∈ C) (hB : B ∈ C) (hAB : Disjoint A B) :
      μ (A ∪ B) - m (A ∪ B) = (μ A - m A) + (μ B - m B) := by
    rw [measure_union hAB (hmC B hB), addContent_union hC hA hB hAB]
    have h := calc
      ((μ A - m A) + (μ B - m B)) + (m A + m B) =
        ((μ A - m A) + m A) + ((μ B - m B) + m B) := by ac_rfl
      _ = μ A + μ B := by rw [tsub_add_cancel_of_le (hm A hA), tsub_add_cancel_of_le (hm B hB)]
    have hf : m A + m B ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (measure_ne_top μ A) (hm A hA),
       ne_top_of_le_ne_top (measure_ne_top μ B) (hm B hB)⟩
    have he := congrArg (fun a : ℝ≥0∞ ↦ a - (m A + m B)) h
    rw [ENNReal.add_sub_cancel_right hf] at he
    exact he.symm
  let m' : AddContent ℝ≥0∞ C := hC.addContent_of_union (fun A ↦ μ A - m A)
    (by simp) (fun hA hB hAB ↦ hc _ _ hA hB hAB)
  obtain ⟨η,hη,hηu⟩ := existsUnique_measure_of_dominated_content hC hu hgen μ m hm
  obtain ⟨η',hη',_⟩ := existsUnique_measure_of_dominated_content hC hu hgen μ m'
    (fun A _ ↦ by change μ A - m A ≤ μ A; exact tsub_le_self)
  have heq (A : Set X) (hA : A ∈ C) : (η + η') A = μ A := by
    rw [Measure.add_apply, hη A hA, hη' A hA]
    change m A + (μ A - m A) = μ A
    exact add_tsub_cancel_of_le (hm A hA)
  let _ : IsFiniteMeasure (η + η') := ⟨by rw [heq Set.univ hu]; exact measure_lt_top μ _⟩
  have ht : η + η' = μ := ext_of_generate_finite C hgen hC.isSetSemiring.isPiSystem
    heq (heq Set.univ hu)
  refine ⟨η,⟨?_, hη⟩, fun _ h ↦ hηu _ h.2⟩
  exact ht ▸ Measure.le_add_right (le_rfl : η ≤ η)

end Rhone.Probability
