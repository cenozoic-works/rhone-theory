/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak convergence from finite product projections -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

private def IsOpenCylinder (s : Set (∀ i, A i)) : Prop :=
  ∃ (I : Finset ι) (u : Set (∀ i : I, A i)), IsOpen u ∧ s = I.restrict ⁻¹' u

private theorem isOpenCylinder_empty : IsOpenCylinder (∅ : Set (∀ i, A i)) :=
  ⟨∅, ∅, isOpen_empty, rfl⟩

private theorem IsOpenCylinder.union {s t : Set (∀ i, A i)}
    (hs : IsOpenCylinder s) (ht : IsOpenCylinder t) : IsOpenCylinder (s ∪ t) := by
  classical
  obtain ⟨I, u, hu, rfl⟩ := hs
  obtain ⟨J, v, hv, rfl⟩ := ht
  let hI : I ⊆ I ∪ J := Finset.subset_union_left
  let hJ : J ⊆ I ∪ J := Finset.subset_union_right
  exact ⟨I ∪ J, Finset.restrict₂ hI ⁻¹' u ∪ Finset.restrict₂ hJ ⁻¹' v,
    (hu.preimage (Finset.continuous_restrict₂ hI)).union
      (hv.preimage (Finset.continuous_restrict₂ hJ)), rfl⟩

private theorem exists_isOpenCylinder_of_mem {u : Set (∀ i, A i)} (hu : IsOpen u)
    {x : ∀ i, A i} (hx : x ∈ u) :
    ∃ s, IsOpenCylinder s ∧ IsOpen s ∧ x ∈ s ∧ s ⊆ u := by
  obtain ⟨I, v, hv, hvu⟩ := isOpen_pi_iff.mp hu x hx
  let w : Set (∀ i : I, A i) := Set.univ.pi fun i => v i
  have hw : IsOpen w :=
    isOpen_set_pi (Set.toFinite _) fun i _ => (hv i i.2).1
  have hEq : I.restrict ⁻¹' w = (I : Set ι).pi v := by
    ext p
    change (∀ i : I, i ∈ (Set.univ : Set I) → p i ∈ v i) ↔ ∀ i ∈ (I : Set ι), p i ∈ v i
    exact ⟨fun h i hi => h ⟨i, hi⟩ (mem_univ _), fun h i _ => h i i.2⟩
  exact ⟨_, ⟨I, w, hw, rfl⟩, hw.preimage I.continuous_restrict,
    hEq.symm ▸ (fun i hi => (hv i hi).2), hEq.symm ▸ hvu⟩

private theorem IsOpenCylinder.biUnion {P : Type*} {f : P → ∀ i, A i}
    {G : Set (∀ i, A i)} (T : Finset (Set P))
    (hT : ∀ t ∈ T, ∃ a, IsOpenCylinder a ∧ a ⊆ G ∧ f ⁻¹' a = t) :
    ∃ a, IsOpenCylinder a ∧ a ⊆ G ∧ f ⁻¹' a = ⋃ t ∈ T, t := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, isOpenCylinder_empty, empty_subset _, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨a, ha, haG, hfa⟩ := hT t (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hbG, hfb⟩ := ih (fun v hv => hT v (Finset.mem_insert_of_mem hv))
    exact ⟨a ∪ b, ha.union hb, union_subset haG hbG, by simp [preimage_union, hfa, hfb]⟩

/-- Source: mathlib4_2026_portmanteau. -/
theorem tendsto_probabilityMeasure_of_finite_projections
    [∀ i, TopologicalSpace.PseudoMetrizableSpace (A i)]
    [MeasurableSpace (∀ i, A i)] [BorelSpace (∀ i, A i)]
    {P : Type*} [TopologicalSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P] {f : P → ∀ i, A i} (hf : Continuous f)
    (ν : ProbabilityMeasure P) (μ : ℕ → ProbabilityMeasure (∀ i, A i))
    (h : ∀ I : Finset ι,
      let Y := ∀ i : I, A i
      let : MeasurableSpace Y := borel _
      let : BorelSpace Y := ⟨rfl⟩
      Tendsto (fun n => (μ n).map I.restrict) atTop (𝓝 ((ν.map f).map I.restrict))) :
    Tendsto μ atTop (𝓝 (ν.map f)) := by
  classical
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  refine le_of_forall_lt fun r hr => ?_
  let Q := ↥(f ⁻¹' G)
  choose a ha using fun x : Q => exists_isOpenCylinder_of_mem hG x.2
  let U (x : Q) := f ⁻¹' a x
  have hU : (⋃ x, U x) = f ⁻¹' G := by
    apply Subset.antisymm
    · exact iUnion_subset fun x => preimage_mono (ha x).2.2.2
    · exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (ha ⟨x, hx⟩).2.2.1⟩
  obtain ⟨J, hJ, hJU⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun x => (ha x).2.1.preimage hf)
  have hGval : (ν.map f : Measure (∀ i, A i)) G = (ν : Measure P) (⋃ x ∈ J, U x) := by
    rw [ProbabilityMeasure.map_apply' ν hf.measurable.aemeasurable hG.measurableSet, hJU, hU]
  have hJne : J.Nonempty := by
    by_contra hJ0
    change r < (ν.map f : Measure (∀ i, A i)) G at hr
    rw [hGval, Set.not_nonempty_iff_eq_empty.mp hJ0] at hr
    simp at hr
  obtain ⟨g, hg⟩ := hJ.exists_eq_range hJne
  have hlim : Tendsto (fun n => (ν : Measure P) (accumulate (U ∘ g) n)) atTop
      (𝓝 ((ν.map f : Measure (∀ i, A i)) G)) := by
    rw [hGval, hg, biUnion_range]
    exact tendsto_measure_iUnion_accumulate
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 r hr).exists
  let T := (Finset.range (n + 1)).image (U ∘ g)
  have hacc : (⋃ t ∈ T, t) = accumulate (U ∘ g) n := by
    simp [T, accumulate_def]
  obtain ⟨s, ⟨I, V, hV, rfl⟩, hsub, hs⟩ :=
    IsOpenCylinder.biUnion (G := G) T (fun t ht => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨a (g j), (ha (g j)).1, (ha (g j)).2.2.2, rfl⟩)
  have hV' := hV.preimage I.continuous_restrict
  have hmass : r < (ν.map f : Measure (∀ i, A i)) (I.restrict ⁻¹' V) := by
    rw [ProbabilityMeasure.map_apply' ν hf.measurable.aemeasurable hV'.measurableSet, hs, hacc]
    exact hn
  let Y := ∀ i : I, A i
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  have hπ : Measurable (I.restrict : (∀ i, A i) → Y) := I.continuous_restrict.measurable
  have hIn := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h I) hV
  simp_rw [ProbabilityMeasure.map_apply' _ hπ.aemeasurable hV.measurableSet] at hIn
  exact hmass.trans_le (hIn.trans (liminf_le_liminf (Eventually.of_forall fun n =>
    measure_mono hsub)))

end Rhone.MarkovChain
