/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic

/-! # Projective probability limits with finite coordinate spaces -/

@[expose] public section

namespace Rhone.Coalescent
open MeasureTheory Set Filter
open scoped Topology

set_option linter.unusedFintypeInType false in
/-- Source: mathlib4_2026_projective, “projectiveFamilyContent”, “AddContent.measure”,
“IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed”, “IsProjectiveLimit.unique”. -/
theorem finite_projectiveLimit_existsUnique {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (P : ∀ I : Finset ι, Measure (∀ i : I, X i))
    [∀ I, IsProbabilityMeasure (P I)] (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  classical
  let : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have hclosed {s : Set (∀ i, X i)} (hs : s ∈ measurableCylinders X) : IsClosed s := by
    obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders s).mp hs
    have hc : Continuous (I.restrict : (∀ i, X i) → (∀ i : I, X i)) :=
      continuous_pi fun i => continuous_apply (i : ι)
    exact (Set.toFinite S).isClosed.preimage hc
  have hσ : (projectiveFamilyContent hP).IsSigmaSubadditive := by
    apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    intro f hf hU hd
    apply addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
      (projectiveFamilyContent hP) (fun _ _ => projectiveFamilyContent_ne_top hP) ?_ hf hU hd
    intro s hs anti hi
    have hempty : ∃ n, s n = ∅ := by
      by_contra h
      have hne (n : ℕ) : (s n).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (fun hn => h ⟨n, hn⟩)
      have hinter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
        (fun n => anti (Nat.le_succ n)) hne (hclosed (hs 0)).isCompact
        (fun n => hclosed (hs n))
      rw [hi] at hinter
      exact Set.not_nonempty_empty hinter
    obtain ⟨n, hn⟩ := hempty
    have hevent : ∀ᶠ m in atTop, projectiveFamilyContent hP (s m) = 0 := by
      filter_upwards [eventually_ge_atTop n] with m hm
      have hm0 : s m = ∅ := Set.eq_empty_of_subset_empty (hn ▸ anti hm)
      simp only [hm0, addContent_empty]
    exact (Filter.tendsto_congr' hevent).mpr tendsto_const_nhds
  let μ : Measure (∀ i, X i) :=
    (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
      generateFrom_measurableCylinders.ge hσ
  have hμ : IsProjectiveLimit μ P := by
    intro I
    ext S hS
    have hm : Measurable (I.restrict : (∀ i, X i) → (∀ i : I, X i)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι)
    rw [Measure.map_apply hm hS]
    exact (AddContent.measure_eq (projectiveFamilyContent hP)
      isSetSemiring_measurableCylinders generateFrom_measurableCylinders.symm hσ
      (cylinder_mem_measurableCylinders I S hS)).trans
      (projectiveFamilyContent_cylinder hP hS)
  exact ⟨μ, ⟨hμ.isProbabilityMeasure, hμ⟩, fun ν hν => hν.2.unique hμ⟩

end Rhone.Coalescent
