/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshGoodColours

/-! # Refining mesh-law comparison to matched good-word restrictions -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem abs_map_real_sub_le_of_matching_good_restrictions
    {A B D W : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    [Finite W] (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : A → D} {g : B → D} (hf : Measurable f) (hg : Measurable g)
    (L : W → Set A) (R : W → Set B) (hLm : ∀ w, MeasurableSet (L w))
    (hRm : ∀ w, MeasurableSet (R w))
    (hL : Pairwise fun i j => Disjoint (L i) (L j))
    (hR : Pairwise fun i j => Disjoint (R i) (R j))
    (hmatch : ∀ w, (μ.restrict (L w)).map f = (ν.restrict (R w)).map g)
    {S : Set D} (hS : MeasurableSet S) :
    |(μ.map f).real S - (ν.map g).real S| ≤ μ.real (⋃ w, L w)ᶜ + ν.real (⋃ w, R w)ᶜ := by
  let _ := Fintype.ofFinite W
  let E := f ⁻¹' S
  let F := g ⁻¹' S
  let A' := ⋃ w, L w
  let B' := ⋃ w, R w
  have hE : MeasurableSet E := hf hS
  have hF : MeasurableSet F := hg hS
  have hA' : MeasurableSet A' := MeasurableSet.iUnion hLm
  have hB' : MeasurableSet B' := MeasurableSet.iUnion hRm
  have hEq (w : W) : μ.real (E ∩ L w) = ν.real (F ∩ R w) := by
    have h := congrArg (fun ρ => ρ.real S) (hmatch w)
    rwa [map_measureReal_apply hf hS, map_measureReal_apply hg hS,
      measureReal_def, Measure.restrict_apply hE, measureReal_def, Measure.restrict_apply hF] at h
  have hsum : μ.real (E ∩ A') = ν.real (F ∩ B') := by
    have hleft : E ∩ A' = ⋃ w, E ∩ L w := by ext x; simp [A']
    have hright : F ∩ B' = ⋃ w, F ∩ R w := by ext x; simp [B']
    have hDel : Pairwise (fun i j => Disjoint (E ∩ L i) (E ∩ L j)) :=
      fun i j hij => (hL hij).mono inter_subset_right inter_subset_right
    have hDer : Pairwise (fun i j => Disjoint (F ∩ R i) (F ∩ R j)) :=
      fun i j hij => (hR hij).mono inter_subset_right inter_subset_right
    rw [hleft, hright,
      measureReal_iUnion_fintype hDel (fun w => hE.inter (hLm w)),
      measureReal_iUnion_fintype hDer (fun w => hF.inter (hRm w))]
    exact Finset.sum_congr rfl (fun w _ => hEq w)
  have hμ := measureReal_inter_add_sdiff (μ := μ) (s := E) hA'
  have hν := measureReal_inter_add_sdiff (μ := ν) (s := F) hB'
  rw [map_measureReal_apply hf hS, map_measureReal_apply hg hS]
  change |μ.real E - ν.real F| ≤ μ.real A'ᶜ + ν.real B'ᶜ
  rw [← hμ, ← hν, hsum, add_sub_add_left_eq_sub]
  have hμb : μ.real (E \ A') ≤ μ.real A'ᶜ := measureReal_mono fun _ h => h.2
  have hνb : ν.real (F \ B') ≤ ν.real B'ᶜ := measureReal_mono fun _ h => h.2
  apply abs_le.mpr
  have hu : 0 ≤ μ.real (E \ A') := measureReal_nonneg
  have hv : 0 ≤ ν.real (F \ B') := measureReal_nonneg
  constructor <;> linarith

end Rhone.Coalescent.ExchangeablePartition
