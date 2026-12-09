/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.ClockIncrements

/-! # Paint-row selection on fixed mesh words -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem iidStream_map_injective_selection {J β : Type*} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] (e : J → ℕ) (he : Function.Injective e) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (z : ℕ → β) (i : J) => z (e i)) =
      Measure.infinitePi (fun _ : J => μ) := by
  have hind : iIndepFun (fun i : J => fun z : ℕ → β => z (e i))
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id)
      (fun _ => measurable_id)).precomp he
  rw [hind.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (e i))]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval _ (e i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
abbrev XiCellMark := Option XiSharedClockIndex

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiPaintRowsBefore {k : ℕ} (w : Fin k → XiCellMark) (i : Fin k) : ℕ :=
  ∑ j ∈ range i.val, if h : j < k then if w ⟨j, h⟩ = some none then 1 else 0 else 0

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiPaintRowsBefore_injective {k : ℕ} (w : Fin k → XiCellMark) :
    Function.Injective (fun i : {i : Fin k // w i = some none} => xiPaintRowsBefore w i) := by
  have hmono : StrictMono (fun i : {i : Fin k // w i = some none} => xiPaintRowsBefore w i) := by
    intro i j hij
    let f (a : ℕ) := if h : a < k then if w ⟨a, h⟩ = some none then 1 else 0 else 0
    have hi : f i.val.val = 1 := by simp [f, i.val.isLt, i.property]
    have hsub : range (i.val.val + 1) ⊆ range j.val.val :=
      range_mono (Nat.succ_le_of_lt hij)
    have hs : ∑ a ∈ range (i.val.val + 1), f a ≤ ∑ a ∈ range j.val.val, f a :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => Nat.zero_le _)
    rw [sum_range_succ, hi] at hs
    exact Nat.lt_of_succ_le hs
  exact hmono.injective

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiMeshColourWord {k : ℕ} (w : Fin k → XiCellMark)
    (z : {i : Fin k // w i = some none} → ℕ → ℕ) (i : Fin k) : ℕ → ℕ :=
  if h : w i = some none then z ⟨i, h⟩ else
    match w i with
    | some (some (a, b)) => xiBinaryColour a b
    | _ => fun _ => 0

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiMeshColourWord {k : ℕ} (w : Fin k → XiCellMark) :
    Measurable (xiMeshColourWord w) := by
  refine Measurable.of_eval fun i => ?_
  classical
  by_cases h : w i = some none
  · simpa only [xiMeshColourWord, dite_eq_left h] using
      (measurable_pi_apply (⟨i, h⟩ : {i : Fin k // w i = some none}))
  · simpa only [xiMeshColourWord, dite_eq_right h] using measurable_const

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiMeshColourWord_map_paintRows {k : ℕ} (w : Fin k → XiCellMark)
    (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun z => xiMeshColourWord w (fun i => z (xiPaintRowsBefore w i))) =
      (Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun z => xiMeshColourWord w (fun i => z i.val.val)) := by
  let J := {i : Fin k // w i = some none}
  let f (z : ℕ → ℕ → ℕ) (i : J) := z (xiPaintRowsBefore w i)
  let g (z : ℕ → ℕ → ℕ) (i : J) := z i.val.val
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (xiPaintRowsBefore w i)
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply i.val.val
  have hi : Function.Injective (fun i : J => i.val.val) :=
    Fin.val_injective.comp Subtype.val_injective
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (xiMeshColourWord w ∘ f) =
    (Measure.infinitePi (fun _ : ℕ => μ)).map (xiMeshColourWord w ∘ g)
  rw [← Measure.map_map (measurable_xiMeshColourWord w) hf,
    ← Measure.map_map (measurable_xiMeshColourWord w) hg,
    show (Measure.infinitePi (fun _ : ℕ => μ)).map f = _ from
      iidStream_map_injective_selection μ _ (xiPaintRowsBefore_injective w),
    show (Measure.infinitePi (fun _ : ℕ => μ)).map g = _ from
      iidStream_map_injective_selection μ _ hi]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem map_prod_of_section_maps_eq {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) [SFinite β] [SFinite γ]
    {f : A × B → D} {g : A × C → D} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a, β.map (f ∘ Prod.mk a) = γ.map (g ∘ Prod.mk a)) :
    (α.prod β).map f = (α.prod γ).map g := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA,
    Measure.prod_apply (hf hA), Measure.prod_apply (hg hA)]
  apply lintegral_congr
  intro a
  have h' := congrArg (fun μ : Measure D => μ A) (h a)
  rw [Measure.map_apply (hf.comp measurable_prodMk_left) hA,
    Measure.map_apply (hg.comp measurable_prodMk_left) hA] at h'
  exact h'

end Rhone.Coalescent.ExchangeablePartition
