/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshGoodWord
public import Rhone.Coalescent.Xi.SharedClock.MeshRectangularClock

/-! # Good mesh words select the required independent source-specific marks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem infinitePi_map_injective_selection {I J X : Type*} [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (e : J → I)
    (he : Function.Injective e) :
    (Measure.infinitePi μ).map (fun (z : I → X) (j : J) => z (e j)) =
      Measure.infinitePi (fun j => μ (e j)) := by
  have hind : iIndepFun (fun j : J => fun z : I → X => z (e j)) (Measure.infinitePi μ) :=
    (iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)).precomp he
  rw [hind.map_fun_eq_infinitePi_map (fun j => measurable_pi_apply (e j))]
  congr 1
  funext j
  exact Measure.infinitePi_map_eval _ (e j)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def poissonGoodWordSourceIndex {I : Type*} [DecidableEq I] {k : ℕ}
    (w : Fin k → Option I) (j : {j // (w j).isSome}) : I × ℕ :=
  let i := (w j).get j.property
  (i, ∑ a ∈ range j.val.val, if h : a < k then if w ⟨a, h⟩ = some i then 1 else 0 else 0)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWordSourceIndex_injective {I : Type*} [DecidableEq I] {k : ℕ}
    (w : Fin k → Option I) : Function.Injective (poissonGoodWordSourceIndex w) := by
  have hstrict (a b : {j // (w j).isSome}) (h : a.val < b.val)
      (he : (w a).get a.property = (w b).get b.property) :
      (poissonGoodWordSourceIndex w a).2 < (poissonGoodWordSourceIndex w b).2 := by
    let i := (w a).get a.property
    let f (j : ℕ) := if h : j < k then if w ⟨j, h⟩ = some i then 1 else 0 else 0
    have ha : f a.val.val = 1 := by simp [f, i, a.val.isLt]
    have hsub : range (a.val.val + 1) ⊆ range b.val.val :=
      range_mono (Nat.succ_le_of_lt h)
    have hs : ∑ j ∈ range (a.val.val + 1), f j ≤ ∑ j ∈ range b.val.val, f j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_range_succ, ha] at hs
    rw [poissonGoodWordSourceIndex, poissonGoodWordSourceIndex, ← he]
    exact Nat.lt_of_succ_le hs
  intro a b h
  apply Subtype.ext
  by_contra hn
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact (ne_of_lt (hstrict a b hl hf)) hs
  · exact (ne_of_lt (hstrict b a hl hf.symm)) hs.symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWord_map_sourceSpecific_marks {I X : Type*} [DecidableEq I]
    [MeasurableSpace X] {k : ℕ} (w : Fin k → Option I)
    (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi (fun i => Measure.infinitePi fun _ : ℕ => μ i)).map
      (fun (z : I → ℕ → X) (j : {j // (w j).isSome}) =>
        z (poissonGoodWordSourceIndex w j).1 (poissonGoodWordSourceIndex w j).2) =
      Measure.infinitePi (fun j : {j // (w j).isSome} => μ ((w j).get j.property)) := by
  let c := MeasurableEquiv.curry I ℕ X
  let p (e : I × ℕ) := μ e.1
  have hc : (Measure.infinitePi p).map c =
      Measure.infinitePi (fun i => Measure.infinitePi fun _ : ℕ => μ i) :=
    Measure.infinitePi_map_curry (fun i _ => μ i)
  let f (z : I → ℕ → X) (j : {j // (w j).isSome}) :=
    z (poissonGoodWordSourceIndex w j).1 (poissonGoodWordSourceIndex w j).2
  have hf : Measurable f := Measurable.of_eval fun j =>
    (measurable_pi_apply (poissonGoodWordSourceIndex w j).2).comp
      (measurable_pi_apply (poissonGoodWordSourceIndex w j).1)
  change (Measure.infinitePi (fun i => Measure.infinitePi fun _ : ℕ => μ i)).map f = _
  rw [← hc, Measure.map_map hf c.measurable]
  exact infinitePi_map_injective_selection p (poissonGoodWordSourceIndex w)
    (poissonGoodWordSourceIndex_injective w)

end Rhone.Coalescent.ExchangeablePartition
