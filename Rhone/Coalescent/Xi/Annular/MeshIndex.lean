/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.MeshInput

/-! # The mark index at an active mesh cell equals its source's preceding count -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonGoodWordSourceIndex_eq_previousCount {I : Type*} [DecidableEq I] {k : ℕ}
    (w : Fin k → Option I) (c : I → Fin k → ℕ) (hc : ∀ i, Monotone (c i))
    (hw : ∀ a i, poissonCountDelta (c i) a = poissonGoodWordCounts w a i)
    (j : {a // (w a).isSome}) :
    (poissonGoodWordSourceIndex w j).2 = meshPrevious (c ((w j).get j.property)) j := by
  let i := (w j).get j.property
  change (∑ a ∈ range j.val.val, if h : a < k then if w ⟨a, h⟩ = some i then 1 else 0 else 0) = _
  rw [← sum_poissonCountDelta_before (c i) (hc i) j]
  apply sum_congr rfl
  intro a _
  split_ifs with h ha
  · have he := hw ⟨a, h⟩ i
    simpa only [poissonGoodWordCounts, ha, ite_true] using he.symm
  · have he := hw ⟨a, h⟩ i
    simpa only [poissonGoodWordCounts, ha, ite_false] using he.symm
  · rfl

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularMeshSourceIndex_eq_clock
    {M n k : ℕ} (u : XiAnnularGraphicalInput) (t : Fin k → ℝ≥0) (ht : Monotone t)
    (w : Fin k → Option (XiAnnularMeshSource M n))
    (hw : xiAnnularMeshArray u t = poissonGoodWordCounts w)
    (h0 : ∀ i : XiAnnularMeshSource M n,
      poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 0 = 0)
    (j : {a // (w a).isSome}) :
    (poissonGoodWordSourceIndex w j).2 =
      poissonClockRightContinuous (xiAnnularMeshSourceInput u ((w j).get j.property)).1
        (meshPrevious t j) := by
  let c (i : XiAnnularMeshSource M n) (a : Fin k) :=
    poissonClockRightContinuous (xiAnnularMeshSourceInput u i).1 (t a)
  have hc (i) : Monotone (c i) := (poissonClockRightContinuous_mono _).comp ht
  have he (a i) : poissonCountDelta (c i) a = poissonGoodWordCounts w a i :=
    congrFun (congrFun hw a) i
  rw [poissonGoodWordSourceIndex_eq_previousCount w c hc he,
    meshPrevious_time_count t _ (h0 ((w j).get j.property))]

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiAnnularMeshColourWord {I : Type*} {k : ℕ} (w : Fin k → Option I)
    (z : {a // (w a).isSome} → ℕ → ℕ) (j : Fin k) : ℕ → ℕ :=
  if h : (w j).isSome then z ⟨j, h⟩ else fun _ => 0

private theorem meshPrevious_count_le {k : ℕ} (c : Fin k → ℕ) (hc : Monotone c) (j : Fin k) :
    meshPrevious c j ≤ c j := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    refine Fin.cases (Nat.zero_le _) (fun i => ?_) j
    change (Fin.cons 0 c : Fin (k + 2) → ℕ) i.succ.castSucc ≤ c i.succ
    rw [← Fin.succ_castSucc, Fin.cons_succ]
    exact hc (Fin.castSucc_le_succ i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiPoissonMergedPrefix_mesh_word {I : Type*} {k : ℕ} (n : ℕ)
    (w : Fin k → Option I) (c : Fin k → ℕ) (hc : Monotone c) (z : ℕ → ℕ → ℕ)
    (hcount : poissonCountDelta c = poissonGoodWordTickCounts w) (j : Fin k) :
    xiGenerationPrefix n z (c j) =
      xiMeshReadPrefix n (xiAnnularMeshColourWord w (fun i => z (poissonGoodWordTickIndex w i)))
        j := by
  let v := xiAnnularMeshColourWord w (fun i => z (poissonGoodWordTickIndex w i))
  let F := fun j => xiGenerationPrefix n z j
  have hstep (i : Fin k) :
      F (c i) = xiLeastCoagulate (F (meshPrevious c i)) (v i) := by
    have hd : c i - meshPrevious c i = poissonGoodWordTickCounts w i := congrFun hcount i
    have hl := meshPrevious_count_le c hc i
    cases hi : w i with
    | none =>
      have hci : c i = meshPrevious c i := by simp [poissonGoodWordTickCounts, hi] at hd; omega
      rw [hci]
      simpa [v, xiAnnularMeshColourWord, hi] using
        (xiLeastCoagulate_zero (F (meshPrevious c i))).symm
    | some a =>
      have hci : c i = meshPrevious c i + 1 := by
        simp [poissonGoodWordTickCounts, hi] at hd
        omega
      have he : poissonGoodWordTickIndex w i = meshPrevious c i := by
        unfold poissonGoodWordTickIndex
        rw [← hcount]
        exact sum_poissonCountDelta_before c hc i
      rw [hci]
      change xiLeastCoagulate (F (meshPrevious c i)) (z (meshPrevious c i)) = _
      rw [← he]
      simp [v, xiAnnularMeshColourWord, hi]
  change F (c j) = xiMeshReadPrefix n v j
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.induction with
    | zero =>
      rw [hstep 0, xiMeshReadPrefix_recur]
      rfl
    | succ j ih =>
      rw [hstep j.succ, xiMeshReadPrefix_recur]
      unfold meshPrevious
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, ih]

end Rhone.Coalescent.ExchangeablePartition
