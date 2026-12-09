/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.SharedClock.MeshChronology
public import Rhone.Coalescent.Xi.SharedClock.MeshClockLabels

/-! # The merged tagged driver reads the same good mesh word -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory
open scoped NNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiMeshPaintingCellToActive {n k : ℕ} (w : Fin k → Option (xiSharedClockPrefix n))
    (j : {i // xiMeshWordSources w i = some none}) : {i // (w i).isSome} :=
  ⟨j.val, by
    cases hw : w j.val with
    | some i => exact rfl
    | none => exact (by simpa [xiMeshWordSources, hw] using j.property : False).elim⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiMeshPaintingCellToActive_injective {n k : ℕ}
    (w : Fin k → Option (xiSharedClockPrefix n)) :
    Function.Injective (xiMeshPaintingCellToActive w) := by
  intro i j h
  exact Subtype.ext (congrArg (fun a : {i // (w i).isSome} => a.val) h)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiMergedMeshColourWord {n k : ℕ} (w : Fin k → Option (xiSharedClockPrefix n))
    (z : ℕ → xiSharedClockPrefix n × (ℕ → ℕ)) : Fin k → ℕ → ℕ :=
  xiMeshColourWord (xiMeshWordSources w)
    (fun i => (z (poissonGoodWordTickIndex w (xiMeshPaintingCellToActive w i))).2)

private theorem meshPrevious_nat_le {k : ℕ} (c : Fin k → ℕ) (hc : Monotone c) (j : Fin k) :
    meshPrevious c j ≤ c j := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    refine Fin.cases (Nat.zero_le _) (fun i => ?_) j
    change (Fin.cons 0 c : Fin (k + 2) → ℕ) i.succ.castSucc ≤ c i.succ
    rw [← Fin.succ_castSucc, Fin.cons_succ]
    exact hc (Fin.castSucc_le_succ i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiMergedGraphicalPrefix_mesh_word {n k : ℕ}
    (w : Fin k → Option (xiSharedClockPrefix n))
    (c : Fin k → ℕ) (hc : Monotone c) (z : ℕ → xiSharedClockPrefix n × (ℕ → ℕ))
    (hcount : poissonCountDelta c = poissonGoodWordTickCounts w)
    (htags : ∀ j : {j // (w j).isSome},
      (z (poissonGoodWordTickIndex w j)).1 = (w j).get j.property)
    (j : Fin k) :
    xiGenerationPrefix n (fun j => xiRenderVisibleClock (z j)) (c j) =
      xiMeshReadPrefix n (xiMergedMeshColourWord w z) j := by
  let v := xiMergedMeshColourWord w z
  let F := fun j => xiGenerationPrefix n (fun j => xiRenderVisibleClock (z j)) j
  have hstep (i : Fin k) :
      F (c i) = xiLeastCoagulate (F (meshPrevious c i)) (v i) := by
    have hd : c i - meshPrevious c i = poissonGoodWordTickCounts w i := congrFun hcount i
    have hl := meshPrevious_nat_le c hc i
    cases hi : w i with
    | none =>
      have hci : c i = meshPrevious c i := by simp [poissonGoodWordTickCounts, hi] at hd; omega
      rw [hci]
      simpa [v, xiMergedMeshColourWord, xiMeshColourWord, xiMeshWordSources, hi] using
        (xiLeastCoagulate_zero (F (meshPrevious c i))).symm
    | some a =>
      have hci : c i = meshPrevious c i + 1 := by
        simp [poissonGoodWordTickCounts, hi] at hd
        omega
      have he : poissonGoodWordTickIndex w i = meshPrevious c i := by
        unfold poissonGoodWordTickIndex
        rw [← hcount]
        exact sum_poissonCountDelta_before c hc i
      have htag := htags (⟨i, by simp [hi]⟩ : {j // (w j).isSome})
      change (z (poissonGoodWordTickIndex w i)).1 = (w i).get _ at htag
      simp only [hi, Option.get_some] at htag
      rw [hci]
      change xiLeastCoagulate (F (meshPrevious c i))
        (xiRenderVisibleClock (z (meshPrevious c i))) = _
      rw [← he]
      congr 1
      unfold xiRenderVisibleClock
      rw [htag]
      cases ha : a.val with
      | none =>
        simp [v, xiMergedMeshColourWord, xiMeshColourWord, xiMeshWordSources,
          xiMeshPaintingCellToActive, hi, ha]
      | some p =>
        obtain ⟨a, b⟩ := p
        simp [v, xiMergedMeshColourWord, xiMeshColourWord, xiMeshWordSources, hi, ha]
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
