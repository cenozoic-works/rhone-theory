/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordEndpoints
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordProduct

/-! # Realize every positive prefix of a fixed excursion with finite parent labels -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Rhone.Coalescent TwoTypeCapture TwoTypeLineageState

variable {m b N : ℕ} (j : Fin (m + 1) → Fin (N + 1))

def countAt : ℕ → Fin (N + 1)
  | 0 => 0
  | t + 1 => if ht : t < m + 1 then j ⟨t, ht⟩ else 0

abbrev PositiveRows (b : ℕ) :=
  ∀ t : Fin (m + 1), Fin b → Draw (N - (j t).val) (j t).val × Draw (N - (j t).val) (j t).val

noncomputable def retainedPrefix (hb : b ≤ N) (rows : PositiveRows j b) :
    (t : ℕ) → Fin b → ParentId (countAt j t)
  | 0 => initialRetained hb
  | t + 1 => if ht : t < m + 1 then
      cast (by rw [countAt, dite_eq_left ht])
        (retainedAdvance (countAt j t) (j ⟨t, ht⟩)
          (retainedPrefix hb rows t) (rows ⟨t, ht⟩))
    else cast (by rw [countAt, dite_eq_right ht]) (initialRetained hb)

theorem retainedPrefix_agree (hb : b ≤ N) {r s : PositiveRows j b} (t : ℕ)
    (h : ∀ i, i.val < t → r i = s i) :
    retainedPrefix j hb r t = retainedPrefix j hb s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [retainedPrefix, retainedPrefix]
    by_cases ht : t < m + 1
    · rw [dite_eq_left ht, dite_eq_left ht,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h _ (Nat.lt_succ_self _)]
    · rw [dite_eq_right ht, dite_eq_right ht]

def parentToNat {k : Fin (N + 1)} (p : ParentId k) : Parent :=
  p.map Fin.val Fin.val

theorem parentToNat_injective (k : Fin (N + 1)) :
    Function.Injective (parentToNat (k := k)) := by
  intro a c h
  cases a <;> cases c <;> simp_all [parentToNat, Fin.ext_iff]

theorem representative_parentToNat {k : Fin (N + 1)} (u : Fin b → ParentId k) (i : Fin b) :
    representative (parentToNat ∘ u) i = representative u i := by
  unfold representative
  congr 1
  funext x
  exact propext ((parentToNat_injective k).eq_iff)

theorem high_parentToNat {k : Fin (N + 1)} (p : ParentId k) :
    high (parentToNat p) = p.isRight := by
  cases p <;> rfl

theorem parentToNat_chooseRowParent {k : Fin (N + 1)}
    (d : Draw (N - k.val) k.val × Draw (N - k.val) k.val) (b : Bool) :
    parentToNat (chooseRowParent d b) = if b then parentOfDraw d.2 else parentOfDraw d.1 := by
  cases b <;> simp [chooseRowParent, parentToNat, finiteParentOfDraw, parentOfDraw] <;>
    split <;> rfl

theorem parentToNat_cast {k k' : Fin (N + 1)} (hk : k = k')
    (u : Fin b → ParentId k) (i : Fin b) :
    parentToNat ((cast (congrArg (fun z => Fin b → ParentId z) hk) u) i) = parentToNat (u i) := by
  subst k'
  rfl

theorem retainedPrefix_forget (hb : b ≤ N)
    (ω : Fin b → ExcursionColumn (fun t => N - (j t).val) (fun t => (j t).val) N)
    (t : ℕ) (ht : t ≤ m + 1) :
    parentToNat ∘ retainedPrefix j hb (transposeExcursion ω).1 t =
      assignment (lowTable ω) (highTable ω) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < m + 1 := ht
    funext i
    rw [assignment]
    have hcounts : countAt j (t + 1) = j ⟨t, hlt⟩ := by simp [countAt, hlt]
    have hre : parentToNat (retainedPrefix j hb (transposeExcursion ω).1 (t + 1) i) =
        parentToNat (retainedAdvance (countAt j t) (j ⟨t, hlt⟩)
          (retainedPrefix j hb (transposeExcursion ω).1 t)
          ((transposeExcursion ω).1 ⟨t, hlt⟩) i) := by
      rw [retainedPrefix, dite_eq_left hlt]
      exact parentToNat_cast hcounts.symm _ _
    change parentToNat (retainedPrefix j hb (transposeExcursion ω).1 (t + 1) i) = _
    rw [hre, retainedAdvance, parentToNat_chooseRowParent]
    rw [← ih (Nat.le_of_lt ht), advance, representative_parentToNat]
    simp only [Function.comp_apply, high_parentToNat, transposeExcursion, lowTable, highTable,
      dite_eq_left hlt]
    rfl

end Rhone.MarkovChain.TwoTypeAugmented
