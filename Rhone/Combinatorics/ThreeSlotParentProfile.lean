/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Fin.Basic
import Lean.Elab.Tactic.Grind

/-! # The sample support of a three-slot Cannings parent profile -/

@[expose] public section
namespace Rhone.Combinatorics.ThreeSlotParentProfile
universe u

/-- Exactly two parental labels occur in the three slots of a (2,1,0) brood. -/
def twoParents {α : Type u} (a b c : α) : Prop :=
  (a = b ∧ b ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ a ≠ b)

/-- No assignment of five children has exactly two parental labels on every
triple. This conclusion holds for any parental label space. -/
theorem no_five_parent_map {α : Type u} (f : Fin 5 → α) :
    ¬ ∀ i j k : Fin 5, i < j → j < k → twoParents (f i) (f j) (f k) := by
  intro h
  have h012 := h 0 1 2 (by decide) (by decide)
  have h013 := h 0 1 3 (by decide) (by decide)
  have h014 := h 0 1 4 (by decide) (by decide)
  have h023 := h 0 2 3 (by decide) (by decide)
  have h024 := h 0 2 4 (by decide) (by decide)
  have h034 := h 0 3 4 (by decide) (by decide)
  have h123 := h 1 2 3 (by decide) (by decide)
  have h124 := h 1 2 4 (by decide) (by decide)
  have h134 := h 1 3 4 (by decide) (by decide)
  have h234 := h 2 3 4 (by decide) (by decide)
  clear h
  grind [twoParents]

/-- Four children can satisfy every triple support constraint: two receive
each of two parental labels. -/
theorem four_parent_map_exists :
    ∃ f : Fin 4 → Bool,
      ∀ i j k : Fin 4, i < j → j < k → twoParents (f i) (f j) (f k) := by
  refine ⟨fun i => decide (i.val < 2), ?_⟩
  unfold twoParents
  decide

end Rhone.Combinatorics.ThreeSlotParentProfile
