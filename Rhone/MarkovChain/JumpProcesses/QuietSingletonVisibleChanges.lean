/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietExcursionTwoChange
public import Rhone.MarkovChain.JumpProcesses.RareTransitionSpacing

/-! # All visible changes start from quiet on paths without flagged excursions -/

@[expose] public section

namespace Rhone.MarkovChain.FinChain

def quietVisibleChange {S T O : Type*} (f : S → T) (q : T) (obs : S → O) (x y : S) : Prop :=
  f x = q ∧ obs x ≠ obs y

theorem quiet_return_of_no_badSingletonExcursion {S T O : Type*}
    (f : S → T) (q a : T) (obs : S → O) (w : ℕ → S) (m : ℕ)
    (hstart : f (w 0) = q)
    (hgood : ∀ j < m, (fun s => w (j + s)) ∉ badSingletonExcursion f q a obs) :
    ∀ i ≤ m, f (w i) ≠ q → f (w (i + 1)) = q ∧ obs (w i) = obs (w (i + 1)) := by
  intro i
  induction i with
  | zero => exact fun _ h => (h hstart).elim
  | succ i ih =>
    intro hi hne
    have hi' : i < m := Nat.lt_of_succ_le hi
    by_cases hq : f (w i) = q
    · have hn := hgood i hi'
      change ¬ (f (w i) = q ∧ f (w (i + 1)) ≠ q ∧
        (¬ (f (w (i + 1)) = a ∧ f (w (i + 2)) = q) ∨
          (f (w (i + 2)) = q ∧ obs (w (i + 1)) ≠ obs (w (i + 2))))) at hn
      have hsingle : f (w (i + 2)) = q := by
        by_contra hcount
        exact hn ⟨hq, hne, Or.inl fun h => hcount h.2⟩
      exact ⟨hsingle, not_not.mp fun heq => hn ⟨hq, hne, Or.inr ⟨hsingle, heq⟩⟩⟩
    · exact (hne (ih hi'.le hq).1).elim

theorem quietVisibleChange_of_no_badSingletonExcursion {S T O : Type*}
    (f : S → T) (q a : T) (obs : S → O) (w : ℕ → S) (m : ℕ)
    (hstart : f (w 0) = q)
    (hgood : ∀ j < m, (fun s => w (j + s)) ∉ badSingletonExcursion f q a obs)
    {i : ℕ} (hi : i ≤ m) (hne : obs (w i) ≠ obs (w (i + 1))) :
    quietVisibleChange f q obs (w i) (w (i + 1)) := by
  exact ⟨not_not.mp fun h =>
    hne ((quiet_return_of_no_badSingletonExcursion f q a obs w m hstart hgood i hi h).2), hne⟩

end Rhone.MarkovChain.FinChain
