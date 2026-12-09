/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite laws and the divergence quantities

Source: tsybakov2009, ch. 2. -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {α : Type*} [Fintype α]

def AbsCont (q p : FiniteLaw α) : Prop := ∀ x, p.mass x = 0 → q.mass x = 0

noncomputable def kl (q p : FiniteLaw α) : ℝ :=
  ∑ x, q.mass x * Real.log (q.mass x / p.mass x)

noncomputable def tv (q p : FiniteLaw α) : ℝ :=
  (1 / 2) * ∑ x, |q.mass x - p.mass x|

noncomputable def bc (q p : FiniteLaw α) : ℝ :=
  ∑ x, Real.sqrt (q.mass x * p.mass x)

theorem finiteLaw_ext {q r : FiniteLaw α} (h : ∀ x, q.mass x = r.mass x) : q = r := by
  cases q with
  | mk qf qnn qsum =>
    cases r with
    | mk rf rnn rsum =>
      have hfun : qf = rf := funext h
      subst hfun
      rfl

end Rhone.Probability.FiniteDivergence
