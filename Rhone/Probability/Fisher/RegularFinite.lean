/-
Provenance:
  source: https://github.com/abenenson/fisher-information
  commit: 8de630ab33b11f292f224cf5f58d5081f52812d5
  path: FisherInformation/RegularFinite.lean
  license: Apache-2.0
  authors: Adam Benenson
  bib: benenson_fisher_8de630ab33b1
  declarations: Rhone.Probability.Fisher.RegularDensityModelFinite
    <- FisherInformation.RegularDensityModelFinite;
    Rhone.Probability.Fisher.RegularDensityModelFinite.ne_zero
    <- FisherInformation.RegularDensityModelFinite.ne_zero;
    Rhone.Probability.Fisher.RegularDensityModelFinite.line_ne_zero
    <- FisherInformation.RegularDensityModelFinite.line_ne_zero
  changes: Module system, imports and namespaces adapted; statements retained.

Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.KLFinite

/-! # `Rhone.Probability.Fisher.RegularFinite` -/

@[expose] public section

open scoped BigOperators

namespace Rhone.Probability.Fisher
universe uΘ uα

variable {Θ : Type uΘ} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {α : Type uα} [Fintype α]

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.RegularDensityModelFinite”. -/
structure RegularDensityModelFinite (Θ : Type uΘ) [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (α : Type uα) [Fintype α] : Type (max uΘ uα) where
  p : Θ → α → ℝ
  pos : ∀ θ x, 0 < p θ x
  sum_eq_one : ∀ θ, (∑ x : α, p θ x) = 1
  line_diff : ∀ θ v x, Differentiable ℝ (fun t : ℝ ↦ p (θ + t • v) x)
  line_diff_deriv :
    ∀ θ v x,
      Differentiable ℝ
        (fun t : ℝ ↦ deriv (fun u : ℝ ↦ p (θ + u • v) x) t)

namespace RegularDensityModelFinite

variable (M : RegularDensityModelFinite Θ α)

/-- Source: benenson_fisher_8de630ab33b1, “FisherInformation.RegularDensityModelFinite.ne_zero”. -/
lemma ne_zero (θ : Θ) (x : α) : M.p θ x ≠ 0 :=
  ne_of_gt (M.pos θ x)

/--
Source: benenson_fisher_8de630ab33b1, “FisherInformation.RegularDensityModelFinite.line_ne_zero”. -/
lemma line_ne_zero (θ v : Θ) (t : ℝ) (x : α) : M.p (θ + t • v) x ≠ 0 :=
  ne_of_gt (M.pos (θ + t • v) x)

end RegularDensityModelFinite

end Rhone.Probability.Fisher
