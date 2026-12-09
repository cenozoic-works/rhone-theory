/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/Martingale/Reverse.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Probability.revCEFinite_martingale <- Exchangeability.Probability.revCEFinite_martingale, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Reverse.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.revCEFinite <- Exchangeability.Probability.revCEFinite, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Reverse.lean]
    Rhone.Coalescent.External.Exchangeability.Probability.revFiltration <- Exchangeability.Probability.revFiltration [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Reverse.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/Martingale/Reverse.lean”.
-/
module
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Tactic
/-! # Imported exchangeability: Probability / Martingale / Reverse -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.Filter _root_.MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
open scoped _root_.MeasureTheory ProbabilityTheory Topology
open _root_.MeasureTheory _root_.Filter _root_.Set Function
namespace Exchangeability.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {𝔽 : ℕ → MeasurableSpace Ω}
def revFiltration (𝔽 : ℕ → MeasurableSpace Ω) (h_antitone : Antitone 𝔽)
    (h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω))
    (N : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq := fun n => 𝔽 (N - n)
  mono' := by
    intro i j hij
    have : N - j ≤ N - i := tsub_le_tsub_left hij N
    exact h_antitone this
  le' := fun _ => h_le _
noncomputable def revCEFinite (f : Ω → ℝ) (𝔽 : ℕ → MeasurableSpace Ω) (N n : ℕ) : Ω → ℝ :=
  μ[f | 𝔽 (N - n)]
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/Martingale/Reverse.lean:
revCEFinite_martingale”. -/
lemma revCEFinite_martingale
    [IsProbabilityMeasure μ]
    (h_antitone : Antitone 𝔽) (h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω))
    (f : Ω → ℝ) (_hf : Integrable f μ) (N : ℕ) :
    Martingale (fun n => revCEFinite (μ := μ) f 𝔽 N n) (revFiltration 𝔽 h_antitone h_le N) μ := by
  constructor
  · intro n
    exact stronglyMeasurable_condExp
  · intro i j hij
    simp only [revCEFinite, revFiltration]
    exact condExp_condExp_of_le (h_antitone (tsub_le_tsub_left hij N)) (h_le (N - j))
end Exchangeability.Probability
end
end Rhone.Coalescent.External
