/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Probability/Martingale/Convergence.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Probability.condExp_tendsto_iInf <- Exchangeability.Probability.condExp_tendsto_iInf [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Probability/Martingale/Convergence.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Probability/Martingale/Convergence.lean”. https://github.com/cameronfreer/exchangeability/tree/e0532e59ceff23edab44dda9ab0655debbc9cc22
-/
module
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Tactic
public import Rhone.External.Exchangeability.Probability.Martingale.Crossings
/-! # Imported exchangeability: Probability / Martingale / Convergence -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.Filter _root_.MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
open scoped _root_.MeasureTheory ProbabilityTheory Topology
open _root_.MeasureTheory _root_.Filter _root_.Set Function
namespace Exchangeability.Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Source: freer2026_exchangeability_martingale,
“Exchangeability/Probability/Martingale/Convergence.lean: condExp_tendsto_iInf”. -/
theorem condExp_tendsto_iInf
    [IsProbabilityMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽)
    (h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω))
    (f : Ω → ℝ) (h_f_int : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => μ[f | 𝔽 n] ω)
      atTop
      (𝓝 (μ[f | ⨅ n, 𝔽 n] ω)) :=
  ae_limit_is_condexp_iInf h_filtration h_le f h_f_int
end Exchangeability.Probability
end
end Rhone.Coalescent.External
