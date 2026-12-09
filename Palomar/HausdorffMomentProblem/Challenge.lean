/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The Hausdorff moment theorem and exponential-moment uniqueness -/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Analysis.HausdorffMoment

open MeasureTheory Set
open scoped fwdDiff

theorem eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) : μ = ν := by
  sorry

/-- Source: hausdorff1921, Thm III, pp. 98–102. -/
theorem hausdorff_moment_existsUnique (m : ℕ → ℝ)
    (hm : ∀ j n : ℕ, 0 ≤ (-1 : ℝ) ^ j * (Δ_[1]^[j] m) n) :
    ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, m n = ∫ x, x ^ n ∂μ := by
  sorry

end Rhone.Analysis.HausdorffMoment

namespace Rhone.Analysis.ExpNegMoment

open scoped ENNReal

noncomputable def expNeg (t : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (-(t : EReal))

end Rhone.Analysis.ExpNegMoment

namespace Rhone.Probability.ExpNegMoment

open MeasureTheory Set Rhone.Analysis.ExpNegMoment
open scoped ENNReal

theorem eq_of_lintegral_expNeg_pow_eq {μ ν : Measure (ℝ≥0∞ × ℝ≥0∞)} [IsFiniteMeasure μ]
    (h : ∀ m n : ℕ, ∫⁻ p, Analysis.ExpNegMoment.expNeg p.1 ^ m * Analysis.ExpNegMoment.expNeg p.2 ^
        n ∂μ =
      ∫⁻ p, Analysis.ExpNegMoment.expNeg p.1 ^ m * Analysis.ExpNegMoment.expNeg p.2 ^ n ∂ν) : μ =
          ν := by
  sorry

end Rhone.Probability.ExpNegMoment
