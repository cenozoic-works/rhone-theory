/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.VectorChainLimit
public import Rhone.MarkovChain.RecombinationCensusClock

/-! # A bounded path observable for the recombining Wright–Fisher census clock -/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion

open Filter MeasureTheory Topology MarkovChain MarkovChain.WFAllocationLD Probability
open scoped NNReal BoundedContinuousFunction

def recombinationFocalScore (w : C(ℝ≥0, Fin 4 → ℝ)) : ℝ :=
  let p := w 1 0 + w 1 1
  p * (1 - p)

def recombinationFocalPathTest : C(ℝ≥0, Fin 4 → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun w => clampUnit (recombinationFocalScore w), by
      apply continuous_clampUnit.comp
      unfold recombinationFocalScore
      fun_prop⟩ 1
    (fun w v => by
      have hw := clampUnit_mem (recombinationFocalScore w)
      have hv := clampUnit_mem (recombinationFocalScore v)
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      constructor <;> linarith [hw.1, hw.2, hv.1, hv.2])

/-- Source: durrett2008, sec. 8.2, Thm. 8.6, pp. 322–323. -/
theorem recombinationFocalPathTest_integral (M : ℕ) (hM : 0 < M)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (a : AlleleCounts M 4) (steps : ℕ) :
    (∫ ω, recombinationFocalPathTest (vecPath (steps : ℝ)
        (fun m i => (((ω m).val i : ℕ) : ℝ) / M))
        ∂((ldWFChain M hM r 0 hr hr' le_rfl (by norm_num)).pathLaw a)) =
      (1 - 1/(M : ℝ))^steps * ldMarginalH (countGametes M a) := by
  let C := ldWFChain M hM r 0 hr hr' le_rfl (by norm_num)
  calc
    _ = ∫ ω, ldMarginalH (countGametes M (ω steps)) ∂C.pathLaw a := by
      apply integral_congr_ae
      filter_upwards with ω
      change clampUnit (recombinationFocalScore _) = _
      have heval (i : Fin 4) :
          vecPath (steps : ℝ) (fun m j => (((ω m).val j : ℕ) : ℝ)/M) 1 i =
            (((ω steps).val i : ℕ) : ℝ)/M := by
        simp only [vecPath_apply, NNReal.coe_one, mul_one, vint, interpolate_natCast]
      unfold recombinationFocalScore
      simp only [heval]
      change clampUnit (ldMarginalH (countGametes M (ω steps))) = _
      apply clampUnit_of_mem
      constructor
      · exact count_marginal_heterozygosity_nonneg M hM _
      · unfold ldMarginalH
        nlinarith [sq_nonneg ((countGametes M (ω steps)).pA - 1/2)]
    _ = C.expectN steps (fun b => ldMarginalH (countGametes M b)) a :=
      C.integral_eval steps (fun b => ldMarginalH (countGametes M b)) a
    _ = _ := recombining_focal_expectN M hM r hr hr' steps a

/-- Source: durrett2008, sec. 8.2, Thm. 8.6, pp. 322–323. -/
theorem recombinationFocalPathTest_limit (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (hdiv : Tendsto M atTop atTop) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (a : ∀ n, AlleleCounts (M n) 4) {H₀ : ℝ}
    (hstart : Tendsto (fun n => ldMarginalH (countGametes (M n) (a n))) atTop (𝓝 H₀)) (k : ℕ) :
    Tendsto (fun n => ∫ ω, recombinationFocalPathTest (vecPath ((M n * k : ℕ) : ℝ)
      (fun m i => (((ω m).val i : ℕ) : ℝ) / (M n : ℝ)))
      ∂((ldWFChain (M n) (hM n) (r n) 0 (hr n) (hr' n) le_rfl (by norm_num)).pathLaw (a n)))
      atTop (𝓝 (Real.exp (-1)^k * H₀)) := by
  simpa only [recombinationFocalPathTest_integral, recombining_focal_expectN] using
    recombining_focal_clock_multiple M hM hdiv r hr hr' a hstart k

end Rhone.Diffusion
