/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Traveling wave solutions of the one-dimensional Fisher–KPP equation -/

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace Rhone.Dynamics.FisherKPPWave

open Filter
open scoped Topology

/-- Source: fisher1937_wave, pp. 355–369; kolmogorov_petrovsky_piskunov1937, pp. 1–25. -/
theorem squared_speed_bound (D s v : ℝ) (hD : 0 < D) (hs : 0 < s)
    (p dp ddp : ℝ → ℝ) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hdp : ∀ x, HasDerivAt dp (ddp x) x)
    (hode : ∀ x, D * ddp x + v * dp x + s * p x * (1 - p x) = 0)
    (htail : ∀ᶠ x in atTop, 0 < p x) (hlim : Tendsto p atTop (𝓝 0)) :
    4 * D * s ≤ v ^ 2 := by
  sorry

end Rhone.Dynamics.FisherKPPWave

namespace Rhone.Dynamics.FisherKppWaveTheory

open Filter Set
open scoped Topology

/-- Source: fisher1937_wave, pp. 355–369. -/
def IsFisherKppPdeSol (D r : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
    deriv (fun s ↦ u x s) t =
      D * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + r * u x t * (1 - u x t)

/-- Source: fisher1937_wave, pp. 355–369. -/
def IsFisherKppWaveOde (D r c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ ξ,
    DifferentiableAt ℝ U ξ ∧
    DifferentiableAt ℝ (deriv U) ξ ∧
    D * deriv (deriv U) ξ + c * deriv U ξ + r * U ξ * (1 - U ξ) = 0

/-- Source: fisher1937_wave, pp. 355–369. -/
def criticalSpeed (D r : ℝ) : ℝ :=
  2 * Real.sqrt (r * D)

/-- Source: ablowitz_zeppetella1979, pp. 835–840. -/
def ablowitzZeppetellaProfile (ξ : ℝ) : ℝ :=
  (1 + Real.exp (ξ / Real.sqrt 6))⁻¹ ^ 2

/-- Source: ablowitz_zeppetella1979, pp. 835–840. -/
def ablowitzZeppetellaWave (x t : ℝ) : ℝ :=
  ablowitzZeppetellaProfile (x - (5 / Real.sqrt 6) * t)

/-- Source: fisher1937_wave, pp. 355–369. Background: etheridge2011, ch. 6. -/
theorem traveling_wave_pde_iff_ode (D r c : ℝ) (U : ℝ → ℝ) :
    IsFisherKppPdeSol D r (fun x t ↦ U (x - c * t)) ↔ IsFisherKppWaveOde D r c U := by
  sorry

/-- Source: fisher1937_wave, pp. 355–369; kolmogorov_petrovsky_piskunov1937, pp. 1–25.
Background: etheridge2011, ch. 6. -/
theorem no_positive_tail_below_critical_speed {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc0 : 0 ≤ c) (hc : c < criticalSpeed D r)
    {U : ℝ → ℝ} (hode : IsFisherKppWaveOde D r c U)
    (htail : ∀ᶠ ξ in atTop, 0 < U ξ) (hlim : Tendsto U atTop (𝓝 0)) :
    False := by
  sorry

/-- Source: ablowitz_zeppetella1979, pp. 835–840. -/
theorem ablowitzZeppetellaWave_pde_solution :
    IsFisherKppPdeSol 1 1 ablowitzZeppetellaWave ∧
    (∀ x t, ablowitzZeppetellaWave x t ∈ Ioo 0 1) ∧
    (∀ t, Tendsto (fun x ↦ ablowitzZeppetellaWave x t) atBot (𝓝 1)) ∧
    (∀ t, Tendsto (fun x ↦ ablowitzZeppetellaWave x t) atTop (𝓝 0)) := by
  sorry

end Rhone.Dynamics.FisherKppWaveTheory

namespace Rhone.Dynamics.FisherKppExistence

open Filter
open scoped Topology

/-- Source: fisher1937_wave, pp. 355–369; kolmogorov_petrovsky_piskunov1937, pp. 1–25.
Background: etheridge2011, ch. 6. -/
theorem exists_fisherKpp_travelingWave {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : 2 * Real.sqrt (D * r) ≤ c) :
    ∃ u : ℝ → ℝ,
      FisherKppWaveTheory.IsFisherKppWaveOde D r c u ∧
      (∀ ξ, 0 < u ξ ∧ u ξ < 1) ∧
      (∀ ξ, deriv u ξ < 0) ∧
      Tendsto u atBot (𝓝 1) ∧
      Tendsto u atTop (𝓝 0) := by
  sorry

/-- Source: fisher1937_wave, pp. 355–369; kolmogorov_petrovsky_piskunov1937, pp. 1–25.
Background: etheridge2011, ch. 6. -/
theorem exists_fisherKpp_pde_travelingWave {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : 2 * Real.sqrt (D * r) ≤ c) :
    ∃ u : ℝ → ℝ,
      FisherKppWaveTheory.IsFisherKppPdeSol D r (fun x t ↦ u (x - c * t)) ∧
      (∀ x t, 0 < u (x - c * t) ∧ u (x - c * t) < 1) ∧
      (∀ t, StrictAnti (fun x ↦ u (x - c * t))) ∧
      (∀ t, Tendsto (fun x ↦ u (x - c * t)) atBot (𝓝 1)) ∧
      (∀ t, Tendsto (fun x ↦ u (x - c * t)) atTop (𝓝 0)) := by
  sorry

end Rhone.Dynamics.FisherKppExistence
