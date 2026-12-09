/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.ChainDrift
public import Rhone.Diffusion.ChainPathLimit

/-!
# Scalar chain path limits under uniform drift and moment bounds -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain Analysis Probability
open scoped NNReal BoundedContinuousFunction

variable {Sₙ : ℕ → Type*} [∀ n, Fintype (Sₙ n)]
  [∀ n, MeasurableSpace (Sₙ n)] [∀ n, DiscreteMeasurableSpace (Sₙ n)]

theorem isTightMeasureSet_chainPathLaw_of_drift
    (C : ∀ n, FinChain (Sₙ n)) (y : ∀ n, Sₙ n → ℝ)
    (τ : ℕ → ℝ) (x : ∀ n, Sₙ n)
    (hy01 : ∀ n z, y n z ∈ Icc (0 : ℝ) 1)
    (hτ : Tendsto τ atTop atTop) (c : ℝ) (e : ℕ → ℝ)
    (hβ : ∀ᶠ n in atTop, ∀ z,
      |(C n).expect (y n) z - y n z| ≤ c / τ n)
    (hv : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 2) z ≤ c / τ n)
    (hq : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 4) z ≤ e n / τ n)
    (he : Tendsto e atTop (𝓝 0)) :
    IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) |
        μ ∈ range fun n => chainPathLaw (C n) (y n) (τ n) (x n)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδn⟩ :=
    exists_unitModulus_of_drift C y τ hy01 hτ c e hβ hv hq he hε.ne'
  refine ⟨unitModulusSet δ, isCompact_unitModulusSet hδ, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hK := (isCompact_unitModulusSet hδ).isClosed.measurableSet.compl
  calc ((chainPathLaw (C n) (y n) (τ n) (x n) : ProbabilityMeasure C(ℝ≥0, ℝ)) :
        Measure C(ℝ≥0, ℝ)) (unitModulusSet δ)ᶜ
      = (C n).pathLaw (x n)
          {ω | ¬ UnitModulus δ (rescaledPath (τ n) fun m => y n (ω m))} := by
        change ((C n).pathLaw (x n)).map _ _ = _
        rw [Measure.map_apply (measurable_rescaledPath (y n) (τ n)) hK]
        rfl
    _ ≤ ε := hδn n (x n)

theorem exists_isMartingaleSolution_of_chains_of_drift
    (C : ∀ n, FinChain (Sₙ n)) (y : ∀ n, Sₙ n → ℝ)
    (τ : ℕ → ℝ) (x : ∀ n, Sₙ n)
    (hy01 : ∀ n z, y n z ∈ Icc (0 : ℝ) 1)
    (hτ : Tendsto τ atTop atTop) (c : ℝ) (e : ℕ → ℝ)
    (hβ : ∀ᶠ n in atTop, ∀ z,
      |(C n).expect (y n) z - y n z| ≤ c / τ n)
    (hv : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 2) z ≤ c / τ n)
    (hq : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 4) z ≤ e n / τ n)
    (he : Tendsto e atTop (𝓝 0))
    {A : (ℝ → ℝ) → ℝ → ℝ} {D : Set (ℝ → ℝ)}
    (hA : GeneratorLimit C τ y A D)
    (hD : ∀ f ∈ D, Continuous f ∧ Continuous (A f)) {x₀ : ℝ}
    (hx : Tendsto (fun n => y n (x n)) atTop (𝓝 x₀)) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsMartingaleSolution A D (Icc 0 1) x₀ P := by
  have hcomp := isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_chainPathLaw_of_drift C y τ x hy01 hτ c e hβ hv hq he)
  obtain ⟨Q, -, hQ⟩ := hcomp.exists_mapClusterPt (f := atTop)
    (u := fun n => chainPathLaw (C n) (y n) (τ n) (x n))
    (tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩))
  exact ⟨Q, isMartingaleSolution_of_mapClusterPt C y τ x hy01 hτ e hq he hA hD hx hQ⟩

theorem tendsto_integral_of_chains_of_drift
    (C : ∀ n, FinChain (Sₙ n)) (y : ∀ n, Sₙ n → ℝ)
    (τ : ℕ → ℝ) (x : ∀ n, Sₙ n)
    (hy01 : ∀ n z, y n z ∈ Icc (0 : ℝ) 1)
    (hτ : Tendsto τ atTop atTop) (c : ℝ) (e : ℕ → ℝ)
    (hβ : ∀ᶠ n in atTop, ∀ z,
      |(C n).expect (y n) z - y n z| ≤ c / τ n)
    (hv : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 2) z ≤ c / τ n)
    (hq : ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (y n w - y n z) ^ 4) z ≤ e n / τ n)
    (he : Tendsto e atTop (𝓝 0))
    {A : (ℝ → ℝ) → ℝ → ℝ} {D : Set (ℝ → ℝ)}
    (hA : GeneratorLimit C τ y A D)
    (hD : ∀ f ∈ D, Continuous f ∧ Continuous (A f)) {x₀ : ℝ}
    (hx : Tendsto (fun n => y n (x n)) atTop (𝓝 x₀))
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsMartingaleSolution A D (Icc 0 1) x₀ P)
    (huniq : ∀ Q, IsMartingaleSolution A D (Icc 0 1) x₀ Q → Q = P)
    (F : C(ℝ≥0, ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (rescaledPath (τ n) fun m => y n (ω m))
        ∂(C n).pathLaw (x n)) atTop (𝓝 (∫ w, F w ∂P)) := by
  have := hP.isProbabilityMeasure
  let P' : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨P, inferInstance⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_chainPathLaw_of_drift C y τ x hy01 hτ c e hβ hv hq he)
  have hconv : Tendsto (fun n => chainPathLaw (C n) (y n) (τ n) (x n)) atTop (𝓝 P') :=
    hcomp.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩)
      fun Q _ hQ => Subtype.ext (huniq _
        (isMartingaleSolution_of_mapClusterPt C y τ x hy01 hτ e hq he hA hD hx hQ))
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv F
  refine h.congr fun n => ?_
  exact integral_chainPathLaw _ _ _ _ F.continuous

end Rhone.Diffusion
