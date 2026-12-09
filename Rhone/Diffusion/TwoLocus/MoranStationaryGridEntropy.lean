/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranIIDInitialization
public import Rhone.Diffusion.TwoLocus.StationaryInterior

/-! # Finite-grid relative entropy with stationary-vector initialization -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal

variable {KA KB : ℕ}

theorem IsStationaryLaw.exists_moranGrid_klDiv_le
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 < πA i) (hπB0 : ∀ j, 0 < πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {π : Measure (gameteSimplex KA KB)} (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (t : ℝ≥0) (_ : 0 < t) (n : ℕ),
      let N := n + moranOffset θA θB ρ σ
      2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ) → ∀ v : MoranPopulation N KA KB,
      let ν := moranSamplePopulation N ∘ₘ π
      klDiv
        (moranGridTransition hθA.le hθB.le hρ (fun i => (hπA0 i).le)
          (fun j => (hπB0 j).le) hπA hπB i₀ σ t n v : Measure (Fin KA × Fin KB → ℝ))
        (ν.bind fun x => (moranGridTransition hθA.le hθB.le hρ (fun i => (hπA0 i).le)
          (fun j => (hπB0 j).le) hπA hπB i₀ σ t n x : Measure (Fin KA × Fin KB → ℝ))) ≤
        ENNReal.ofReal (-Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / (t : ℝ))) := by
  let : IsProbabilityMeasure π := hπ.1
  obtain ⟨ε, hε, hε1, hEpos⟩ := hπ.exists_uniformly_positive_measure hθA hθB hρ hπA0 hπB0
  let E : Set (gameteSimplex KA KB) := {x | ∀ g, ε ≤ x.val g}
  let δ := (π E).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)
  have hδ1 : δ ≤ 1 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
    (by simpa only [ENNReal.toReal_one] using prob_le_one (μ := π) (s := E))
  refine ⟨δ, ε, hδ, hδ1, hε, hε1, ?_⟩
  intro t ht n N hNlarge v ν
  have hi (S : Finset (Fin N)) : ENNReal.ofReal (δ * ε ^ S.card) ≤ ν (moranMatch S v) := by
    rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal (measure_ne_top π E), mul_comm]
    exact moranSamplePopulation_mixed_match_lower π S v hε.le
  rw [← moranSelectedGridTrace_frequency_eq hθA.le hθB.le hρ
    (fun i => (hπA0 i).le) (fun j => (hπB0 j).le) hπA hπB i₀ σ t n v]
  rw [← moranMixedGridTrace_frequency_eq hθA.le hθB.le hρ
    (fun i => (hπA0 i).le) (fun j => (hπB0 j).le) hπA hπB i₀ σ t n ν]
  exact moranSelectedTraceTime_freq_klDiv_le_of_match
    (moranOffset_pos θA θB ρ σ n) hθA.le hθB.le hρ (le_moranOffset θA θB ρ σ n) hNlarge
    (fun i => (hπA0 i).le) (fun j => (hπB0 j).le) hπA hπB i₀ ht ν v hδ hδ1 hε hε1 hi

end Rhone.Diffusion
