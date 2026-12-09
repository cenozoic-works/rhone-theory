/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.NeutralRecombiningTwoLocusMoranMinorization
public import Rhone.Coalescent.TwoLocus.EntropyMinorization

/-! # Geometric convergence for neutral two-locus mutation and recombination -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Diffusion Set
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
variable (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
variable {i₀ : Fin KA}
variable {ν π : Measure (gameteSimplex KA KB)}
variable {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
variable (hQ : IsProcessStationary θA θB ρ πA πB i₀ 0 π Q)
variable (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ 0 ν P)
variable (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
variable (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ 0 (Measure.dirac x) (κ x))

private theorem nnreal_one_sub_half : 1 - (1 / 2 : ℝ≥0) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sub (by norm_num)]
  norm_num

include hρ hπA0 hπB0 hπA hπB hQ κ hκ

include hP in
theorem IsProcessStationary.neutral_recombining_marginal_event_discrepancy_le
    (n : ℕ) (t : ℝ≥0) (B : Set (gameteSimplex KA KB)) :
    let τ : ℝ≥0 := ⟨2 * (2 + θA⁻¹ + θB⁻¹), by positivity⟩
    n • τ ≤ t → |(twoLocusMarginal P t).real B - π.real B| ≤ (1 / 2 : ℝ) ^ n := by
  intro τ ht
  obtain ⟨η, hη⟩ := neutral_recombining_twoLocus_transition_uniform_minorization
    hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  have hh : (((1 - (1 / 2 : ℝ≥0)) : ℝ≥0) : ℝ) = 1 / 2 := by
    rw [nnreal_one_sub_half]
    norm_num
  simp only [← hcoe] at hη
  simpa only [hh] using
    hQ.marginal_event_discrepancy_le_of_uniform_minorization hP κ hκ τ hc hη n t ht B

include hP in
theorem IsProcessStationary.neutral_recombining_marginal_kl_geometric
    (s : ℝ≥0) (n : ℕ) :
    let τ : ℝ≥0 := ⟨2 * (2 + θA⁻¹ + θB⁻¹), by positivity⟩
    klDiv (twoLocusMarginal P (s + n • τ)) π ≤
      (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π := by
  intro τ
  obtain ⟨η, hη⟩ := neutral_recombining_twoLocus_transition_uniform_minorization
    hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  have hh : (((1 - (1 / 2 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [nnreal_one_sub_half, hcoe]
  simp only [← hcoe] at hη
  simpa only [hh] using hQ.marginal_kl_geometric_of_uniform_minorization hP κ hκ s τ hc hη n

include hP in
theorem IsProcessStationary.neutral_recombining_marginal_kl_eq_iff
    (s : ℝ≥0) (hfinite : klDiv (twoLocusMarginal P s) π ≠ ∞) :
    let τ : ℝ≥0 := ⟨2 * (2 + θA⁻¹ + θB⁻¹), by positivity⟩
    klDiv (twoLocusMarginal P (s + τ)) π = klDiv (twoLocusMarginal P s) π ↔
      twoLocusMarginal P s = π := by
  intro τ
  obtain ⟨η, hη⟩ := neutral_recombining_twoLocus_transition_uniform_minorization
    hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  simp only [← hcoe] at hη
  exact hQ.marginal_kl_eq_iff_of_uniform_minorization hP κ hκ s τ
    (by norm_num) (by norm_num) hη hfinite

theorem IsProcessStationary.neutral_recombining_unique_lag_invariant
    {ζ : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure ζ] :
    let τ : ℝ≥0 := ⟨2 * (2 + θA⁻¹ + θB⁻¹), by positivity⟩
    twoLocusTransition κ τ ∘ₘ ζ = ζ → ζ = π := by
  intro τ hζ
  obtain ⟨η, hη⟩ := neutral_recombining_twoLocus_transition_uniform_minorization
    hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  simp only [← hcoe] at hη
  exact hQ.unique_lag_invariant_of_uniform_minorization κ hκ τ
    (by norm_num) (by norm_num) hη hζ

end Rhone.Coalescent
