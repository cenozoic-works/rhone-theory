/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.SelectedTwoLocusMoranMinorization
public import Rhone.Coalescent.TwoLocus.EntropyMinorization

/-! # Geometric convergence for the selected two-locus process -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Diffusion Set
open scoped NNReal ENNReal

theorem IsProcessStationary.geometric_marginal_convergence_at_lag
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {ν π : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x)) :
    let τ := twoLocusSelectedMinorizationLag θA θB σ;
      (∀ (n : ℕ) (t : ℝ≥0), n • τ ≤ t → ∀ B : Set (gameteSimplex KA KB),
        |(twoLocusMarginal P t).real B - π.real B| ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ (s : ℝ≥0) (n : ℕ),
        klDiv (twoLocusMarginal P (s + n • τ)) π ≤
          (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π) ∧
      (∀ s : ℝ≥0, klDiv (twoLocusMarginal P s) π ≠ ∞ →
        (klDiv (twoLocusMarginal P (s + τ)) π = klDiv (twoLocusMarginal P s) π ↔
          twoLocusMarginal P s = π)) ∧
      (∀ ζ : ProbabilityMeasure (gameteSimplex KA KB),
        twoLocusTransition κ τ ∘ₘ (ζ : Measure (gameteSimplex KA KB)) = ζ →
          (ζ : Measure (gameteSimplex KA KB)) = π) := by
  intro τ
  obtain ⟨η, hη⟩ :=
    twoLocus_transition_uniform_minorization_at_lag hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ
  have hc0 : 0 < (1 / 2 : ℝ≥0) := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  have hhalf : 1 - (1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  simp only [← hcoe] at hη
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n t ht B
    have hh : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
    simpa only [hhalf, hh] using
      hQ.marginal_event_discrepancy_le_of_uniform_minorization hP κ hκ τ hc1 hη n t ht B
  · intro s n
    simpa only [hhalf, hcoe] using
      hQ.marginal_kl_geometric_of_uniform_minorization hP κ hκ s τ hc1 hη n
  · intro s hfinite
    exact hQ.marginal_kl_eq_iff_of_uniform_minorization hP κ hκ s τ hc0 hc1 hη hfinite
  · intro ζ hζ
    exact hQ.unique_lag_invariant_of_uniform_minorization κ hκ τ hc0 hc1 hη hζ

theorem IsProcessStationary.exists_geometric_marginal_convergence
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {ν π : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x)) :
    ∃ τ : ℝ≥0, 0 < τ ∧
      (∀ (n : ℕ) (t : ℝ≥0), n • τ ≤ t → ∀ B : Set (gameteSimplex KA KB),
        |(twoLocusMarginal P t).real B - π.real B| ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ (s : ℝ≥0) (n : ℕ),
        klDiv (twoLocusMarginal P (s + n • τ)) π ≤
          (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π) ∧
      (∀ s : ℝ≥0, klDiv (twoLocusMarginal P s) π ≠ ∞ →
        (klDiv (twoLocusMarginal P (s + τ)) π = klDiv (twoLocusMarginal P s) π ↔
          twoLocusMarginal P s = π)) ∧
      (∀ ζ : ProbabilityMeasure (gameteSimplex KA KB),
        twoLocusTransition κ τ ∘ₘ (ζ : Measure (gameteSimplex KA KB)) = ζ →
          (ζ : Measure (gameteSimplex KA KB)) = π) := by
  exact ⟨_, twoLocusSelectedMinorizationLag_pos θA θB σ,
    hQ.geometric_marginal_convergence_at_lag hθA hθB hρ hπA0 hπB0 hπA hπB hP κ hκ⟩

theorem exists_twoLocus_stationary_geometric_marginals
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ (π : Measure (gameteSimplex KA KB)) (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ))
      (τ : ℝ≥0), IsProcessStationary θA θB ρ πA πB i₀ σ π Q ∧ 0 < τ ∧
        ∀ {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)},
          IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P →
          (∀ (n : ℕ) (t : ℝ≥0), n • τ ≤ t → ∀ B : Set (gameteSimplex KA KB),
            |(twoLocusMarginal P t).real B - π.real B| ≤ (1 / 2 : ℝ) ^ n) ∧
          (∀ (s : ℝ≥0) (n : ℕ), klDiv (twoLocusMarginal P (s + n • τ)) π ≤
            (1 / 2 : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π) := by
  obtain ⟨π, Q, hQ⟩ := exists_isProcessStationary hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ
  obtain ⟨κ, hMarkov, hκ⟩ :=
    twoLocus_processPathKernel_exists hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ
  let : IsMarkovKernel κ := hMarkov
  obtain ⟨τ, hτ, η, hη⟩ :=
    twoLocus_transition_uniform_minorization hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ
  have hc1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  have hr : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hhalf : 1 - (1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by norm_num), hr]
    norm_num
  simp only [← hcoe] at hη
  refine ⟨π, Q, τ, hQ, hτ, fun {_ _} hP => ⟨?_, ?_⟩⟩
  · intro n t ht B
    simpa only [hhalf, hr] using
      hQ.marginal_event_discrepancy_le_of_uniform_minorization hP κ hκ τ hc1 hη n t ht B
  · intro s n
    simpa only [hhalf, hcoe] using
      hQ.marginal_kl_geometric_of_uniform_minorization hP κ hκ s τ hc1 hη n

theorem IsProcessStationary.marginal_event_discrepancy_le_exp
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    {ν π : Measure (gameteSimplex KA KB)} {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (t : ℝ≥0) (E : Set (gameteSimplex KA KB)) :
    let τ := twoLocusSelectedMinorizationLag θA θB σ
    |(twoLocusMarginal P t).real E - π.real E| ≤
      2 * Real.exp (-Real.log 2 / (τ : ℝ) * (t : ℝ)) := by
  intro τ
  have hτ : (0 : ℝ) < τ := twoLocusSelectedMinorizationLag_pos θA θB σ
  let q := (t : ℝ) / (τ : ℝ)
  let n := ⌊q⌋₊
  have hn : (n : ℝ) ≤ q := Nat.floor_le (by positivity)
  have hn' : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
  have hnt : n • τ ≤ t := by
    have h := (le_div_iff₀ hτ).1 hn
    rw [nsmul_eq_mul]
    exact_mod_cast h
  have h := hQ.geometric_marginal_convergence_at_lag hθA hθB hρ hπA0 hπB0 hπA hπB hP κ hκ
  apply (h.1 n t hnt E).trans
  have hab : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  calc
    _ = Real.exp ((n : ℝ) * -Real.log 2) := by rw [Real.exp_nat_mul, hab]
    _ ≤ Real.exp (Real.log 2 + -Real.log 2 / (τ : ℝ) * (t : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hl := mul_le_mul_of_nonneg_left hn'.le hlog
      dsimp only [q] at hl
      rw [show Real.log 2 * ((t : ℝ) / (τ : ℝ)) =
        Real.log 2 / (τ : ℝ) * (t : ℝ) by ring, mul_add, mul_one] at hl
      calc
        _ = -(Real.log 2 * (n : ℝ)) := by ring
        _ ≤ Real.log 2 - Real.log 2 / (τ : ℝ) * (t : ℝ) := by linarith only [hl]
        _ = _ := by ring
    _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]

end Rhone.Coalescent
