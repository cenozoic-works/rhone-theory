/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ProcessEntropy
public import Rhone.Probability.MarkovMinorizationEntropy

/-! # Two-locus entropy decay conditional on a common transition component -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory InformationTheory Rhone.Probability Diffusion Set
open scoped NNReal ENNReal

variable {KA KB : ℕ}

private theorem isProbabilityMeasure_twoLocusMarginal
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P) (s : ℝ≥0) :
    IsProbabilityMeasure (twoLocusMarginal P s) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let E (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) := w s
  have hE : Measurable E := ContinuousMap.measurable_eval s
  have hS : MeasurableSet (gameteSimplex KA KB) := isCompact_gameteSimplex.isClosed.measurableSet
  constructor
  change ((P.map E).comap Subtype.val) univ = 1
  rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, Set.image_univ, Subtype.range_coe,
    Measure.map_apply hE hS]
  exact (mem_ae_iff_prob_eq_one (hE hS)).mp (hP.mem.mono fun w hw => hw s)

theorem IsProcessStationary.marginal_kl_le_of_uniform_minorization
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν π η : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure η]
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (s τ : ℝ≥0) {c : ℝ≥0} (hc : c < 1)
    (hminor : ∀ x, (c : ℝ≥0∞) • η ≤ twoLocusTransition κ τ x) :
    klDiv (twoLocusMarginal P (s + τ)) π ≤
      ((1 - c : ℝ≥0) : ℝ≥0∞) * klDiv (twoLocusMarginal P s) π := by
  let : IsProbabilityMeasure (twoLocusMarginal P s) := isProbabilityMeasure_twoLocusMarginal hP s
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let : IsMarkovKernel (twoLocusTransition κ τ) :=
    isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) τ
  have h := klDiv_comp_le_of_uniform_minorization hc hminor (twoLocusMarginal P s) π
  rwa [hP.marginal_transition κ hκ, hQ.invariant_twoLocusTransition κ hκ] at h

theorem IsProcessStationary.marginal_kl_eq_iff_of_uniform_minorization
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν π η : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure η]
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (s τ : ℝ≥0) {c : ℝ≥0} (hc0 : 0 < c) (hc : c < 1)
    (hminor : ∀ x, (c : ℝ≥0∞) • η ≤ twoLocusTransition κ τ x)
    (hfinite : klDiv (twoLocusMarginal P s) π ≠ ∞) :
    klDiv (twoLocusMarginal P (s + τ)) π = klDiv (twoLocusMarginal P s) π ↔
      twoLocusMarginal P s = π := by
  let : IsProbabilityMeasure (twoLocusMarginal P s) := isProbabilityMeasure_twoLocusMarginal hP s
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let : IsMarkovKernel (twoLocusTransition κ τ) :=
    isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) τ
  rw [← hP.marginal_transition κ hκ]
  constructor
  · intro he
    by_contra hn
    exact (klDiv_comp_strict_of_invariant_uniform_minorization hc0 hc hminor
      (hQ.invariant_twoLocusTransition κ hκ τ) hn hfinite).ne he
  · intro he
    rw [he, hQ.invariant_twoLocusTransition κ hκ]

theorem IsProcessStationary.marginal_kl_geometric_of_uniform_minorization
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν π η : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure η]
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (s τ : ℝ≥0) {c : ℝ≥0} (hc : c < 1)
    (hminor : ∀ x, (c : ℝ≥0∞) • η ≤ twoLocusTransition κ τ x) (n : ℕ) :
    klDiv (twoLocusMarginal P (s + n • τ)) π ≤
      ((1 - c : ℝ≥0) : ℝ≥0∞) ^ n * klDiv (twoLocusMarginal P s) π := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ', mul_assoc]
      exact (hQ.marginal_kl_le_of_uniform_minorization hP κ hκ (s + n • τ) τ hc hminor).trans
        (mul_le_mul_of_nonneg_left ih bot_le)

theorem IsProcessStationary.unique_lag_invariant_of_uniform_minorization
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {π η : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure η]
    {Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (τ : ℝ≥0) {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c < 1)
    (hminor : ∀ x, (c : ℝ≥0∞) • η ≤ twoLocusTransition κ τ x)
    {ζ : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure ζ]
    (hζ : twoLocusTransition κ τ ∘ₘ ζ = ζ) : ζ = π := by
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let : IsMarkovKernel (twoLocusTransition κ τ) :=
    isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) τ
  exact invariant_probability_unique_of_uniform_minorization hc0 hc1 hminor
    hζ (hQ.invariant_twoLocusTransition κ hκ τ)

private theorem IsTwoLocusProcessLaw.marginal_eq_iterate
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν : Measure (gameteSimplex KA KB)} {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (s τ : ℝ≥0) (n : ℕ) :
    ((fun m => twoLocusTransition κ τ ∘ₘ m)^[n] (twoLocusMarginal P s)) =
      twoLocusMarginal P (s + n • τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
      exact hP.marginal_transition κ hκ _ _

theorem IsProcessStationary.marginal_event_discrepancy_le_of_uniform_minorization
    {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} {i₀ : Fin KA} {σ : ℝ}
    {ν π η : Measure (gameteSimplex KA KB)} [IsProbabilityMeasure η]
    {P Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hQ : IsProcessStationary θA θB ρ πA πB i₀ σ π Q)
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (τ : ℝ≥0) {c : ℝ≥0} (hc : c < 1)
    (hminor : ∀ x, (c : ℝ≥0∞) • η ≤ twoLocusTransition κ τ x)
    (n : ℕ) (t : ℝ≥0) (ht : n • τ ≤ t) (B : Set (gameteSimplex KA KB)) :
    |(twoLocusMarginal P t).real B - π.real B| ≤ ((1 - c : ℝ≥0) : ℝ) ^ n := by
  let s := t - n • τ
  let : IsProbabilityMeasure (twoLocusMarginal P s) := isProbabilityMeasure_twoLocusMarginal hP s
  let : IsProbabilityMeasure π := hQ.isStationaryLaw.1
  let : IsMarkovKernel (twoLocusTransition κ τ) :=
    isMarkovKernel_twoLocusTransition (fun x => (hκ x).mem) τ
  have h := event_discrepancy_iterate_le_of_uniform_minorization hc hminor
    (twoLocusMarginal P s) π n B
  have hπ : (fun m => twoLocusTransition κ τ ∘ₘ m) π = π :=
    hQ.invariant_twoLocusTransition κ hκ τ
  rw [hP.marginal_eq_iterate κ hκ s τ n, Function.iterate_fixed hπ n] at h
  simpa only [s, tsub_add_cancel_of_le ht] using h

end Rhone.Coalescent
