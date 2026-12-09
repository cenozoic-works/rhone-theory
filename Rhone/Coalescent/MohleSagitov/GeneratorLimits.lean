/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.MomentLimits
public import Rhone.MarkovChain.JumpProcesses.GeneratorLimits

/-! # General finite Cannings ancestral generator limits -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
noncomputable def mergerProfileRates {α : Type*} [Fintype α] [DecidableEq α]
    (L : Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ := by
  classical
  exact fun π σ => if π ≤ σ then L π σ else 0

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem exists_ancestralRateChain_tendsto_generator_of_offDiagonal
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℕ → ℝ) (q : Matrix (Finpartition (univ : Finset α)) _ ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hlim : ∀ π σ, π ≠ σ →
      Tendsto (fun N => (M N).ancestralMatrix α π σ / c N) atTop (𝓝 (q π σ))) :
    ∃ R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
      R.Q = offDiagonalCompletion q ∧
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q) := by
  apply exists_rateChain_tendsto_generator_of_offDiagonal
    (fun N => (M N).ancestralMatrix α) c q
    (fun N π σ => (M N).ancestralMatrix_nonneg π σ) hc _ hlim
  intro π
  filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
  exact (M N).ancestralMatrix_row_sum hN π

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem exists_ancestralRateChain_tendsto_generator_of_normalizedFactorialMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finpartition (univ : Finset α) → Finpartition (univ : Finset α) → ℕ → ℝ)
    (c : ℕ → ℝ) (L : Matrix (Finpartition (univ : Finset α)) _ ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hreal : ∀ π σ (hπσ : π ≤ σ), π ≠ σ →
      ∀ᶠ N in atTop, ∃ j : {C // C ∈ σ.parts} ↪ Fin N,
        E π σ N = (M N).labelledFactorialMoment
          (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))))
    (hE : ∀ π σ, π ≤ σ → π ≠ σ → Tendsto
      (fun N => E π σ N / (c N * (N : ℝ) ^ (π.parts.card - σ.parts.card)))
        atTop (𝓝 (L π σ))) :
    ∃ R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
      R.Q = offDiagonalCompletion (mergerProfileRates L) ∧
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q) := by
  classical
  apply exists_ancestralRateChain_tendsto_generator_of_offDiagonal
    M c (mergerProfileRates L) hc
  intro π σ hne
  by_cases hπσ : π ≤ σ
  · simpa only [mergerProfileRates, ite_eq_left hπσ] using
      tendsto_ancestralMatrix_div_of_normalizedFactorialMoment M hπσ (E π σ) c (L π σ)
        (hreal π σ hπσ hne) (hE π σ hπσ hne)
  · have hz (N : ℕ) : (M N).ancestralMatrix α π σ = 0 :=
      (M N).ancestralMatrix_eq_zero_of_not_refines hπσ
    simpa only [hz, zero_div, mergerProfileRates, ite_eq_right hπσ] using
      (tendsto_const_nhds : Tendsto (fun _N : ℕ => (0 : ℝ)) atTop (𝓝 0))

end Rhone.MarkovChain.CanningsModel
