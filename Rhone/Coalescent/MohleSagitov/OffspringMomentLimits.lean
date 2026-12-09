/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.FiniteMeasureLimits
public import Rhone.Coalescent.MohleSagitov.FactorialError
public import Rhone.Coalescent.MohleSagitov.OrderedMoments

/-! # Exact factorial tilt transfers the source central moments -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter
open scoped Topology NNReal

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem integral_offspringSimplexMeasure_error {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : Rhone.MarkovChain.CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N)
    {c : ℝ} (hc : 0 ≤ c) (m : Fin r → ℕ) :
    let I := ∫ x, simplexMonomial m x ∂offspringSimplexMeasure M hr hN c
    let E := M.canonicalFactorialMoment (fun i => m i + 2) /
      (c * (N : ℝ) ^ ((∑ i, m i) + r))
    0 ≤ I - E ∧ I - E ≤ (∑ i, (m i : ℝ) * (m i + 1)) / N *
      (offspringSimplexMeasure M hr hN c).real Set.univ := by
  dsimp only
  rw [integral_offspringSimplexMeasure M hr hN hc _ (continuous_simplexMonomial m),
    offspringSimplexMeasure_real_mass M hr hN hc,
    Rhone.MarkovChain.CanningsModel.canonicalFactorialMoment, dite_eq_left hr,
    Rhone.MarkovChain.CanningsModel.canonicalFactorialMoment, dite_eq_left hr]
  have hν (ω : Ω) (i : Fin r) : M.ν ω (Fin.castLE hr i) ≤ N :=
    (single_le_sum (f := M.ν ω) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_eq (M.sum_ν ω)
  simpa only [offspringFactorialWeight, simplexMonomial, simplexCoordinate,
    ContinuousMap.coe_mk, offspringSimplexPoint, ← Finset.sum_div] using
    finite_expectation_factorial_power_error M.w M.w_nonneg
      (fun ω i => M.ν ω (Fin.castLE hr i)) hν m hN hc

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
noncomputable def offspringSimplexMeasureSequence
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (N : ℕ) : FiniteMeasure (FiniteCoalescentSimplex r) :=
  if h : r ≤ N ∧ 0 < N then ⟨offspringSimplexMeasure (M N) h.1 h.2 (c N), inferInstance⟩
  else 0

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem offspringSimplexMeasureSequence_coe_eventually
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ) :
    ∀ᶠ N in atTop, ∃ hr : r ≤ N, ∃ hN : 0 < N,
      (offspringSimplexMeasureSequence M r c N : Measure (FiniteCoalescentSimplex r)) =
        offspringSimplexMeasure (M N) hr hN (c N) := by
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop 1] with N hr hN
  have hp : r ≤ N ∧ 0 < N := ⟨hr, hN⟩
  refine ⟨hr, hN, ?_⟩
  have hs : offspringSimplexMeasureSequence M r c N =
      ⟨offspringSimplexMeasure (M N) hr hN (c N), inferInstance⟩ := by
    unfold offspringSimplexMeasureSequence
    exact dite_eq_left hp
  rw [hs]
  rfl

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem finiteSimplex_real_mass (ρ : FiniteMeasure (FiniteCoalescentSimplex r)) :
    (ρ.mass : ℝ) = (ρ : Measure (FiniteCoalescentSimplex r)).real Set.univ := by
  rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem offspringSimplexMeasureSequence_mass_tendsto
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) {L : ℝ}
    (hL : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
      (c N * (N : ℝ) ^ r)) atTop (𝓝 L)) :
    Tendsto (fun N => ((offspringSimplexMeasureSequence M r c N).mass : ℝ)) atTop (𝓝 L) := by
  apply hL.congr'
  filter_upwards [offspringSimplexMeasureSequence_coe_eventually M r c, hc]
    with N hN hcN
  obtain ⟨hr, hpos, heq⟩ := hN
  rw [finiteSimplex_real_mass, heq, offspringSimplexMeasure_real_mass (M N) hr hpos hcN.le]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem offspringSimplexMeasureSequence_mass_bounded
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    {L : ℝ} (hL : Tendsto (fun N => ((offspringSimplexMeasureSequence M r c N).mass : ℝ))
      atTop (𝓝 L)) :
    ∃ C : ℝ≥0, ∀ᶠ N in atTop, (offspringSimplexMeasureSequence M r c N).mass ≤ C := by
  refine ⟨(|L| + 1).toNNReal, ?_⟩
  have hbound := hL.eventually (eventually_lt_nhds (by linarith [le_abs_self L] : L < |L| + 1))
  filter_upwards [hbound] with N hN
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (by positivity)]
  exact hN.le

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem offspringSimplexMeasureSequence_moment_tendsto
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (m : Fin r → ℕ) {B L : ℝ}
    (hB : Tendsto (fun N => ((offspringSimplexMeasureSequence M r c N).mass : ℝ))
      atTop (𝓝 B))
    (hL : Tendsto (fun N => (M N).canonicalFactorialMoment (fun i => m i + 2) /
      (c N * (N : ℝ) ^ ((∑ i, m i) + r))) atTop (𝓝 L)) :
    Tendsto (fun N => ∫ x, simplexMonomial m x
      ∂(offspringSimplexMeasureSequence M r c N : Measure (FiniteCoalescentSimplex r)))
      atTop (𝓝 L) := by
  let E := fun N => (M N).canonicalFactorialMoment (fun i => m i + 2) /
    (c N * (N : ℝ) ^ ((∑ i, m i) + r))
  let I := fun N => ∫ x, simplexMonomial m x
    ∂(offspringSimplexMeasureSequence M r c N : Measure (FiniteCoalescentSimplex r))
  let K := ∑ i, (m i : ℝ) * (m i + 1)
  have herror : ∀ᶠ N in atTop, 0 ≤ I N - E N ∧ I N - E N ≤
      K / N * ((offspringSimplexMeasureSequence M r c N).mass : ℝ) := by
    filter_upwards [offspringSimplexMeasureSequence_coe_eventually M r c, hc]
      with N hN hcN
    obtain ⟨hr, hpos, heq⟩ := hN
    dsimp only [I, E, K]
    rw [finiteSimplex_real_mass, heq]
    exact integral_offspringSimplexMeasure_error (M N) hr hpos hcN.le m
  have herr0 : Tendsto (fun N => I N - E N) atTop (𝓝 0) := by
    apply squeeze_zero' (herror.mono fun _ h => h.1) (herror.mono fun _ h => h.2)
    simpa only [zero_mul] using (tendsto_const_div_atTop_nhds_zero_nat K).mul hB
  change Tendsto E atTop (𝓝 L) at hL
  change Tendsto I atTop (𝓝 L)
  have hsum := herr0.add hL
  simpa only [zero_add, sub_add_cancel] using hsum

end Rhone.Coalescent.MohleSagitov
