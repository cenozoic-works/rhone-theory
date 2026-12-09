/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OffspringMomentLimits

/-! # Symmetric simplex measures represented by source central factorial limits -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter
open scoped Topology NNReal

/--
Source: mohle_sagitov1999_preprint, Thm 2.1, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19),
p. 5. -/
theorem exists_finiteSimplex_measure_of_centralMomentLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hcentral : ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ ν : FiniteMeasure (FiniteCoalescentSimplex r), ∀ m : Fin r → ℕ,
      Tendsto (fun N => (M N).canonicalFactorialMoment (fun i => m i + 2) /
        (c N * (N : ℝ) ^ ((∑ i, m i) + r))) atTop
        (𝓝 (∫ x, simplexMonomial m x ∂(ν : Measure (FiniteCoalescentSimplex r)))) := by
  classical
  have hexists (m : Fin r → ℕ) : ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment (fun i => m i + 2) /
        (c N * (N : ℝ) ^ ((∑ i, m i) + r))) atTop (𝓝 L) := by
    have hexp : (∑ i, (m i + 2)) - r = (∑ i, m i) + r := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    simpa only [hexp] using hcentral (fun i => m i + 2) (fun _ => by omega)
  choose L hL using hexists
  have hB : Tendsto (fun N => ((offspringSimplexMeasureSequence M r c N).mass : ℝ))
      atTop (𝓝 (L (fun _ => 0))) := by
    apply offspringSimplexMeasureSequence_mass_tendsto M r c hc
    simpa only [zero_add, sum_const_zero, Nat.zero_add] using hL (fun _ => 0)
  obtain ⟨C, hC⟩ := offspringSimplexMeasureSequence_mass_bounded M r c hB
  have hm (m : Fin r → ℕ) :=
    offspringSimplexMeasureSequence_moment_tendsto M r c hc m hB (hL m)
  obtain ⟨ν, _, hν⟩ := finiteSimplex_moments_represented_of_tendsto
    (offspringSimplexMeasureSequence M r c) C hC L hm
  exact ⟨ν, fun m => by rw [hν m]; exact hL m⟩

/-- Source: mohle_sagitov1999_preprint, Thm 2.1, eq. (19), p. 5. -/
theorem symmetric_of_centralMomentLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (ν : FiniteMeasure (FiniteCoalescentSimplex r))
    (hν : ∀ m : Fin r → ℕ,
      Tendsto (fun N => (M N).canonicalFactorialMoment (fun i => m i + 2) /
        (c N * (N : ℝ) ^ ((∑ i, m i) + r))) atTop
        (𝓝 (∫ x, simplexMonomial m x ∂(ν : Measure (FiniteCoalescentSimplex r))))) :
    SymmetricSimplexMeasure (ν : Measure (FiniteCoalescentSimplex r)) := by
  apply symmetricSimplexMeasure_of_monomial_perm
  intro m τ
  apply tendsto_nhds_unique (hν (fun i => m (τ i)))
  have hsum : ∑ i, m (τ i) = ∑ i, m i := Equiv.sum_comp τ m
  have hp (N : ℕ) : (M N).canonicalFactorialMoment (fun i => m (τ i) + 2) =
      (M N).canonicalFactorialMoment (fun i => m i + 2) :=
    (M N).canonicalFactorialMoment_perm (fun i => m i + 2) τ
  simpa only [hsum, hp] using hν m

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem centralMoment_limits_of_ordered_fixed
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hordered : ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) → Antitone k → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L) := by
  intro k hk
  let τ := Tuple.sort (α := OrderDual ℕ) k
  have ha : Antitone (fun i => k (τ i)) := Tuple.monotone_sort (α := OrderDual ℕ) k
  obtain ⟨L, hL⟩ := hordered (fun i => k (τ i)) (fun i => hk (τ i)) ha
  refine ⟨L, ?_⟩
  simpa only [Rhone.MarkovChain.CanningsModel.canonicalFactorialMoment_perm,
    Equiv.sum_comp τ k] using hL

/--
Source: mohle_sagitov1999_preprint, Thm 2.1, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19),
p. 5. -/
theorem existsUnique_simplex_measure_of_orderedCentralMomentLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) → Antitone k → ∃ L : ℝ,
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃! ν : FiniteMeasure (FiniteCoalescentSimplex r),
      SymmetricSimplexMeasure (ν : Measure (FiniteCoalescentSimplex r)) ∧
      ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) →
        Tendsto (fun N => (M N).canonicalFactorialMoment k /
          (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop
          (𝓝 (∫ x, simplexMonomial (fun i => k i - 2) x
            ∂(ν : Measure (FiniteCoalescentSimplex r)))) := by
  obtain ⟨ν, hν⟩ := exists_finiteSimplex_measure_of_centralMomentLimits M r c hc
    (centralMoment_limits_of_ordered_fixed M r c hordered)
  have hsym := symmetric_of_centralMomentLimits M r c ν hν
  have hνk (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i) :
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop
        (𝓝 (∫ x, simplexMonomial (fun i => k i - 2) x
          ∂(ν : Measure (FiniteCoalescentSimplex r)))) := by
    have heq : (fun i => (k i - 2) + 2) = k := funext fun i => Nat.sub_add_cancel (hk i)
    have hsum : (∑ i, k i) = (∑ i, (k i - 2)) + r * 2 := by
      calc
        (∑ i, k i) = ∑ i, ((k i - 2) + 2) :=
          Finset.sum_congr rfl (fun i _ => (Nat.sub_add_cancel (hk i)).symm)
        _ = (∑ i, (k i - 2)) + r * 2 := by
          rw [sum_add_distrib]
          simp
    have hexp : (∑ i, k i) - r = (∑ i, (k i - 2)) + r := by
      rw [hsum]
      omega
    simpa only [heq, hexp] using hν (fun i => k i - 2)
  refine ⟨ν, ⟨hsym, hνk⟩, ?_⟩
  intro ξ hξ
  apply FiniteMeasure.toMeasure_injective
  apply simplex_measure_eq_of_ordered_central_moments
    (ξ : Measure (FiniteCoalescentSimplex r)) (ν : Measure (FiniteCoalescentSimplex r))
    hξ.1 hsym
  intro k hk _
  exact tendsto_nhds_unique (hξ.2 k hk) (hνk k hk)

end Rhone.Coalescent.MohleSagitov
