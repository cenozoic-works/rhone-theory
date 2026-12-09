/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CentralCriterion
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Ordered central factorial moments for finite Cannings limits -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem canonicalFactorialMoment_perm {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) {r : ℕ} (b : Fin r → ℕ) (τ : Equiv.Perm (Fin r)) :
    M.canonicalFactorialMoment (fun i => b (τ i)) = M.canonicalFactorialMoment b := by
  classical
  unfold canonicalFactorialMoment
  split_ifs with hr
  · let σ : Equiv.Perm (Fin N) := Equiv.Perm.viaFintypeEmbedding τ.symm (Fin.castLEEmb hr)
    have he (i : Fin r) : σ (Fin.castLE hr i) = Fin.castLE hr (τ.symm i) :=
      Equiv.Perm.viaFintypeEmbedding_apply_image τ.symm (Fin.castLEEmb hr) i
    have h := M.exchangeable σ
      (fun ν => ∏ i : Fin r, ((ν (Fin.castLE hr i)).descFactorial (b i) : ℝ))
    simp only [he] at h
    have hp (ω : Ω) :
        (∏ i : Fin r, ((M.ν ω (Fin.castLE hr (τ.symm i))).descFactorial (b i) : ℝ)) =
          ∏ i : Fin r, ((M.ν ω (Fin.castLE hr i)).descFactorial (b (τ i)) : ℝ) := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.prod_comp τ (fun i : Fin r =>
          ((M.ν ω (Fin.castLE hr (τ.symm i))).descFactorial (b i) : ℝ))).symm
    simpa only [hp] using h
  · rfl

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem centralMoment_limits_of_ordered
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L) := by
  intro r b hr hb
  let τ := Tuple.sort (α := OrderDual ℕ) b
  have ha : Antitone (fun i => b (τ i)) :=
    Tuple.monotone_sort (α := OrderDual ℕ) b
  obtain ⟨L, hL⟩ := hordered r (fun i => b (τ i)) hr (fun i => hb (τ i)) ha
  refine ⟨L, ?_⟩
  simpa only [canonicalFactorialMoment_perm, Equiv.sum_comp τ b] using hL

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem existsUnique_ancestralRateChain_generatorLimit_of_orderedCentralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃! R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q) := by
  exact existsUnique_ancestralRateChain_generatorLimit_of_centralMoments M c hc
    (centralMoment_limits_of_ordered M c hordered)

theorem exists_ancestralRateChain_scalingLimits_of_orderedCentralMoments
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) :
    ∃ R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q) ∧
      (Tendsto c atTop (𝓝 0) → ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun N => (M N).ancestralMatrix α ^ ⌊t / c N⌋₊)
          atTop (𝓝 (R.semigroup t))) ∧
      ∀ a : ℝ, Tendsto c atTop (𝓝 a) →
        ∃ C : Rhone.MarkovChain.FinChain (Finpartition (univ : Finset α)),
          C.P = 1 + a • R.Q ∧
          ∀ k : ℕ, Tendsto (fun N => (M N).ancestralMatrix α ^ k) atTop (𝓝 (C.P ^ k)) := by
  exact exists_ancestralRateChain_scalingLimits_of_centralMoments M c hc
    (centralMoment_limits_of_ordered M c hordered)

end Rhone.MarkovChain.CanningsModel
