/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CanonicalProfile

/-! # Converse of the finite Cannings central moment criterion -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_centralMoment_of_canonicalTransition
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) {r : ℕ} (b : Fin r → ℕ) (hb : ∀ i, 0 < b i) (L : ℝ)
    (hP : Tendsto (fun N =>
      (M N).ancestralMatrix (Σ i, Fin (b i)) ⊥ (canonicalProfilePartition b) / c N)
      atTop (𝓝 L)) :
    Tendsto (fun N => (M N).canonicalFactorialMoment b /
      (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L) := by
  have hsum : r ≤ ∑ i, b i := by
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i, b i := sum_le_sum fun i _ => hb i
  have hfactor := (tendsto_factorialMoment_prefactor hsum).inv₀ one_ne_zero
  have hlimit := hfactor.mul hP
  simp only [inv_one, one_mul] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (∑ i, b i), eventually_gt_atTop 0] with N hsize hpos
  have hN : r ≤ N := hsum.trans hsize
  rw [(M N).ancestralMatrix_canonicalProfile b hN hb]
  have hr : (N.descFactorial r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hN).ne'
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have ht : (N.descFactorial (∑ i, b i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hsize).ne'
  by_cases hc : c N = 0
  · simp [hc]
  · field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem centralMoment_limits_of_finiteGeneratorLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ)
    (hG : ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∃ Q : Matrix (Finpartition (univ : Finset α))
          (Finpartition (univ : Finset α)) ℝ,
        Tendsto (fun N => fun π σ =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 Q)) :
    ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L) := by
  intro r b hr hb
  obtain ⟨Q, hQ⟩ := hG (Σ i, Fin (b i))
  have hne : (⊥ : Finpartition (univ : Finset (Σ i, Fin (b i)))) ≠
      canonicalProfilePartition b := (canonicalProfilePartition_ne_bot b hr hb).symm
  have hentry := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp hQ ⊥) (canonicalProfilePartition b)
  simp only [hne, ite_false, sub_zero] at hentry
  exact ⟨Q ⊥ (canonicalProfilePartition b),
    tendsto_centralMoment_of_canonicalTransition M c b
      (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hb i)) _ hentry⟩

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem orderedCentralMoment_limits_iff_finiteGeneratorLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) :
    (∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) ↔
    (∀ (α : Type) [Fintype α] [DecidableEq α],
      ∃ Q : Matrix (Finpartition (univ : Finset α))
          (Finpartition (univ : Finset α)) ℝ,
        Tendsto (fun N => fun π σ =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 Q)) := by
  constructor
  · intro h α _ _
    obtain ⟨R, hR, _⟩ :=
      existsUnique_ancestralRateChain_generatorLimit_of_orderedCentralMoments M (α := α) c hc h
    exact ⟨R.Q, hR⟩
  · intro h r b hr hb _
    exact centralMoment_limits_of_finiteGeneratorLimits M c h r b hr hb

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem orderedCentralMoment_limits_iff_unique_finiteRateChainLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) :
    (∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) ↔
    (∀ (α : Type) [Fintype α] [DecidableEq α],
      ∃! R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)),
        Tendsto (fun N => fun π σ =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 R.Q)) := by
  constructor
  · intro h α _ _
    exact existsUnique_ancestralRateChain_generatorLimit_of_orderedCentralMoments M c hc h
  · intro h
    apply (orderedCentralMoment_limits_iff_finiteGeneratorLimits M c hc).mpr
    intro α _ _
    obtain ⟨R, hR, _⟩ := h α
    exact ⟨R.Q, hR⟩

end Rhone.MarkovChain.CanningsModel
