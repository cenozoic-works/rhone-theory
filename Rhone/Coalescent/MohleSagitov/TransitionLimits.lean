/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.GeneratorLimits
public import Rhone.LinearAlgebra.MatrixPowerLimit
public import Rhone.MarkovChain.Semigroup

/-! # Finite Cannings transition limits in both scaling regimes -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology Asymptotics

theorem generator_expansion_isLittleO {S : Type*} [DecidableEq S]
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (Q : Matrix S S ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hG : ∀ i j, Tendsto (fun N => (P N i j - if i = j then 1 else 0) / c N)
      atTop (𝓝 (Q i j))) (i j : S) :
    (fun N => P N i j - (1 : Matrix S S ℝ) i j - c N * Q i j) =o[atTop] c :=
  Rhone.LinearAlgebra.generator_expansion_isLittleO P c Q hc hG i j

theorem tendsto_pow_floor_rateChain_semigroup {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (R : Rhone.MarkovChain.RateChain S)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : ∀ i j, Tendsto (fun N => (P N i j - if i = j then 1 else 0) / c N)
      atTop (𝓝 (R.Q i j))) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => P N ^ ⌊t / c N⌋₊) atTop (𝓝 (R.semigroup t)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact Matrix.tendsto_pow_floor_exp_apply hc hc0
    (generator_expansion_isLittleO P c R.Q hc hG) ht i j

theorem tendsto_transition_of_generator_limit {S : Type*} [DecidableEq S]
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (Q : Matrix S S ℝ) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hG : ∀ i j, Tendsto (fun N => (P N i j - if i = j then 1 else 0) / c N)
      atTop (𝓝 (Q i j))) :
    Tendsto P atTop (𝓝 (1 + a • Q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := (hca.mul (hG i j)).const_add (if i = j then (1 : ℝ) else 0)
  change Tendsto (fun N => P N i j) atTop
    (𝓝 ((if i = j then (1 : ℝ) else 0) + a * Q i j))
  apply ht.congr'
  filter_upwards [hc] with N hN
  field_simp
  ring

noncomputable def finChainOfMatrixLimit {S : Type*} [Fintype S]
    (P : ℕ → Matrix S S ℝ) (K : Matrix S S ℝ)
    (hP : ∀ N i j, 0 ≤ P N i j)
    (hrow : ∀ i, ∀ᶠ N in atTop, ∑ j, P N i j = 1)
    (hlim : Tendsto P atTop (𝓝 K)) : Rhone.MarkovChain.FinChain S where
  P := K
  nonneg i j := ge_of_tendsto
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j)
    (Eventually.of_forall (fun N => hP N i j))
  row_sum i := by
    have hs : Tendsto (fun N => ∑ j, P N i j) atTop (𝓝 (∑ j, K i j)) := by
      apply tendsto_finsetSum
      intro j _
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
    have he : (fun _N : ℕ => (1 : ℝ)) =ᶠ[atTop] (fun N => ∑ j, P N i j) :=
      (hrow i).mono (fun _ hN => hN.symm)
    exact tendsto_nhds_unique hs (tendsto_const_nhds.congr' he)

theorem exists_finChain_tendsto_fixedPowers_of_generator
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : ℕ → Matrix S S ℝ) (c : ℕ → ℝ) (Q : Matrix S S ℝ) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hP : ∀ N i j, 0 ≤ P N i j)
    (hrow : ∀ i, ∀ᶠ N in atTop, ∑ j, P N i j = 1)
    (hG : ∀ i j, Tendsto (fun N => (P N i j - if i = j then 1 else 0) / c N)
      atTop (𝓝 (Q i j))) :
    ∃ C : Rhone.MarkovChain.FinChain S, C.P = 1 + a • Q ∧
      ∀ k : ℕ, Tendsto (fun N => P N ^ k) atTop (𝓝 (C.P ^ k)) := by
  have hlim := tendsto_transition_of_generator_limit P c Q a hc hca hG
  refine ⟨finChainOfMatrixLimit P (1 + a • Q) hP hrow hlim, rfl, ?_⟩
  intro k
  exact hlim.pow k

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

theorem tendsto_ancestralMatrix_pow_floor_rateChain_semigroup
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ → ℝ)
    (R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α)))
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc0 : Tendsto c atTop (𝓝 0))
    (hG : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => (M N).ancestralMatrix α ^ ⌊t / c N⌋₊) atTop (𝓝 (R.semigroup t)) := by
  apply tendsto_pow_floor_rateChain_semigroup (fun N => (M N).ancestralMatrix α) c R hc hc0 _ ht
  intro π σ
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG π) σ

theorem exists_ancestralFinChain_tendsto_fixedPowers_of_generator
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α] (c : ℕ → ℝ)
    (R : Rhone.MarkovChain.RateChain (Finpartition (univ : Finset α))) (a : ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (hca : Tendsto c atTop (𝓝 a))
    (hG : Tendsto (fun N => fun π σ =>
      ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N) atTop (𝓝 R.Q)) :
    ∃ C : Rhone.MarkovChain.FinChain (Finpartition (univ : Finset α)),
      C.P = 1 + a • R.Q ∧
      ∀ k : ℕ, Tendsto (fun N => (M N).ancestralMatrix α ^ k) atTop (𝓝 (C.P ^ k)) := by
  apply exists_finChain_tendsto_fixedPowers_of_generator
    (fun N => (M N).ancestralMatrix α) c R.Q a hc hca
    (fun N π σ => (M N).ancestralMatrix_nonneg π σ)
  · intro π
    filter_upwards [eventually_ge_atTop (Fintype.card α)] with N hN
    exact (M N).ancestralMatrix_row_sum hN π
  · intro π σ
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG π) σ

theorem exists_ancestralRateChain_scalingLimits_of_normalizedFactorialMoments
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
      (Tendsto c atTop (𝓝 0) → ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun N => (M N).ancestralMatrix α ^ ⌊t / c N⌋₊)
          atTop (𝓝 (R.semigroup t))) ∧
      ∀ a : ℝ, Tendsto c atTop (𝓝 a) →
        ∃ C : Rhone.MarkovChain.FinChain (Finpartition (univ : Finset α)),
          C.P = 1 + a • R.Q ∧
          ∀ k : ℕ, Tendsto (fun N => (M N).ancestralMatrix α ^ k) atTop (𝓝 (C.P ^ k)) := by
  obtain ⟨R, hR, hG⟩ := exists_ancestralRateChain_tendsto_generator_of_normalizedFactorialMoments
    M E c L hc hreal hE
  refine ⟨R, hR, ?_, ?_⟩
  · intro hc0 t ht
    exact tendsto_ancestralMatrix_pow_floor_rateChain_semigroup M c R hc hc0 hG ht
  · intro a hca
    exact exists_ancestralFinChain_tendsto_fixedPowers_of_generator M c R a hc hca hG

end Rhone.MarkovChain.CanningsModel
