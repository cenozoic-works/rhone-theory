module

public import Rhone.MarkovChain.HouseOfCards
public import Rhone.MarkovChain.HouseOfCardsMoments
public import Rhone.MarkovChain.HouseOfCards.OptimumTail
public import Rhone.MarkovChain.HouseOfCards.GeometricTail
public import Rhone.MarkovChain.HouseOfCards.EffectFaceThreshold
public import Rhone.MarkovChain.HouseOfCards.PositiveAtomIteration
public import Rhone.MarkovChain.HouseOfCards.FullTransport
public import Rhone.MarkovChain.HouseOfCards.OptimumEffectUniformAttraction
public import Rhone.MarkovChain.HouseOfCards.StationaryEmpiricalConvergence
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationary
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryLimit
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryEffectLimit
public import Rhone.MarkovChain.HouseOfCards.SubcriticalSurvivalLimit
public import Rhone.MarkovChain.HouseOfCards.SubcriticalPoissonQSDLimit
public import Rhone.MarkovChain.HouseOfCards.CriticalCountScale
public import Rhone.MarkovChain.HouseOfCards.CriticalSurvivalMatching
public import Rhone.MarkovChain.GaussianHouseOfCards
public import Rhone.MarkovChain.GaussianHouseOfCards.Existence
public import Rhone.MarkovChain.GaussianHouseOfCards.Centering
public import Rhone.MarkovChain.GaussianHouseOfCards.Limit
public import Rhone.MarkovChain.DiploidGaussian.MarginalError
public import Rhone.MarkovChain.DiploidGaussian.TraitCost
public import Rhone.MarkovChain.DiploidGaussian.CovarianceBalances

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace Rhone.Palomar.HouseOfCardsPhaseTransition

open Finset Filter Matrix
open Rhone.MarkovChain
open Rhone.MarkovChain.HouseOfCards
open scoped Topology

def censusTransitionMatrix {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ν a : A → ℝ) (S u : ℝ) : Matrix (CensusRoster N A) (CensusRoster N A) ℝ :=
  fun x y => ∏ i : Fin N, mutationSelection ν a S u (censusFrequency x) (y i)

def liveCensusKilledMatrix {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ν a : A → ℝ) (S u : ℝ) : Matrix (LiveCensus N A) (LiveCensus N A) ℝ :=
  fun x y => censusTransitionMatrix ν a S u x.val y.val

section Bridge

/-- Source: kingman1978_selection; ewens2004; burger2000. -/
theorem tendsto_census_stationary_frequency {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    [Nonempty A] (hS : 0 < S) (hνpos : ∀ i, 0 < ν i) (hu : 0 < u)
    (π : ∀ n : ℕ, CensusRoster (n + 1) A → ℝ)
    (hπ₀ : ∀ n x, 0 ≤ π n x) (hπsum : ∀ n, ∑ x, π n x = 1)
    (hπ : ∀ n, π n ᵥ* censusTransitionMatrix ν a S u = π n) :
    ∃ p : EffectFrequency A, effectFaceUpdate ν a S u p.val = p.val ∧
      Tendsto (fun n : ℕ => ∑ x, π n x *
        finiteArrayL1 (fun i => censusFrequency x (some i)) p.val) atTop (𝓝 0) :=
  Rhone.MarkovChain.HouseOfCards.tendsto_census_stationary_frequency
    ν a S u hν₀ hν hu₀ hu₁ hS hνpos hu π hπ₀ hπsum hπ

/-- Source: ewens2004; burger2000. -/
theorem existsUnique_census_quasiStationary {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i) :
    ∃! z : ℝ × (LiveCensus N A → ℝ),
      IsPositiveMatrixEigenlaw (liveCensusKilledMatrix ν a S u) z.1 z.2 :=
  Rhone.MarkovChain.HouseOfCards.existsUnique_census_quasiStationary
    ν a S u hN hν₀ hν hu₀ hu₁ hu hu' hνpos

/-- Source: kingman1978_selection; ewens2004; burger2000. -/
theorem tendsto_census_quasiStationary_frequency {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u)
    (r : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (liveCensusKilledMatrix ν a S u) (r n) (π n)) :
    Tendsto (fun n : ℕ => ∑ x : LiveCensus (n + 1) A, π n x *
      finiteArrayL1 (censusFrequency x.val) (equilibrium ν a S u)) atTop (𝓝 0) :=
  Rhone.MarkovChain.HouseOfCards.tendsto_census_quasiStationary_frequency
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hα r π hπ

/-- Source: kingman1978_selection; ewens2004; burger2000. -/
theorem tendsto_census_quasiStationary_effect_frequency {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u ≤ 0)
    (r : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (liveCensusKilledMatrix ν a S u) (r n) (π n)) :
    ∃ (ρ : ℝ) (p : A → ℝ),
      IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) ρ p ∧
      Tendsto (fun n : ℕ => ∑ x : LiveCensus (n + 1) A, π n x *
        finiteArrayL1 (censusFrequency x.val) (Option.elim' 0 p)) atTop (𝓝 0) :=
  Rhone.MarkovChain.HouseOfCards.tendsto_census_quasiStationary_effect_frequency
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hα r π hπ

/-- Source: ewens2004; burger2000. -/
theorem census_subcritical_survival_envelope_and_limit {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (liveCensusKilledMatrix ν a S u) (ρ n) (π n)) :
    (∃ D : ℝ, 0 ≤ D ∧ ∀ n, ((1 - u) / r) / (1 + D / ((n + 1 : ℕ) : ℝ)) ≤ ρ n ∧
        ρ n ≤ (1 - u) / r) ∧
      Tendsto ρ atTop (𝓝 ((1 - u) / r)) :=
  Rhone.MarkovChain.HouseOfCards.census_subcritical_survival_envelope_and_limit
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ

/-- Source: ewens2004; burger2000. -/
theorem census_subcritical_quasiStationary_poissonQSD_limit {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (liveCensusKilledMatrix ν a S u) (ρ n) (π n)) :
    let m := (1 - u) / r
    ∃ ζ : ℕ → ℝ, IsPoissonCountQSD m ζ ∧ (∀ q, IsPoissonCountQSD m q → q = ζ) ∧
      Tendsto (fun n => censusQSDCountWeight (π n)) atTop (𝓝 ζ) ∧
      ∀ k : ℕ, Summable (fun j => ζ j * (j : ℝ) ^ k) ∧
        Tendsto (fun n => ∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ k)
          atTop (𝓝 (∑' j, ζ j * (j : ℝ) ^ k)) :=
  Rhone.MarkovChain.HouseOfCards.census_subcritical_quasiStationary_poissonQSD_limit
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ

/-- Source: ewens2004; burger2000. -/
theorem exists_critical_census_quasiStationary_envelopes {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hS : 0 < S) (hu : u < 1)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (liveCensusKilledMatrix ν a S u) (ρ n) (π n)) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ n : ℕ,
      0 ≤ 1 - ρ n ∧ 1 - ρ n ≤ U / Real.sqrt (((n + 1 : ℕ) : ℝ)) ∧
        (∑ x : LiveCensus (n + 1) A, π n x * (censusCount x.val none : ℝ) ^ 2) ≤
          V * ((n + 1 : ℕ) : ℝ) :=
  Rhone.MarkovChain.HouseOfCards.exists_critical_census_quasiStationary_envelopes
    ν a S u hν₀ hν hu₀ hu₁ hS hu ha hα ρ π hπ

/-- Source: ewens2004; burger2000. -/
theorem exists_critical_census_quasiStationary_survival_lower_envelope
    {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1)
    (ha : ∀ i, a i ≠ 0) (hα : optimumMass ν a S u = 0)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (liveCensusKilledMatrix ν a S u) (ρ n) (π n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c / Real.sqrt (((n + 1 : ℕ) : ℝ)) ≤ 1 - ρ n :=
  Rhone.MarkovChain.HouseOfCards.exists_critical_census_quasiStationary_survival_lower_envelope
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' ha hα ρ π hπ

end Bridge

end Rhone.Palomar.HouseOfCardsPhaseTransition
