/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# House-of-Cards condensation phase transition, quasi-stationary census limits, and Gaussian limits
-/

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

set_main_module Rhone.Dynamics.MutationModels

namespace Rhone.Dynamics.MutationModels
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

def pimTransition (u : ℝ) (π : A → ℝ) (i j : A) : ℝ :=
  (1-u)*(if i=j then 1 else 0)+u*π j

end Rhone.Dynamics.MutationModels

clear_aux_proof_cache

set_main_module Rhone.Probability.DiploidMarginalSelection

namespace Rhone.Probability.DiploidMarginalSelection
open MeasureTheory
open scoped ENNReal

noncomputable def meanViability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (W : α × α → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ p, W p ∂μ.prod μ

noncomputable def selectedDiploidLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (W : α × α → ℝ≥0∞) : Measure (α × α) :=
  (meanViability μ W)⁻¹ • (μ.prod μ).withDensity W

noncomputable def marginalViability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (W : α × α → ℝ≥0∞) (a : α) : ℝ≥0∞ :=
  ∫⁻ b, W (a, b) ∂μ

end Rhone.Probability.DiploidMarginalSelection

clear_aux_proof_cache

set_main_module Rhone.Probability.DiploidMendelianMarginal

namespace Rhone.Probability.DiploidMarginalSelection
open MeasureTheory
open scoped ENNReal

noncomputable def meiosisMaskLaw (n : ℕ) : Measure (Fin n → Fin 2) :=
  Measure.pi (fun _ => (PMF.uniformOfFintype (Fin 2)).toMeasure)

noncomputable def mendelianGameteLaw (n : ℕ) (μ : Measure (Fin n → ℝ))
    (W : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) : Measure (Fin n → ℝ) :=
  ((selectedDiploidLaw μ W).prod (meiosisMaskLaw n)).map
    (fun p => fun i => if p.2 i = 0 then p.1.1 i else p.1.2 i)

end Rhone.Probability.DiploidMarginalSelection

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw

namespace Rhone.MarkovChain
open Finset Matrix Set
variable {X : Type*} [Fintype X] [Nonempty X]

def IsPositiveMatrixEigenlaw (K : Matrix X X ℝ) (r : ℝ) (p : X → ℝ) : Prop :=
  0 < r ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ ∀ j, ∑ i, p i * K i j = r * p j

def normalizedPositiveMatrixStep (K : Matrix X X ℝ) (p : X → ℝ) (j : X) : ℝ :=
  (∑ i, p i * K i j) / (∑ k, ∑ i, p i * K i k)

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1

namespace Rhone.MarkovChain
open Finset
variable {A : Type*} [Fintype A]

def finiteArrayL1 (p q : A → ℝ) : ℝ := ∑ i, |p i - q i|

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.SamplingLaws.BinomialPoissonFilterLimit

namespace Rhone.MarkovChain
open Finset Filter Asymptotics
open scoped Topology

def poissonCountWeight (μ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.PoissonCountQSDUnique

namespace Rhone.MarkovChain
open Finset

def IsPoissonCountQSD (m : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ p 0 = 0 ∧ Summable p ∧ (∑' k, p k) = 1 ∧
    (Summable (fun k => p k * (k : ℝ))) ∧
    ∀ j, 0 < j → Summable (fun k => p k * poissonCountWeight (m * (k : ℝ)) j) ∧
      (∑' k, p k * poissonCountWeight (m * (k : ℝ)) j) = m * p j

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.OptimumEffectTransport

namespace Rhone.MarkovChain
open Finset Matrix
variable {A : Type*} [Fintype A] [DecidableEq A]

def optimumEffectMatrix (c : ℝ) (b : A → ℝ) (G : Matrix A A ℝ) :
    Matrix (Option A) (Option A) ℝ
  | none, none => c
  | none, some j => b j
  | some _, none => 0
  | some i, some j => G i j

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards

namespace Rhone.MarkovChain.HouseOfCards
open Finset

def redraw {A : Type*} (ν : A → ℝ) : Option A → ℝ
  | none => 0
  | some i => ν i

def fitness {A : Type*} (a : A → ℝ) (S : ℝ) : Option A → ℝ
  | none => 1
  | some i => Real.exp (-(a i)^2/(2*S))

noncomputable def optimumMass {A : Type*} [Fintype A]
    (ν a : A → ℝ) (S u : ℝ) : ℝ :=
  1-u*∑ i, ν i/(1-Real.exp (-(a i)^2/(2*S)))

noncomputable def equilibrium {A : Type*} [Fintype A]
    (ν a : A → ℝ) (S u : ℝ) : Option A → ℝ
  | none => optimumMass ν a S u
  | some i => u*ν i/(1-Real.exp (-(a i)^2/(2*S)))

noncomputable def mutationSelection {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ) (p : Option A → ℝ) (j : Option A) : ℝ :=
  ∑ i, p i*fitness a S i/(∑ k, p k*fitness a S k)*
    Rhone.Dynamics.MutationModels.pimTransition u (redraw ν) i j

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCardsMoments

namespace Rhone.MarkovChain.HouseOfCards
open Finset

def effect {A : Type*} (a : A → ℝ) : Option A → ℝ
  | none => 0
  | some i => a i

noncomputable def secondMoment {A : Type*} [Fintype A]
    (ν a : A → ℝ) (S u : ℝ) : ℝ :=
  ∑ i, equilibrium ν a S u i*(effect a i)^2

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.OptimumTail

namespace Rhone.MarkovChain.HouseOfCards
open Filter Finset
open scoped Topology

def inverseEffectSecondMoment {A : Type*} [Fintype A] (ν a : A → ℝ) : ℝ :=
  ∑ i, ν i / (a i)^2

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.GeometricTail

namespace Rhone.MarkovChain.HouseOfCards
open Finset Filter
open scoped Topology

def geometricEffectNormalizer (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), θ ^ j

def geometricRedraw (θ : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  θ ^ j.val / geometricEffectNormalizer θ n

def geometricEffect (b : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  b ^ j.val

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.FinitePopulation

namespace Rhone.MarkovChain.HouseOfCards
open Finset Matrix MeasureTheory
variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

abbrev CensusRoster (N : ℕ) (A : Type*) := Fin N → Option A

def censusFrequency (x : CensusRoster N A) (j : Option A) : ℝ :=
  (∑ i : Fin N, if x i = j then 1 else 0) / (N : ℝ)

variable (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

def optimumFree (N : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    Finset (CensusRoster N A) :=
  univ.filter fun x => ∀ i, x i ≠ none

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError

namespace Rhone.MarkovChain.HouseOfCards
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def censusCount (x : CensusRoster N A) (j : Option A) : ℕ :=
  (univ.filter fun i => x i = j).card

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.EffectFaceAttraction

namespace Rhone.MarkovChain.HouseOfCards
open Finset Matrix Filter
open scoped Topology
variable {A : Type*} [Fintype A] [DecidableEq A]

def effectFaceMatrix (ν a : A → ℝ) (S u : ℝ) : Matrix A A ℝ :=
  fun i j => fitness a S (some i) * Dynamics.MutationModels.pimTransition u ν i j

def effectFaceUpdate (ν a : A → ℝ) (S u : ℝ) (p : A → ℝ) : A → ℝ :=
  fun j => mutationSelection ν a S u (Option.elim' 0 p) (some j)

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.StationaryEmpiricalConvergence

namespace Rhone.MarkovChain.HouseOfCards
open Finset Filter Matrix
open scoped Topology
variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

abbrev EffectFrequency (A : Type*) [Fintype A] :=
  {p : A → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.CensusQuasiStationary

namespace Rhone.MarkovChain.HouseOfCards
open Finset Matrix Filter
open scoped Topology
variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

abbrev LiveCensus (N : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :=
  {x : CensusRoster N A // x ∈ (optimumFree N A)ᶜ}

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.HouseOfCards.SubcriticalMomentLimit

namespace Rhone.MarkovChain.HouseOfCards
open Filter Finset
open scoped Topology
variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

def censusQSDCountWeight (π : LiveCensus N A → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ univ.filter (fun x : LiveCensus N A => censusCount x.val none = j), π x

end Rhone.MarkovChain.HouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.GaussianHouseOfCards

namespace Rhone.MarkovChain.GaussianHouseOfCards
open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

def gaussianFitness (S : ℝ) (z : ℝ) : ℝ := Real.exp (-z^2/(2*S))

def gaussianHOCWeight (u k S : ℝ) (z : ℝ) : ℝ :=
  u/(1-k*gaussianFitness S z)

def gaussianHOCMass (u k S : ℝ) (T : ℝ≥0) : ℝ :=
  ∫ z, gaussianHOCWeight u k S z ∂ProbabilityTheory.gaussianReal 0 T

def gaussianHOCLaw (u k S : ℝ) (T : ℝ≥0) : MeasureTheory.Measure ℝ :=
  (ProbabilityTheory.gaussianReal 0 T).withDensity
    (fun z => ENNReal.ofReal (gaussianHOCWeight u k S z))

def gaussianHOCUpdate (u S : ℝ) (T : ℝ≥0)
    (μ : MeasureTheory.Measure ℝ) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (1-u) •
    ((ENNReal.ofReal (∫ z, gaussianFitness S z ∂μ))⁻¹ •
      μ.withDensity (fun z => ENNReal.ofReal (gaussianFitness S z))) +
    ENNReal.ofReal u • ProbabilityTheory.gaussianReal 0 T

def gaussianHOCVariance (u k S : ℝ) (T : ℝ≥0) : ℝ :=
  ∫ z, z^2 ∂gaussianHOCLaw u k S T

end Rhone.MarkovChain.GaussianHouseOfCards

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.DiploidGaussian.Lifecycle

namespace Rhone.MarkovChain.DiploidMarginalSelection
open MeasureTheory GaussianHouseOfCards
open scoped ENNReal

noncomputable def haploidTrait (n : ℕ) (a : Fin n → ℝ) : ℝ := ∑ i, a i

noncomputable def diploidGaussianViability (n : ℕ) (S : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianFitness S (haploidTrait n p.1 + haploidTrait n p.2))

end Rhone.MarkovChain.DiploidMarginalSelection

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.DiploidGaussian.IncrementLaw

namespace Rhone.MarkovChain.DiploidMarginalSelection
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def locusIncrementLaw (u : ℝ) (T : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (1-u) • Measure.dirac 0 + ENNReal.ofReal u • gaussianReal 0 T

noncomputable def mutationIncrementLaw (n : ℕ) (u : Fin n → ℝ)
    (T : Fin n → ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => locusIncrementLaw (u i) (T i))

noncomputable def gaussianIncrementMutation (n : ℕ) (u : Fin n → ℝ)
    (T : Fin n → ℝ≥0) (μ : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (μ.prod (mutationIncrementLaw n u T)).map (fun p => fun i => p.1 i+p.2 i)

noncomputable def diploidGaussianLifecycleUpdate (n : ℕ) (S : ℝ)
    (u : Fin n → ℝ) (T : Fin n → ℝ≥0)
    (μ : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  gaussianIncrementMutation n u T
    (Probability.DiploidMarginalSelection.mendelianGameteLaw n μ (diploidGaussianViability n S))

end Rhone.MarkovChain.DiploidMarginalSelection

clear_aux_proof_cache

set_main_module Palomar.HouseOfCardsPhaseTransition.Challenge

namespace Rhone.MarkovChain

open Finset Matrix

/-- Source: kingman1978_selection; buerger_hofbauer1994; burger2000. -/
theorem exists_optimumEffect_normalized_power_l1_le {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A]
    (G : Matrix A A ℝ) {r d : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw G r p)
    (hr : r ≤ 1) (hd : 0 < d) (hd₁ : d < 1)
    (hfloor : ∀ i j, d ≤ G i j) (hrow : ∀ i, ∑ j, G i j ≤ 1)
    (c u : ℝ) (hc : 0 < c) (hcr : c ≤ r) (hu : 0 < u)
    (ν : A → ℝ) (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) :
    ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧
      ∀ (f : Option A → ℝ), (∀ j, 0 ≤ f j) → (∑ j, f j = 1) → ∀ t : ℕ, 0 < t →
        finiteArrayL1 (normalizedPositiveMatrixStep
          (optimumEffectMatrix c (fun j => u * ν j) G ^ t) f) (Option.elim' 0 p) ≤
            H * (1 - d) ^ t + C / (t : ℝ) := by
  sorry

end Rhone.MarkovChain

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter Matrix
open scoped Topology

/-- Source: barton_turelli1987, p. 161, eq. (3.8b). -/
theorem equilibrium_stationary {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ) (hν : ∑ i, ν i = 1)
    (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hu : u < 1) :
    mutationSelection ν a S u (equilibrium ν a S u) = equilibrium ν a S u := by
  sorry

/-- Source: turelli1984, eq. (3.14), p. 152; barton_turelli1987, p. 161, eq. (3.8b). -/
theorem stationary_second_moment_bounds {A : Type*} [Fintype A]
    (ν a : A → ℝ) (S u : ℝ)
    (hν0 : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1)
    (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hu : 0 ≤ u) :
    2 * S * u ≤ secondMoment ν a S u ∧
      secondMoment ν a S u ≤ (2 * S + ∑ i, ν i * (a i) ^ 2) * u := by
  sorry

/-- Source: kingman1978_selection, eq. (4.12), p. 7; buerger_hofbauer1994; burger2000. -/
theorem tendsto_optimumMass_of_scaled_inverseEffectSecondMoment
    {A : ℕ → Type*} [∀ n, Fintype (A n)] (ν a : ∀ n, A n → ℝ)
    (S : ℝ) (hS : 0 < S) (u : ℕ → ℝ)
    (hν₀ : ∀ n i, 0 ≤ ν n i) (hν : ∀ n, ∑ i, ν n i = 1)
    (ha : ∀ n i, a n i ≠ 0) (hu : ∀ n, 0 ≤ u n)
    (hulim : Tendsto u atTop (𝓝 0))
    {L : ℝ} (hscaled : Tendsto (fun n => u n * inverseEffectSecondMoment (ν n) (a n))
      atTop (𝓝 L)) :
    Tendsto (fun n => optimumMass (ν n) (a n) S (u n)) atTop (𝓝 (1 - 2 * S * L)) := by
  sorry

/-- Source: kingman1978_selection, sec. 4–5, pp. 5–9; barton_turelli1987, p. 161, eq. (3.8b). -/
theorem exists_stationary_optimum_pos_iff {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ) (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1)
    (hS : 0 < S) (ha : ∀ i, a i ≠ 0) (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    (∃ p : Option A → ℝ, (∑ i, p i = 1) ∧ (∀ i, 0 ≤ p i) ∧ 0 < p none ∧
      mutationSelection ν a S u p = p) ↔ 0 < optimumMass ν a S u := by
  sorry

/-- Source: kingman1978_selection, sec. 4–5, pp. 5–9; buerger_hofbauer1994. -/
theorem tendsto_optimumMass_geometric_subcritical (θ b S : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hb : 0 < b) (h : θ < b ^ 2) (hS : 0 < S)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hulim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => optimumMass (geometricRedraw θ n) (geometricEffect b n) S (u n))
      atTop (𝓝 1) := by
  sorry

/-- Source: kingman1978_selection, sec. 4–5, pp. 5–9; buerger_hofbauer1994. -/
theorem tendsto_optimumMass_geometric_critical (b S : ℝ)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hS : 0 < S)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hulim : Tendsto u atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : Tendsto (fun n => u n * (n + 1 : ℝ)) atTop (𝓝 ℓ)) :
    Tendsto (fun n => optimumMass (geometricRedraw (b ^ 2) n) (geometricEffect b n) S (u n))
      atTop (𝓝 (1 - 2 * S * (ℓ * (1 - b ^ 2)))) := by
  sorry

/-- Source: kingman1978_selection, sec. 4–5, pp. 5–9; buerger_hofbauer1994. -/
theorem tendsto_optimumMass_geometric_supercritical (θ b S : ℝ)
    (hθ₁ : θ < 1) (hb : 0 < b) (h : b ^ 2 < θ) (hS : 0 < S)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hulim : Tendsto u atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : Tendsto (fun n => u n * (θ / b ^ 2) ^ (n + 1)) atTop (𝓝 ℓ)) :
    Tendsto (fun n => optimumMass (geometricRedraw θ n) (geometricEffect b n) S (u n))
      atTop (𝓝 (1 - 2 * S * (ℓ * ((1 - θ) / (θ / b ^ 2 - 1))))) := by
  sorry

/-- Source: kingman1978_selection, sec. 4–5, pp. 5–9; buerger_hofbauer1994; burger2000. -/
theorem effectFace_rate_ge_optimum_iff {A : Type*} [Fintype A] [DecidableEq A]
    (ν a : A → ℝ) (S u : ℝ)
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hν : ∑ j, ν j = 1)
    (hνpos : ∀ i, 0 < ν i) (ha : ∀ i, a i ≠ 0)
    {r : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u) r p) :
    1 - u ≤ r ↔ optimumMass ν a S u ≤ 0 := by
  sorry

section DeterministicTransport

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "D" => mutationSelection ν a S u
local notation "M" => optimumEffectMatrix (1 - u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

include hν in
/-- Source: kingman1978_selection, sec. 4–5, pp. 5–9; buerger_hofbauer1994. -/
theorem exists_full_iterate_l1_bound_of_optimum_pos
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) (hα : 0 < optimumMass ν a S u) (ε : ℝ) (hε : 0 < ε) :
    ∃ B θ : ℝ, 0 ≤ B ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (p : Option A → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j = 1) → ε ≤ p none →
        ∀ t : ℕ, finiteArrayL1 ((D^[t]) p) (equilibrium ν a S u) ≤ B * θ ^ t := by
  sorry

end DeterministicTransport

section DeterministicTransportFull

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "M" => optimumEffectMatrix (1-u) (fun j => u * ν j) (effectFaceMatrix ν a S u)

include hν₀ hν hu₀ hu₁ in
/-- Source: kingman1978_selection, eq. (1.2)–(1.3), p. 2; burger2000. -/
theorem mutationSelection_iterate_eq_optimumEffectPower
    (p : Option A → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1) (t : ℕ) :
    ((mutationSelection ν a S u)^[t]) p = normalizedPositiveMatrixStep ((M) ^ t) p := by
  sorry

end DeterministicTransportFull

end Rhone.MarkovChain.HouseOfCards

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
        finiteArrayL1 (fun i => censusFrequency x (some i)) p.val) atTop (𝓝 0) := by
  sorry

/-- Source: ewens2004; burger2000. -/
theorem existsUnique_census_quasiStationary {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ν a : A → ℝ) (S u : ℝ) (hN : 0 < N)
    (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i) :
    ∃! z : ℝ × (LiveCensus N A → ℝ),
      IsPositiveMatrixEigenlaw (liveCensusKilledMatrix ν a S u) z.1 z.2 := by
  sorry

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
      finiteArrayL1 (censusFrequency x.val) (equilibrium ν a S u)) atTop (𝓝 0) := by
  sorry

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
        finiteArrayL1 (censusFrequency x.val) (Option.elim' 0 p)) atTop (𝓝 0) := by
  sorry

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
      Tendsto ρ atTop (𝓝 ((1 - u) / r)) := by
  sorry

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
          atTop (𝓝 (∑' j, ζ j * (j : ℝ) ^ k)) := by
  sorry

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
          V * ((n + 1 : ℕ) : ℝ) := by
  sorry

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
    ∃ c : ℝ, 0 < c ∧ ∀ n, c / Real.sqrt (((n + 1 : ℕ) : ℝ)) ≤ 1 - ρ n := by
  sorry

end Rhone.Palomar.HouseOfCardsPhaseTransition

namespace Rhone.MarkovChain.GaussianHouseOfCards

open ProbabilityTheory MeasureTheory Filter
open scoped ENNReal NNReal Topology

/--
Source: kingman1978_selection, sec. 3, eq. (3.3)–(3.5), (3.8)–(3.9), pp. 4–5; turelli1984, p. 150,
eq. (3.2a)–(3.2b); barton_turelli1987, pp. 158, 163. -/
theorem gaussian_hoc_normalizer_exists_unique
    (u S : ℝ) (T : ℝ≥0) (hu0 : 0 < u) (hu1 : u < 1)
    (hS : 0 < S) (hT : 0 < T) :
    ∃! k : ℝ, 1 - u < k ∧ k < 1 ∧ gaussianHOCMass u k S T = 1 := by
  sorry

/-- Source: turelli1984, eq. (3.1)–(3.2b), pp. 149–150; barton_turelli1987, pp. 158, 163. -/
theorem gaussian_hoc_stationary_law
    (u k S : ℝ) (T : ℝ≥0) (hu0 : 0 < u) (hu1 : u < 1)
    (hS : 0 < S) (hT : 0 < T) (hk0 : 1 - u < k) (hk1 : k < 1)
    (hmass : gaussianHOCMass u k S T = 1) :
    MeasureTheory.IsProbabilityMeasure (gaussianHOCLaw u k S T) ∧
      gaussianHOCUpdate u S T (gaussianHOCLaw u k S T) = gaussianHOCLaw u k S T := by
  sorry

/-- Source: turelli1984, pp. 150–151; barton_turelli1987, pp. 158, 163. -/
theorem gaussian_hoc_mean_zero
    (u k S : ℝ) (T : ℝ≥0) (hu : 0 < u)
    (hk0 : 0 < k) (hk1 : k < 1) (hS : 0 < S) :
    (∫ z, z ∂gaussianHOCLaw u k S T) = 0 := by
  sorry

/-- Source: turelli1984, eq. (3.8), (3.14), pp. 151–152; barton_turelli1987, pp. 158, 163. -/
theorem gaussian_hoc_joint_rare_mutation_small_effect_limit
    (S : ℝ) (hS : 0 < S) (u k : ℕ → ℝ) (T : ℕ → ℝ≥0)
    (hu0 : ∀ n, 0 < u n) (hu1 : ∀ n, u n < 1)
    (hT : ∀ n, 0 < T n) (hk0 : ∀ n, 1 - u n < k n) (hk1 : ∀ n, k n < 1)
    (hmass : ∀ n, gaussianHOCMass (u n) (k n) S (T n) = 1)
    (hsmall : Filter.Tendsto (fun n => (T n : ℝ) / S) Filter.atTop (nhds 0))
    (hrare : Filter.Tendsto (fun n => u n * S / (T n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => gaussianHOCVariance (u n) (k n) S (T n) / (2 * S * u n))
      Filter.atTop (nhds 1) := by
  sorry

end Rhone.MarkovChain.GaussianHouseOfCards

namespace Rhone.MarkovChain.DiploidMarginalSelection

open MeasureTheory ProbabilityTheory GaussianHouseOfCards
open scoped ENNReal NNReal

/-- Source: lande1975; turelli1984; barton_turelli1987. -/
theorem diploidGaussianViability_marginal_error (n : ℕ) (S : ℝ) (hS : 0 < S)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hab : Integrable (fun b => |haploidTrait n b|) μ)
    (hb2 : Integrable (fun b => (haploidTrait n b) ^ 2) μ) (a : Fin n → ℝ) :
    |(Probability.DiploidMarginalSelection.marginalViability μ (diploidGaussianViability n S)
        a).toReal -
      gaussianFitness S (haploidTrait n a)| ≤
    (|haploidTrait n a| * (∫ b, |haploidTrait n b| ∂μ) +
      (∫ b, (haploidTrait n b) ^ 2 ∂μ) / 2) / S := by
  sorry

/-- Source: lande1975; turelli1984; barton_turelli1987. -/
theorem diploidGaussianViability_relative_cost_error (n : ℕ) (S : ℝ) (hS : 0 < S)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hsym : μ.map (fun a => -a) = μ)
    (h2 : ∀ i, Integrable (fun a => (a i) ^ 2) μ) (a : Fin n → ℝ)
    (ha0 : 0 < (haploidTrait n a) ^ 2) (haS : (haploidTrait n a) ^ 2 ≤ 2 * S) :
    |(1 - (Probability.DiploidMarginalSelection.marginalViability μ (diploidGaussianViability n S)
        a).toReal /
        (Probability.DiploidMarginalSelection.marginalViability μ (diploidGaussianViability n S)
            0).toReal) /
        (1 - GaussianHouseOfCards.gaussianFitness S (haploidTrait n a)) - 1| ≤
      2 * (∫ b, (haploidTrait n b) ^ 2 ∂μ) /
        (S * (Probability.DiploidMarginalSelection.marginalViability μ (diploidGaussianViability n S)
            0).toReal) := by
  sorry

/-- Source: kimura1965_continuum; lande1975; turelli1984; burger2000. -/
theorem diploidGaussianLifecycleUpdate_diagonal_covariance (n : ℕ) (S : ℝ) (hS : 0 < S)
    (u : Fin n → ℝ) (T : Fin n → ℝ≥0) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h2 : ∀ i, Integrable (fun a => (a i) ^ 2) μ)
    (i : Fin n) :
    ProbabilityTheory.covariance (fun a => a i) (fun a => a i)
      (diploidGaussianLifecycleUpdate n S u T μ) =
    ProbabilityTheory.covariance (fun a => a i) (fun a => a i)
      (Probability.DiploidMarginalSelection.mendelianGameteLaw n μ (diploidGaussianViability n S)) +
          u i * (T i : ℝ) := by
  sorry

end Rhone.MarkovChain.DiploidMarginalSelection
