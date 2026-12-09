/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

/-!
# Evolutionary statistical mechanics, Schnakenberg entropy production, and fitness flux
-/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

clear_aux_proof_cache
set_main_module Rhone.Statistics.EvolutionaryStatisticalMechanics

namespace Rhone.Statistics.EvolutionaryStatMech

section SellaHirshStatMech

noncomputable def meanFitness {K : ℕ} (F p : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * F i

noncomputable def shannonEntropy {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  - ∑ i : Fin K, p i * Real.log (p i)

noncomputable def simplexKL {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * Real.log (p i / q i)

noncomputable def boltzmannZ {K : ℕ} (ν : ℝ) (F : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, Real.exp (ν * F i)

noncomputable def boltzmannLaw {K : ℕ} (ν : ℝ) (F : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.exp (ν * F i) / boltzmannZ ν F

noncomputable def freeFitness {K : ℕ} (ν : ℝ) (F p : Fin K → ℝ) : ℝ :=
  meanFitness F p + shannonEntropy p / ν

noncomputable def substRate {K : ℕ} (μ π : Fin K → Fin K → ℝ) (i j : Fin K) : ℝ :=
  μ i j * π i j

noncomputable def schnakenbergRate {K : ℕ} (Q : Fin K → Fin K → ℝ) (p : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j : Fin K,
    (p i * Q i j - p j * Q j i) * Real.log ((p i * Q i j) / (p j * Q j i))

noncomputable def moranFixProb (N : ℕ) (wI wJ : ℝ) : ℝ :=
  if wI = wJ then 1 / (N : ℝ) else (1 - wI / wJ) / (1 - (wI / wJ) ^ N)

noncomputable def kimuraFixProb (ν dF : ℝ) : ℝ :=
  if dF = 0 then 1 / ν else dF / (1 - Real.exp (-ν * dF))

theorem moranFixProb_ratio {N : ℕ} (hN : 1 ≤ N) {wI wJ : ℝ} (hwI : 0 < wI) (hwJ : 0 < wJ) :
    moranFixProb N wI wJ =
      Real.exp (((N : ℝ) - 1) * (Real.log wJ - Real.log wI)) * moranFixProb N wJ wI := by
  sorry

theorem kimuraFixProb_ratio {ν : ℝ} (dF : ℝ) :
    kimuraFixProb ν dF = Real.exp (ν * dF) * kimuraFixProb ν (-dF) := by
  sorry

theorem sellaHirsh_detailed_balance {K : ℕ} (ν : ℝ) (F : Fin K → ℝ)
    (μ π : Fin K → Fin K → ℝ)
    (hμ : ∀ i j, μ i j = μ j i)
    (hπ : ∀ i j, π i j = Real.exp (ν * (F j - F i)) * π j i)
    (i j : Fin K) :
    boltzmannLaw ν F i * substRate μ π i j = boltzmannLaw ν F j * substRate μ π j i := by
  sorry

theorem sellaHirsh_stationary {K : ℕ} (ν : ℝ) (F : Fin K → ℝ)
    (μ π : Fin K → Fin K → ℝ)
    (hμ : ∀ i j, μ i j = μ j i)
    (hπ : ∀ i j, π i j = Real.exp (ν * (F j - F i)) * π j i)
    (i : Fin K) :
    ∑ j : Fin K,
      (boltzmannLaw ν F j * substRate μ π j i - boltzmannLaw ν F i * substRate μ π i j) = 0 := by
  sorry

theorem freeFitness_boltzmann {K : ℕ} [NeZero K] {ν : ℝ} (hν : ν ≠ 0) (F : Fin K → ℝ) :
    freeFitness ν F (boltzmannLaw ν F) = Real.log (boltzmannZ ν F) / ν := by
  sorry

theorem freeFitness_gap_eq_kl_div {K : ℕ} [NeZero K] {ν : ℝ} (hν : ν ≠ 0)
    (F : Fin K → ℝ) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin K, p i = 1) :
    freeFitness ν F (boltzmannLaw ν F) - freeFitness ν F p =
      simplexKL p (boltzmannLaw ν F) / ν := by
  sorry

theorem sellaHirsh_freeFitness_unique_maximizer {K : ℕ} [NeZero K] {ν : ℝ} (hν : 0 < ν)
    (F : Fin K → ℝ) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin K, p i = 1) :
    freeFitness ν F p ≤ freeFitness ν F (boltzmannLaw ν F) ∧
      (freeFitness ν F p = freeFitness ν F (boltzmannLaw ν F) ↔ p = boltzmannLaw ν F) := by
  sorry

theorem schnakenbergRate_nonneg {K : ℕ} {Q : Fin K → Fin K → ℝ} {p : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsupp : ∀ i j, Q i j = 0 ↔ Q j i = 0) :
    0 ≤ schnakenbergRate Q p := by
  sorry

theorem schnakenbergRate_pos_of_flux_ne {K : ℕ} {Q : Fin K → Fin K → ℝ} {p : Fin K → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsupp : ∀ i j, Q i j = 0 ↔ Q j i = 0)
    (hne : ∃ i j, p i * Q i j ≠ p j * Q j i) :
    0 < schnakenbergRate Q p := by
  sorry

theorem hasDerivAt_freeFitness_eq_schnakenberg {K : ℕ} [NeZero K] {ν : ℝ} (hν : ν ≠ 0)
    (F : Fin K → ℝ) {p : ℝ → Fin K → ℝ} {t : ℝ} {Q : Fin K → Fin K → ℝ}
    (hp : ∀ i, 0 < p t i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i)
    (hderiv : ∀ i, HasDerivAt (fun s => p s i)
      (∑ j : Fin K, (p t j * Q j i - p t i * Q i j)) t) :
    HasDerivAt (fun s => freeFitness ν F (p s)) (schnakenbergRate Q (p t) / ν) t := by
  sorry

theorem hasDerivAt_freeFitness_nonneg {K : ℕ} [NeZero K] {ν : ℝ} (hν : 0 < ν)
    (F : Fin K → ℝ) {p : ℝ → Fin K → ℝ} {t : ℝ} {Q : Fin K → Fin K → ℝ}
    (hp : ∀ i, 0 < p t i) (hQ : ∀ i j, 0 ≤ Q i j)
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i)
    (hderiv : ∀ i, HasDerivAt (fun s => p s i)
      (∑ j : Fin K, (p t j * Q j i - p t i * Q i j)) t) :
    0 ≤ deriv (fun s => freeFitness ν F (p s)) t := by
  sorry

theorem hasDerivAt_freeFitness_pos_of_irreducible {K : ℕ} [NeZero K] {ν : ℝ} (hν : 0 < ν)
    (F : Fin K → ℝ) {p : ℝ → Fin K → ℝ} {t : ℝ} {Q : Fin K → Fin K → ℝ}
    (hp : ∀ i, 0 < p t i) (hp1 : ∑ i : Fin K, p t i = 1)
    (hQ : ∀ i j, 0 ≤ Q i j) (hQpos : ∀ i j, i ≠ j → 0 < Q i j)
    (hdb : ∀ i j, boltzmannLaw ν F i * Q i j = boltzmannLaw ν F j * Q j i)
    (hderiv : ∀ i, HasDerivAt (fun s => p s i)
      (∑ j : Fin K, (p t j * Q j i - p t i * Q i j)) t)
    (hne : p t ≠ boltzmannLaw ν F) :
    0 < deriv (fun s => freeFitness ν F (p s)) t := by
  sorry

end SellaHirshStatMech

section MustonenLassigFlux

open Finset
open scoped BigOperators

noncomputable def forwardPathProb {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  p0 (γ 0) * ∏ t : Fin T, M t (γ t.castSucc) (γ t.succ)

noncomputable def reversePathProb {K T : ℕ} (qT : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  qT (γ (Fin.last T)) * ∏ t : Fin T, M t (γ t.succ) (γ t.castSucc)

noncomputable def terminalLaw {K T : ℕ} (p0 : Fin K → ℝ)
    (M : Fin T → Fin K → Fin K → ℝ) (j : Fin K) : ℝ :=
  ∑ γ : Fin (T + 1) → Fin K, if γ (Fin.last T) = j then forwardPathProb p0 M γ else 0

noncomputable def fitnessFlux {K T : ℕ} (ν : ℝ)
    (F : Fin T → Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  ∑ t : Fin T, ν * (F t (γ t.succ) - F t (γ t.castSucc))

noncomputable def totalEvoEntropyProd {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (γ : Fin (T + 1) → Fin K) : ℝ :=
  Real.log (p0 (γ 0) / qT (γ (Fin.last T))) + fitnessFlux ν F γ

noncomputable def meanFitnessFlux {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ) : ℝ :=
  ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * fitnessFlux ν F γ

noncomputable def meanTotalEvoEntropyProd {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ) : ℝ :=
  ∑ γ : Fin (T + 1) → Fin K, forwardPathProb p0 M γ * totalEvoEntropyProd ν F p0 qT γ

theorem path_detailed_fluctuation {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ) (γ : Fin (T + 1) → Fin K)
    (hp0 : ∀ i, 0 < p0 i) (hqT : ∀ i, 0 < qT i)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) =
      reversePathProb qT M γ := by
  sorry

theorem mustonenLassig_fluctuation_theorem {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hqT : ∀ i, 0 < qT i)
    (hqT_sum : ∑ i : Fin K, qT i = 1) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    ∑ γ : Fin (T + 1) → Fin K,
      forwardPathProb p0 M γ * Real.exp (- totalEvoEntropyProd ν F p0 qT γ) = 1 := by
  sorry

theorem mustonenLassig_second_law {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hp0_sum : ∑ i : Fin K, p0 i = 1)
    (hqT : ∀ i, 0 < qT i) (hqT_sum : ∑ i : Fin K, qT i = 1)
    (hM_nonneg : ∀ t i j, 0 ≤ M t i j) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    0 ≤ meanTotalEvoEntropyProd ν F p0 qT M := by
  sorry

theorem mustonenLassig_strict_pos_of_irreversible {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hp0_sum : ∑ i : Fin K, p0 i = 1)
    (hqT : ∀ i, 0 < qT i) (hqT_sum : ∑ i : Fin K, qT i = 1)
    (hM_nonneg : ∀ t i j, 0 ≤ M t i j) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i)
    (hirr : ∃ γ : Fin (T + 1) → Fin K,
      0 < forwardPathProb p0 M γ ∧ forwardPathProb p0 M γ ≠ reversePathProb qT M γ) :
    0 < meanTotalEvoEntropyProd ν F p0 qT M := by
  sorry

theorem meanTotalEvoEntropyProd_eq_pathKL {K T : ℕ} (ν : ℝ) (F : Fin T → Fin K → ℝ)
    (p0 qT : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hqT : ∀ i, 0 < qT i)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i)
    (hrev_pos : ∀ γ : Fin (T + 1) → Fin K, 0 < reversePathProb qT M γ) :
    meanTotalEvoEntropyProd ν F p0 qT M =
      ∑ γ : Fin (T + 1) → Fin K,
        forwardPathProb p0 M γ * Real.log (forwardPathProb p0 M γ / reversePathProb qT M γ) := by
  sorry

theorem meanTotalEvoEntropyProd_eq_delta_entropy_add_flux {K T : ℕ} (ν : ℝ)
    (F : Fin T → Fin K → ℝ) (p0 : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hpT : ∀ j, 0 < terminalLaw p0 M j)
    (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1) :
    meanTotalEvoEntropyProd ν F p0 (terminalLaw p0 M) M =
      (shannonEntropy (terminalLaw p0 M) - shannonEntropy p0) + meanFitnessFlux ν F p0 M := by
  sorry

theorem mustonenLassig_entropy_plus_flux_nonneg {K T : ℕ} (ν : ℝ)
    (F : Fin T → Fin K → ℝ) (p0 : Fin K → ℝ) (M : Fin T → Fin K → Fin K → ℝ)
    (hp0 : ∀ i, 0 < p0 i) (hp0_sum : ∑ i : Fin K, p0 i = 1)
    (hpT : ∀ j, 0 < terminalLaw p0 M j)
    (hM_nonneg : ∀ t i j, 0 ≤ M t i j) (hM_sum : ∀ t i, ∑ j : Fin K, M t i j = 1)
    (hdb : ∀ t i j, M t i j = Real.exp (ν * (F t j - F t i)) * M t j i) :
    0 ≤ (shannonEntropy (terminalLaw p0 M) - shannonEntropy p0) + meanFitnessFlux ν F p0 M := by
  sorry

end MustonenLassigFlux

end Rhone.Statistics.EvolutionaryStatMech

set_main_module Palomar.EvolutionaryStatMechAndSchnakenberg.Challenge
