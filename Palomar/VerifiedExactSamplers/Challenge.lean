/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Tactic

/-! # Verified exact samplers: fair-bit Bernoulli, rejection, dyadic limits, and alias tables -/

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
set_main_module Rhone.Computation.Samplers.SamplerLimitProof

section SamplerLimit

open Filter Finset
open scoped Topology
namespace Rhone.Computation.SamplerLimit

noncomputable def finiteTrueMass (bits : ℕ) (p : ℝ) : ℝ :=
  (⌊p * (2 : ℝ) ^ bits⌋₊ : ℝ) / (2 : ℝ) ^ bits

noncomputable def trueTickets (bits : ℕ) (p : ℝ) : Finset ℕ :=
  (range (2 ^ bits)).filter (fun ticket => (ticket : ℝ) + 1 ≤ p * (2 : ℝ) ^ bits)

end Rhone.Computation.SamplerLimit

end SamplerLimit

clear_aux_proof_cache
set_main_module Rhone.Computation.Samplers.FairBitBernoulliProof

section FairBitBernoulli

open MeasureTheory Filter Finset
open scoped Topology
namespace Rhone.Computation.FairPrefix

structure Source (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  ticket : ℕ → Ω → ℕ
  bounded : ∀ n ω, ticket n ω < 2 ^ n
  lower : ∀ n ω, 2 * ticket n ω ≤ ticket (n + 1) ω
  upper : ∀ n ω, ticket (n + 1) ω ≤ 2 * ticket n ω + 1
  uniform : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
    μ {ω | ticket n ω ∈ s} = ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)

noncomputable def successAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) : Set Ω :=
  {ω | source.ticket n ω ∈ SamplerLimit.trueTickets n p}

noncomputable def ambiguousTickets (bits : ℕ) (p : ℝ) : Finset ℕ :=
  (range (2 ^ bits)).filter
    (fun ticket => (ticket : ℝ) < p * (2 : ℝ) ^ bits ∧
      p * (2 : ℝ) ^ bits < ticket + 1)

noncomputable def failureAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) : Set Ω :=
  {ω | p * (2 : ℝ) ^ n ≤ source.ticket n ω}

def binaryTicket (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * binaryTicket bits n + if bits n then 1 else 0

theorem binaryTicket_bounded (bits : ℕ → Bool) (n : ℕ) :
    binaryTicket bits n < 2 ^ n := by
  induction n with
  | zero => simp [binaryTicket]
  | succ n ih =>
    simp only [binaryTicket, pow_succ]
    split <;> omega

def bitsSource (μ : Measure (ℕ → Bool))
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) : Source (ℕ → Bool) μ where
  ticket := fun n bits => binaryTicket bits n
  bounded := fun n bits => binaryTicket_bounded bits n
  lower := by intro n bits; simp only [binaryTicket]; split <;> omega
  upper := by intro n bits; simp only [binaryTicket]; split <;> omega
  uniform := hfair

/-- Eventual Bernoulli acceptance probability equals `p` for any uniform prefix source. -/
theorem eventual_success_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ (⋃ n, successAt source p n) = ENNReal.ofReal p := by
  sorry

/-- Almost-sure termination of prefix comparison for any uniform prefix source. -/
theorem never_decides_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) :
    μ {ω | ∀ n, ω ∉ successAt source p n ∧ ω ∉ failureAt source p n} = 0 := by
  sorry

/-- Exact Bernoulli acceptance mass `p` from an ideal fair-bit stream. -/
theorem fair_bits_bernoulli {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ (⋃ n, successAt (bitsSource μ hfair) p n) = ENNReal.ofReal p := by
  sorry

/-- Almost-sure termination of ideal fair-bit Bernoulli sampling. -/
theorem fair_bits_bernoulli_terminates {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) :
    μ {bits | ∀ n, bits ∉ successAt (bitsSource μ hfair) p n ∧
      bits ∉ failureAt (bitsSource μ hfair) p n} = 0 := by
  sorry

end Rhone.Computation.FairPrefix

end FairBitBernoulli

clear_aux_proof_cache
set_main_module Rhone.Computation.Samplers.FairBitCostProof

section FairBitCost

open MeasureTheory Filter Finset
open scoped Topology
namespace Rhone.Computation.FairPrefix

noncomputable def unresolvedAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (n : ℕ) : Set Ω :=
  {ω | source.ticket n ω ∈ ambiguousTickets n p}

noncomputable def bitCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ) (ω : Ω) : ENNReal :=
  ∑' n, (unresolvedAt source p n).indicator (fun _ => 1) ω

/-- Expected bit cost of Knuth–Yao fair-prefix Bernoulli comparison is at most 2. -/
theorem expected_bitCost_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (source : Source Ω μ) (p : ℝ)
    (hm : ∀ n, MeasurableSet (unresolvedAt source p n)) :
    ∫⁻ ω, bitCost source p ω ∂μ ≤ 2 := by
  sorry

/-- Expected bit cost under an ideal fair-bit stream is at most 2. -/
theorem fair_bits_expected_cost {μ : Measure (ℕ → Bool)}
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) :
    ∫⁻ bits, bitCost (bitsSource μ hfair) p bits ∂μ ≤ 2 := by
  sorry

end Rhone.Computation.FairPrefix

end FairBitCost

clear_aux_proof_cache
set_main_module Rhone.Computation.Samplers.FairBitOutputProof

section FairBitOutput

open MeasureTheory ProbabilityTheory Finset
namespace Rhone.Computation.FairPrefix

noncomputable def output (μ : Measure (ℕ → Bool))
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : ℝ) : (ℕ → Bool) → ℕ :=
  (⋃ n, successAt (bitsSource μ hfair) p n).indicator (fun _ => 1)

/-- The ideal fair-bit Bernoulli output has exact Mathlib `bernoulliMeasure 1 0 p` law. -/
theorem output_hasLaw {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    (hfair : ∀ n (s : Finset ℕ), s ⊆ range (2 ^ n) →
      μ {bits | binaryTicket bits n ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (2 : ℝ) ^ n)) (p : Set.Icc (0 : ℝ) 1) :
    HasLaw (output μ hfair p) (bernoulliMeasure (1 : ℕ) 0 p) μ := by
  sorry

end Rhone.Computation.FairPrefix

end FairBitOutput

clear_aux_proof_cache
set_main_module Rhone.Computation.Samplers.AliasSamplerProof

section AliasSampler

open Finset
namespace Rhone.Computation.AliasSampler

def outputMass {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (j : Fin n) : ℕ :=
  ∑ i, ((if i = j then threshold i else 0) +
    (if alternative i = j then total - threshold i else 0))

def check {n : ℕ} (total : ℕ) (weights threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) : Bool :=
  decide (0 < n ∧ 0 < total ∧ (∀ i, threshold i ≤ total) ∧
    (∑ i, weights i) = total ∧ ∀ j, outputMass total threshold alternative j = n * weights j)

def columnLaw {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (j : Fin n) : ℚ :=
  (∑ i, ((if i = j then (threshold i : ℚ) / total else 0) +
    (if alternative i = j then 1 - (threshold i : ℚ) / total else 0))) / n

/-- Two-stage rational alias column law equals normalized integer `outputMass`. -/
theorem columnLaw_eq_mass {n : ℕ} (total : ℕ) (threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (htotal : 0 < total)
    (hbound : ∀ i, threshold i ≤ total) (j : Fin n) :
    columnLaw total threshold alternative j =
      (outputMass total threshold alternative j : ℚ) / ((n : ℚ) * total) := by
  sorry

/-- Soundness of the executable integer alias table checker for normalized output mass. -/
theorem check_output_law {n : ℕ} (total : ℕ) (weights threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (h : check total weights threshold alternative = true)
    (j : Fin n) :
    (outputMass total threshold alternative j : ℚ) / ((n : ℚ) * total) =
      (weights j : ℚ) / total := by
  sorry

/-- Soundness of the executable integer alias table checker for the rational column law. -/
theorem check_column_law {n : ℕ} (total : ℕ) (weights threshold : Fin n → ℕ)
    (alternative : Fin n → Fin n) (h : check total weights threshold alternative = true)
    (j : Fin n) :
    columnLaw total threshold alternative j = (weights j : ℚ) / total := by
  sorry

end Rhone.Computation.AliasSampler

end AliasSampler

set_main_module Palomar.VerifiedExactSamplers.Challenge
