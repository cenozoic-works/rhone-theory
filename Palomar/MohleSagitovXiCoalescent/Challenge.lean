/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # Möhle–Sagitov criterion for the coalescent limits of Cannings models -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

-- namespaces opened by the copied modules
namespace Rhone.Coalescent.ExchangeablePartition
end Rhone.Coalescent.ExchangeablePartition
namespace Rhone.Coalescent.MohleSagitov.XiExpansion
end Rhone.Coalescent.MohleSagitov.XiExpansion
namespace Rhone.Combinatorics
end Rhone.Combinatorics
namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
end Rhone.MarkovChain.External.RandomTrees.Skorokhod

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Cannings
namespace Rhone.MarkovChain
open Finset
structure CanningsModel (N : ℕ) (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  ν : Ω → Fin N → ℕ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1
  sum_ν : ∀ ω, ∑ k, ν ω k = N
  exchangeable : ∀ (σ : Equiv.Perm (Fin N)) (f : (Fin N → ℕ) → ℝ),
    ∑ ω, w ω * f (fun k => ν ω (σ k)) = ∑ ω, w ω * f (ν ω)
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Coalescent.CanningsAncestral
namespace Rhone.Coalescent
open Finset Rhone.Combinatorics MarkovChain
section Partitions
variable {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [DecidableEq β]
def kerPartition (f : α → β) : Finpartition (univ : Finset α) :=
  haveI : DecidableRel (Setoid.ker f).r := fun a b => inferInstanceAs (Decidable (f a = f b))
  Finpartition.ofSetoid (Setoid.ker f)
variable {π : Finpartition (univ : Finset α)}
def blockOf (π : Finpartition (univ : Finset α)) (a : α) : {B // B ∈ π.parts} :=
  ⟨π.part a, π.part_mem.2 (mem_univ a)⟩
variable (g : {B // B ∈ π.parts} → β)
end Partitions
end Rhone.Coalescent
namespace Rhone.MarkovChain.CanningsModel
open Finset Coalescent Rhone.Combinatorics
variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
abbrev Child (ω : Ω) : Type := Σ p : Fin N, Fin (M.ν ω p)

noncomputable def pairCoalProb : ℝ :=
  (∑ ω, M.w ω * ∑ p, ((M.ν ω p).descFactorial 2 : ℝ)) / ((N : ℝ) * (N - 1))
variable {α : Type*} [Fintype α] [DecidableEq α]
def parentPartition (ω : Ω) (π : Finpartition (univ : Finset α))
    (e : {B // B ∈ π.parts} ↪ M.Child ω) : Finpartition (univ : Finset α) :=
  kerPartition fun i => (e (blockOf π i)).1

variable (α) in
noncomputable def ancestralMatrix :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ := fun π σ =>
  ∑ ω, M.w ω * ((univ.filter fun e : {B // B ∈ π.parts} ↪ M.Child ω =>
    M.parentPartition ω π e = σ).card : ℝ) / (N.descFactorial π.parts.card : ℝ)
end Rhone.MarkovChain.CanningsModel

clear_aux_proof_cache
set_main_module Rhone.Coalescent.MohleSagitov.MomentUniqueness
noncomputable section
namespace Rhone.Coalescent.MohleSagitov
open MeasureTheory Finset Set
open scoped Topology
abbrev FiniteCoalescentSimplex (r : ℕ) :=
  {x : Fin r → Icc (0 : ℝ) 1 // ∑ i, (x i : ℝ) ≤ 1}

instance finiteCoalescentSimplex_compact (r : ℕ) : CompactSpace (FiniteCoalescentSimplex r) :=
  isCompact_iff_compactSpace.mp
    ((isClosed_le (continuous_finsetSum _ (fun i _ =>
      continuous_subtype_val.comp (continuous_apply i))) continuous_const).isCompact)

def simplexCoordinate {r : ℕ} (i : Fin r) : C(FiniteCoalescentSimplex r, ℝ) :=
  ⟨fun x => x.val i, continuous_subtype_val.comp
    ((continuous_apply i).comp continuous_subtype_val)⟩
end Rhone.Coalescent.MohleSagitov
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.MohleSagitov.Profiles
namespace Rhone.MarkovChain.CanningsModel
open Finset Filter Topology Rhone.Coalescent.MohleSagitov
variable {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
noncomputable def canonicalFactorialMoment {r : ℕ} (b : Fin r → ℕ) : ℝ :=
  if h : r ≤ N then
    ∑ ω, M.w ω * ∏ i : Fin r, ((M.ν ω (Fin.castLE h i)).descFactorial (b i) : ℝ)
  else 0
end Rhone.MarkovChain.CanningsModel

clear_aux_proof_cache
set_main_module Rhone.Coalescent.MohleSagitov.OffspringMeasures
namespace Rhone.Coalescent.MohleSagitov
open MeasureTheory Finset
open scoped NNReal ENNReal
variable {N r : ℕ} {Ω : Type*} [Fintype Ω]
noncomputable def offspringSimplexPoint (M : Rhone.MarkovChain.CanningsModel N Ω)
    (hr : r ≤ N) (hN : 0 < N) (ω : Ω) : FiniteCoalescentSimplex r := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun i => ⟨(M.ν ω (Fin.castLE hr i) : ℝ) / N, div_nonneg (by positivity) hNr.le,
    (div_le_one hNr).mpr (Nat.cast_le.mpr ((single_le_sum (f := M.ν ω) (fun _ _ => Nat.zero_le _)
      (mem_univ _)).trans_eq (M.sum_ν ω)))⟩, ?_⟩
  change (∑ i : Fin r, (M.ν ω (Fin.castLE hr i) : ℝ) / N) ≤ 1
  rw [← Finset.sum_div]
  apply (div_le_one hNr).mpr
  have hsum : ∑ i : Fin r, M.ν ω (Fin.castLE hr i) ≤ N := by
    calc
      _ ≤ ∑ i : Fin N, M.ν ω i := by
        rw [← Finset.sum_image (fun i _ j _ h => Fin.castLE_injective hr h)]
        exact Finset.sum_le_sum_of_subset (subset_univ _)
      _ = N := M.sum_ν ω
  exact_mod_cast hsum
end Rhone.Coalescent.MohleSagitov

clear_aux_proof_cache
set_main_module Rhone.Coalescent.MohleSagitov.OffspringTails
namespace Rhone.Coalescent.MohleSagitov
open MeasureTheory Finset Filter Topology Rhone.MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
def offspringUpperOrthant {r : ℕ} (x : Fin r → ℝ) : Set (FiniteCoalescentSimplex r) :=
  {y | ∀ i, x i < simplexCoordinate i y}

def offspringTailProbability {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N) (x : Fin r → ℝ) : ℝ := by
  classical
  exact ∑ ω, if offspringSimplexPoint M hr hN ω ∈ offspringUpperOrthant x then M.w ω else 0

def offspringTailProbabilitySequence {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ} (x : Fin r → ℝ) (N : ℕ) : ℝ :=
  if h : r ≤ N ∧ 0 < N then offspringTailProbability (M N) h.1 h.2 x else 0
end
end Rhone.Coalescent.MohleSagitov

clear_aux_proof_cache

set_main_module Palomar.MohleSagitovXiCoalescent.Challenge

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter MeasureTheory Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open Rhone.Coalescent.MohleSagitov Rhone.Combinatorics
open External.RandomTrees.Skorokhod
open scoped NNReal

section FinSampleCriterion

/-- Source: mohle_sagitov2001, Thm. 2.1, eq. (8), (16), pp. 1549–1551. -/
theorem orderedCentralMoment_limits_iff_finSampleGeneratorLimits
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) :
    (∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L)) ↔
    ∀ n : ℕ, ∃ Q : Matrix (Finpartition (univ : Finset (Fin n)))
        (Finpartition (univ : Finset (Fin n))) ℝ,
      Tendsto (fun N => fun π σ =>
        ((M N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 Q) := by
  sorry

end FinSampleCriterion

end Rhone.MarkovChain.CanningsModel

noncomputable section

namespace Rhone.Coalescent.MohleSagitov.IntegralRates

open MeasureTheory ProbabilityTheory Finset Filter Topology Rhone.Combinatorics Rhone.MarkovChain
open Rhone.Coalescent.ExchangeablePartition XiExpansion
open scoped Matrix

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov2001, eq. (21), (22), p. 1552. -/
def OffspringMassAndTailLimits (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ}
    (F : FiniteMeasure (FiniteCoalescentSimplex r)) : Prop :=
  Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
    ((M N).pairCoalProb * (N : ℝ) ^ r)) atTop (𝓝 (F.mass : ℝ)) ∧
  ∀ x : Fin r → ℝ, (∀ i, 0 < x i) →
    (F : Measure (FiniteCoalescentSimplex r)) (frontier (offspringUpperOrthant x)) = 0 →
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ r / (M N).pairCoalProb * offspringTailProbabilitySequence M x N)
      atTop (𝓝 (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹
        ∂(F : Measure (FiniteCoalescentSimplex r))))

/-- Source: mohle_sagitov2001, eq. (16), (19), (21), (22), pp. 1550–1552. -/
theorem offspringMassAndTailLimits_iff_orderedFactorialMomentLimits
    (M : ∀ N, CanningsModel N (Ω N)) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb) :
    (∀ r : ℕ, 0 < r → ∃ F : FiniteMeasure (FiniteCoalescentSimplex r),
      OffspringMassAndTailLimits M F) ↔
    (∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) := by
  sorry

end Rhone.Coalescent.MohleSagitov.IntegralRates

end
