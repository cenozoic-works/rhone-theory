/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Diploid Mendelian pedigree: annealed Wright–Fisher lumping and quenched Kingman limit -/

set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

-- namespaces opened by the copied modules
namespace Rhone.Combinatorics
end Rhone.Combinatorics
namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
end Rhone.MarkovChain.External.RandomTrees.Skorokhod

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Cannings
section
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
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.FinChain
section
namespace Rhone.MarkovChain
open Finset Matrix
structure FinChain (S : Type*) [Fintype S] where
  P : Matrix S S ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1
end Rhone.MarkovChain
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.RateChain
section
namespace Rhone.MarkovChain
open Finset
structure RateChain (S : Type*) [Fintype S] where
  Q : Matrix S S ℝ
  off_diag_nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  row_sum : ∀ x, ∑ y, Q x y = 0
end Rhone.MarkovChain
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Lumping
section
namespace Rhone.MarkovChain
open Finset
namespace FinChain
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
def Lumps (C : FinChain S) (f : S → T) (D : FinChain T) : Prop :=
  ∀ x t, ∑ y with f y = t, C.P x y = D.P (f x) t
variable {C : FinChain S} {f : S → T} {D : FinChain T}
variable [DecidableEq S]
end FinChain
end Rhone.MarkovChain
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Semigroup
section
namespace Rhone.MarkovChain.RateChain
open Finset NormedSpace
variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)
noncomputable def semigroup (t : ℝ) : Matrix S S ℝ := exp (t • R.Q)
end Rhone.MarkovChain.RateChain
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.RateLumping
section
namespace Rhone.MarkovChain.RateChain
open Finset Matrix NormedSpace MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
def Lumps (R : RateChain S) (f : S → T) (R' : RateChain T) : Prop :=
  ∀ x t, ∑ y with f y = t, R.Q x y = R'.Q (f x) t
variable {R : RateChain S} {f : S → T} {R' : RateChain T}
variable [DecidableEq S]
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [MeasurableSpace T] [DiscreteMeasurableSpace T]
end Rhone.MarkovChain.RateChain
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Kingman
section
namespace Rhone.Coalescent
open Finset Rhone.Combinatorics
def coalRate (k : ℕ) : ℚ := k * (k - 1) / 2
end Rhone.Coalescent
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.KingmanPartition
section
namespace Rhone.Coalescent
attribute [-instance] CharZero.NeZero.two
open Finset MeasureTheory MarkovChain
open scoped ENNReal
variable {α : Type*} [Fintype α] [DecidableEq α]
def mergeBlocksOf (π : Finpartition (univ : Finset α)) (s : Finset (Finset α))
    (hs : s ⊆ π.parts) (hne : s.Nonempty) : Finpartition (univ : Finset α) :=
  (π.ofSubset (sdiff_subset : π.parts \ s ⊆ π.parts) rfl).extend (b := s.sup id)
    (by
      obtain ⟨a, ha⟩ := hne
      exact fun h => π.ne_bot (hs ha) (le_bot_iff.1 (h ▸ Finset.le_sup (f := id) ha)))
    (Finset.disjoint_sup_left.2 fun i hi =>
      π.supIndep hs (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2)
    (by
      rw [← Finset.sup_union, sdiff_union_of_subset hs]
      exact π.sup_parts)

def mergeBlocks (π : Finpartition (univ : Finset α)) (s : Finset (Finset α)) :
    Finpartition (univ : Finset α) :=
  if h : s ⊆ π.parts ∧ s.Nonempty then mergeBlocksOf π s h.1 h.2 else π
variable {π σ : Finpartition (univ : Finset α)} {s : Finset (Finset α)}
theorem parts_mergeBlocks (hs : s ⊆ π.parts) (hne : s.Nonempty) :
    (mergeBlocks π s).parts = insert (s.sup id) (π.parts \ s) := by
  rw [mergeBlocks, dite_eq_left ⟨hs, hne⟩]
  rfl

theorem sup_notMem_parts (hs : s ⊆ π.parts) (hc : s.card = 2) : s.sup id ∉ π.parts := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  have ha : a ∈ π.parts := hs (by simp)
  have hb : b ∈ π.parts := hs (by simp)
  have hsup : ({a, b} : Finset (Finset α)).sup id = a ∪ b := by simp
  rw [hsup]
  intro hmem
  have h1 : a ∪ b = a := by
    by_contra hne
    have hd : Disjoint (a ∪ b) a := π.disjoint hmem ha hne
    exact π.ne_bot ha (hd.eq_bot_of_ge subset_union_left)
  have h2 : a ∪ b = b := by
    by_contra hne
    have hd : Disjoint (a ∪ b) b := π.disjoint hmem hb hne
    exact π.ne_bot hb (hd.eq_bot_of_ge subset_union_right)
  exact hab (h1.symm.trans h2)

theorem parts_sdiff_parts_mergeBlocks (hs : s ⊆ π.parts) (hc : s.card = 2) :
    π.parts \ (mergeBlocks π s).parts = s := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  have hx := sup_notMem_parts hs hc
  rw [parts_mergeBlocks hs hne]
  ext c
  simp only [mem_sdiff, mem_insert, not_or, not_and, not_not]
  constructor
  · rintro ⟨hcπ, -, h⟩
    exact h hcπ
  · intro hcs
    exact ⟨hs hcs, fun h => hx (h ▸ hs hcs), fun _ => hcs⟩

def merges (π : Finpartition (univ : Finset α)) : Finset (Finpartition (univ : Finset α)) :=
  (powersetCard 2 π.parts).image (mergeBlocks π)

theorem card_merges (π : Finpartition (univ : Finset α)) :
    (merges π).card = (π.parts.card).choose 2 := by
  rw [merges, card_image_of_injOn, card_powersetCard]
  intro s hs t ht hst
  rw [mem_coe, mem_powersetCard] at hs ht
  rw [← parts_sdiff_parts_mergeBlocks hs.1 hs.2, ← parts_sdiff_parts_mergeBlocks ht.1 ht.2]
  exact congrArg (fun ρ : Finpartition (univ : Finset α) => π.parts \ ρ.parts) hst

noncomputable def partitionQ :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ := fun π σ =>
  (if σ ∈ merges π then 1 else 0) - if σ = π then (coalRate π.parts.card : ℝ) else 0

theorem coalRate_cast_eq_choose (k : ℕ) : (coalRate k : ℝ) = (k.choose 2 : ℕ) := by
  rw [Nat.cast_choose_two, coalRate]
  push_cast
  ring

variable (α) in
noncomputable def partitionChain : RateChain (Finpartition (univ : Finset α)) where
  Q := partitionQ
  off_diag_nonneg π σ h := by
    simp only [partitionQ, h.symm, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  row_sum π := by
    simp only [partitionQ]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_ite_eq', ite_eq_left (mem_univ π),
      coalRate_cast_eq_choose, ← card_merges, sub_eq_zero]
    exact congrArg (fun t : Finset (Finpartition (univ : Finset α)) => (t.card : ℝ))
      (by ext σ; simp)
variable (α)
end Rhone.Coalescent
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.CanningsAncestral
section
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

theorem card_child (ω : Ω) : Fintype.card (M.Child ω) = N := by
  rw [Fintype.card_sigma]
  simp [M.sum_ν ω]
variable {α : Type*} [Fintype α] [DecidableEq α]
def parentPartition (ω : Ω) (π : Finpartition (univ : Finset α))
    (e : {B // B ∈ π.parts} ↪ M.Child ω) : Finpartition (univ : Finset α) :=
  kerPartition fun i => (e (blockOf π i)).1

variable (α) in
noncomputable def ancestralMatrix :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ := fun π σ =>
  ∑ ω, M.w ω * ((univ.filter fun e : {B // B ∈ π.parts} ↪ M.Child ω =>
    M.parentPartition ω π e = σ).card : ℝ) / (N.descFactorial π.parts.card : ℝ)

theorem card_block_embeddings (ω : Ω) (π : Finpartition (univ : Finset α)) :
    Fintype.card ({B // B ∈ π.parts} ↪ M.Child ω) = N.descFactorial π.parts.card := by
  rw [Fintype.card_embedding_eq, Fintype.card_coe, M.card_child]

theorem card_parts_le_of_card_le (h : Fintype.card α ≤ N)
    (π : Finpartition (univ : Finset α)) : π.parts.card ≤ N :=
  (π.card_parts_le_card.trans_eq Finset.card_univ).trans h

theorem cast_descFactorial_ne_zero {b : ℕ} (h : b ≤ N) : (N.descFactorial b : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h0 => absurd (Nat.descFactorial_eq_zero_iff_lt.1 h0) (not_lt.2 h)

theorem ancestralMatrix_nonneg (π σ : Finpartition (univ : Finset α)) :
    0 ≤ M.ancestralMatrix α π σ :=
  sum_nonneg fun ω _ => div_nonneg (mul_nonneg (M.w_nonneg ω) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem ancestralMatrix_row_sum (h : Fintype.card α ≤ N) (π : Finpartition (univ : Finset α)) :
    ∑ σ, M.ancestralMatrix α π σ = 1 := by
  have hpos := cast_descFactorial_ne_zero (card_parts_le_of_card_le h π)
  have hω : ∀ ω, ∑ σ, M.w ω * ((univ.filter fun e : {B // B ∈ π.parts} ↪ M.Child ω =>
      M.parentPartition ω π e = σ).card : ℝ) / (N.descFactorial π.parts.card : ℝ) = M.w ω := by
    intro ω
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise (f := M.parentPartition ω π) (s := univ) (t := univ)
        fun _ _ => mem_coe.2 (mem_univ _),
      Finset.card_univ, M.card_block_embeddings, mul_div_assoc, div_self hpos, mul_one]
  simp only [ancestralMatrix]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ω _ => hω ω]
  exact M.sum_w

variable (α) in
noncomputable def ancestralChain (h : Fintype.card α ≤ N) :
    FinChain (Finpartition (univ : Finset α)) where
  P := M.ancestralMatrix α
  nonneg := M.ancestralMatrix_nonneg
  row_sum := M.ancestralMatrix_row_sum h
end Rhone.MarkovChain.CanningsModel
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Pedigree.MendelianFinitePedigree
section
namespace Rhone.Coalescent.PedigreeConditioning
noncomputable section
open Finset Matrix Rhone.MarkovChain
abbrev GeneSlot (I : Type*) := I × Fin 2

abbrev PedigreeLayer (I : Type*) := GeneSlot I → I
variable {I : Type*} [Fintype I] [DecidableEq I]
variable [Nonempty I]
end
end Rhone.Coalescent.PedigreeConditioning
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Pedigree.Sample
section
namespace Rhone.Coalescent.PedigreeConditioning
open MeasureTheory
abbrev SegregationMask (I : Type*) := GeneSlot I → Fin 2
variable {I A B : Type*}
def mendelSampleStep (P : PedigreeLayer I) (x : A → GeneSlot I) (M : SegregationMask I) :
    A → GeneSlot I :=
  fun a => (P (x a), M (x a))

def mendelSampleTrace (G : ℕ → PedigreeLayer I) (start : ℕ) (x : A → GeneSlot I)
    (M : ℕ → SegregationMask I) : ℕ → A → GeneSlot I
  | 0 => x
  | t + 1 => mendelSampleStep (G (start + t)) (mendelSampleTrace G start x M t) (M t)
section PathLaw
variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
noncomputable def mendelMaskLaw (I : Type*) [Fintype I] [DecidableEq I] :
    Measure (ℕ → SegregationMask I) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (SegregationMask I)).toMeasure

noncomputable def mendelSamplePathLaw [Finite A] (G : ℕ → PedigreeLayer I)
    (start : ℕ) (x : A → GeneSlot I) : Measure (ℕ → A → GeneSlot I) :=
  (mendelMaskLaw I).map (mendelSampleTrace G start x)
end PathLaw
end Rhone.Coalescent.PedigreeConditioning
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Pedigree.AnnealedStep
section
namespace Rhone.Coalescent.PedigreeConditioning
open MeasureTheory ProbabilityTheory
open scoped ENNReal
section Step
variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [DiscreteMeasurableSpace I] [Fintype A] [DecidableEq A]
noncomputable def annealedMendelSampleStepLaw (x : A → GeneSlot I) : Measure (A → GeneSlot I) :=
  (((PMF.uniformOfFintype (PedigreeLayer I)).toMeasure).prod
      (PMF.uniformOfFintype (SegregationMask I)).toMeasure).map
    (fun p => mendelSampleStep p.1 x p.2)
end Step
end Rhone.Coalescent.PedigreeConditioning
end

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Pedigree.ReplicaPartition
section
namespace Rhone.Coalescent.PedigreeConditioning
open MeasureTheory Rhone.MarkovChain Finset Matrix
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I]
section Chain
variable [Fintype A] [Fintype B]
noncomputable instance (x : A → GeneSlot I) :
    IsProbabilityMeasure (annealedMendelSampleStepLaw x) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
end Chain
end Rhone.Coalescent.PedigreeConditioning
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.FiniteDimLaw
section
namespace Rhone.MarkovChain
open Finset MeasureTheory
open scoped NNReal ENNReal
namespace RateChain
variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
noncomputable def fddMass (R : RateChain S) (x : S) {k : ℕ} (t : Fin k → ℝ) (y : Fin k → S) :
    ℝ :=
  ∏ i : Fin k, R.semigroup (t i - (Fin.cons 0 t : Fin (k + 1) → ℝ) i.castSucc)
    ((Fin.cons x y : Fin (k + 1) → S) i.castSucc) (y i)
variable (R : RateChain S)
section Measure
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
noncomputable def fdd (x : S) {k : ℕ} (t : Fin k → ℝ) : Measure (Fin k → S) :=
  ∑ y, ENNReal.ofReal (R.fddMass x t y) • Measure.dirac y
variable {R}
end Measure
variable {R : RateChain S} {f : S → T} {R' : RateChain T}
variable [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace T]
  [DiscreteMeasurableSpace T]
end RateChain
end Rhone.MarkovChain
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisherMultiallele
section
namespace Rhone.MarkovChain
open Finset
abbrev AlleleCounts (N K : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset (Fin K)) N)
namespace AlleleCounts
theorem sum {N K : ℕ} (a : AlleleCounts N K) : ∑ l : Fin K, a.val l = N :=
  (Finset.mem_piAntidiag.mp a.property).1
end AlleleCounts
noncomputable def wfAlleleAllocationCounts (N K : ℕ) (ω : Fin N → Fin K) :
    AlleleCounts N K := by
  refine ⟨(fun l => (Finset.univ.filter (fun t => ω t = l)).card),
    Finset.mem_piAntidiag.mpr ⟨?_, by simp⟩⟩
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin K)) ω
end Rhone.MarkovChain
end

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisherCannings
section
namespace Rhone.MarkovChain
open Finset
noncomputable def wfOffspring (N : ℕ) (ω : Fin N → Fin N) (k : Fin N) : ℕ :=
  (Finset.univ.filter (fun t => ω t = k)).card

noncomputable def wfModel (N : ℕ) : CanningsModel N (Fin N → Fin N) where
  w := fun _ => 1 / (N : ℝ) ^ N
  ν := wfOffspring N
  w_nonneg := fun _ => by positivity
  sum_w := by
    have hden : (N : ℝ) ^ N ≠ 0 := by
      by_cases hN : N = 0
      · simp [hN]
      · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hN)
    simp [nsmul_eq_mul, Nat.cast_pow, hden]
  sum_ν := fun ω => (wfAlleleAllocationCounts N N ω).sum
  exchangeable := by
    classical
    intro σ f
    let e : (Fin N → Fin N) ≃ (Fin N → Fin N) :=
      Equiv.piCongrRight fun _ => σ.symm
    have hv (ω : Fin N → Fin N) :
        (fun k => wfOffspring N ω (σ k)) = wfOffspring N (e ω) := by
      funext k
      simp [wfOffspring, e, Equiv.symm_apply_eq]
    simp_rw [hv]
    exact e.sum_comp (fun ω => (1 / (N : ℝ) ^ N) * f (wfOffspring N ω))
end Rhone.MarkovChain
end

clear_aux_proof_cache

set_main_module Palomar.MendelianPedigreeQuenchedLimit.Challenge

namespace Rhone.Coalescent.PedigreeConditioning

open Filter Topology MeasureTheory ProbabilityTheory Finset Matrix Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped ENNReal BoundedContinuousFunction

/-! ### Part 2: Annealed Wright–Fisher lumping, replica variance bounds, and quenched FDDs -/

section ReplicaDefinitions

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def mendelPedigreeLaw (I : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace I] : Measure (ℕ → PedigreeLayer I) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure

noncomputable instance : IsProbabilityMeasure (mendelPedigreeLaw I) := by
  unfold mendelPedigreeLaw
  infer_instance

end ReplicaDefinitions

section WrightFisher

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [hDiscI : DiscreteMeasurableSpace I] [Fintype A] [DecidableEq A]

noncomputable def mendelAnnealedSampleChain (I A : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [Fintype A] [DecidableEq A] : FinChain (A → GeneSlot I) where
  P := Matrix.of fun x y => (annealedMendelSampleStepLaw x).real {y}
  nonneg := fun _ _ => measureReal_nonneg
  row_sum := by
    intro x
    change (∑ y, (annealedMendelSampleStepLaw x).real {y}) = 1
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem mendelAnnealedSampleChain_lumps_wf (hA : Fintype.card A ≤ 2 * Fintype.card I) :
    (mendelAnnealedSampleChain I A).Lumps kerPartition
      ((wfModel (2 * Fintype.card I)).ancestralChain A hA) := by
  sorry

end WrightFisher

section QuenchedKingman

variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev MendelKingmanPop (A : Type*) [Fintype A] (m : ℕ) := Fin (m + Fintype.card A + 1)

noncomputable def mendelKingmanObservationGeneration (A : Type*) [Fintype A] (m : ℕ)
    (t : ℝ) : ℕ :=
  ⌊t * ((2 * (m + Fintype.card A + 1) : ℕ) : ℝ)⌋₊

theorem tendsto_mendelQuenchedKingman_fdd_in_probability
    [MeasurableSpace (Finpartition (univ : Finset A))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset A))]
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i)
    (x : (m : ℕ) → A → GeneSlot (MendelKingmanPop A m))
    (hx : ∀ m, Function.Injective (x m))
    (y : Fin k → Finpartition (univ : Finset A)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m => (mendelPedigreeLaw (MendelKingmanPop A m)).real {G |
      ε ≤ |(mendelSamplePathLaw G 0 (x m)).real
        {w | ∀ i, kerPartition (w (mendelKingmanObservationGeneration A m (t i))) = y i} -
        ((partitionChain A).fdd ⊥ t {y}).toReal|}) atTop (𝓝 0) := by
  sorry

end QuenchedKingman

end Rhone.Coalescent.PedigreeConditioning
