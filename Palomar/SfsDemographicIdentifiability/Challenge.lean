/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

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

namespace Rhone.Combinatorics
end Rhone.Combinatorics

namespace Rhone.Probability
end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.FinChain

namespace Rhone.MarkovChain
open Finset Matrix

structure FinChain (S : Type*) [Fintype S] where
  P : Matrix S S ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Process

namespace Rhone.MarkovChain
open MeasureTheory ProbabilityTheory Finset Preorder

structure DiscreteProcess (S : Type*) [MeasurableSpace S] where
  step : Kernel S S
  [isMarkov : IsMarkovKernel step]

namespace DiscreteProcess
variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

instance : IsMarkovKernel P.step := P.isMarkov

noncomputable def stepSeq (m : ℕ) : Kernel ((_ : Iic m) → S) S :=
  P.step.comap (fun x => x ⟨m, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (m : ℕ) : IsMarkovKernel (P.stepSeq m) := by
  rw [stepSeq]
  infer_instance

noncomputable def traj : Kernel S (ℕ → S) :=
  (Kernel.traj (X := fun _ => S) P.stepSeq 0).comap (fun x _ => x)
    (measurable_pi_iff.2 fun _ => measurable_id)

instance : IsMarkovKernel P.traj := by
  rw [traj]
  infer_instance

noncomputable def pathLaw (x : S) : Measure (ℕ → S) := P.traj x

instance (x : S) : IsProbabilityMeasure (P.pathLaw x) := by
  rw [pathLaw]
  infer_instance

end DiscreteProcess
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Trajectory

namespace Rhone.MarkovChain.FinChain
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (C : FinChain S)

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem sum_ofReal_P (x : S) : ∑ y, ENNReal.ofReal (C.P x y) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => C.nonneg x y, C.row_sum, ENNReal.ofReal_one]

noncomputable def stepPMF (x : S) : PMF S :=
  PMF.ofFintype (fun y => ENNReal.ofReal (C.P x y)) (C.sum_ofReal_P x)

noncomputable def kernel : Kernel S S where
  toFun x := (C.stepPMF x).toMeasure
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel C.kernel :=
  ⟨fun x => by change IsProbabilityMeasure (C.stepPMF x).toMeasure; infer_instance⟩

noncomputable def toProcess : DiscreteProcess S := ⟨C.kernel⟩

noncomputable def pathLaw (x : S) : Measure (ℕ → S) := C.toProcess.pathLaw x

instance (x : S) : IsProbabilityMeasure (C.pathLaw x) := by
  rw [pathLaw]
  infer_instance

end Rhone.MarkovChain.FinChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.RateChain

namespace Rhone.MarkovChain
open Finset

structure RateChain (S : Type*) [Fintype S] where
  Q : Matrix S S ℝ
  off_diag_nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  row_sum : ∀ x, ∑ y, Q x y = 0

namespace RateChain
variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

omit [DecidableEq S] in
def rate (x : S) : ℝ := -R.Q x x

theorem rate_eq_sum (x : S) : R.rate x = ∑ y ∈ univ.erase x, R.Q x y := by
  have h := R.row_sum x
  rw [← Finset.add_sum_erase univ _ (mem_univ x)] at h
  rw [rate]
  linarith

omit [DecidableEq S] in
theorem rate_nonneg (x : S) : 0 ≤ R.rate x := by
  classical
  rw [rate_eq_sum]
  exact Finset.sum_nonneg fun y hy => R.off_diag_nonneg x y (Finset.ne_of_mem_erase hy).symm

noncomputable def jumpMatrix : Matrix S S ℝ := fun x y =>
  if R.rate x = 0 then (if x = y then 1 else 0) else (if x = y then 0 else R.Q x y / R.rate x)

theorem sum_jumpMatrix_mul {x : S} (hx : R.rate x ≠ 0) (u : S → ℝ) :
    ∑ y, R.jumpMatrix x y * u y = u x + (∑ y, R.Q x y * u y) / R.rate x := by
  have hterm : ∀ y, R.jumpMatrix x y * u y =
      (if x = y then u y else 0) + R.Q x y * u y / R.rate x := by
    intro y
    by_cases hxy : x = y
    · subst hxy
      have hq : R.Q x x = -R.rate x := by simp [rate]
      simp only [jumpMatrix, hx, ↓reduceIte, zero_mul, hq]
      field_simp
      ring
    · simp only [jumpMatrix, hx, hxy, ↓reduceIte]
      ring
  simp only [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_div]
  simp

noncomputable def jumpChain : FinChain S where
  P := R.jumpMatrix
  nonneg x y := by
    unfold jumpMatrix
    split_ifs with h1 h2 h2
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (R.off_diag_nonneg x y h2) (R.rate_nonneg x)
  row_sum x := by
    by_cases hx : R.rate x = 0
    · simp [jumpMatrix, hx]
    · have h := R.sum_jumpMatrix_mul hx (fun _ => 1)
      simp only [mul_one, R.row_sum x, zero_div, add_zero] at h
      exact h

end RateChain
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.JumpHold

namespace Rhone.MarkovChain
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

instance isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

noncomputable def clockLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure 1

instance : IsProbabilityMeasure clockLaw := by
  rw [clockLaw]
  infer_instance

namespace RateChain
variable {S : Type*} [Fintype S] [DecidableEq S] (R : RateChain S)

omit [DecidableEq S] in
noncomputable def holdTime (p : (ℕ → S) × (ℕ → ℝ)) (k : ℕ) : ℝ := p.2 k / R.rate (p.1 k)

omit [DecidableEq S] in
noncomputable def jumpTime (p : (ℕ → S) × (ℕ → ℝ)) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, R.holdTime p k

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

noncomputable def jumpHoldLaw (x : S) : Measure ((ℕ → S) × (ℕ → ℝ)) :=
  (R.jumpChain.pathLaw x).prod clockLaw

instance (x : S) : IsProbabilityMeasure (R.jumpHoldLaw x) := by
  rw [jumpHoldLaw]
  infer_instance

end RateChain
end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Ancestral

namespace Rhone.MarkovChain
open Finset MeasureTheory

instance instMeasurableSpaceFinpartition {β : Type*} [Lattice β] [OrderBot β] (a : β) :
    MeasurableSpace (Finpartition a) := ⊤

instance instDiscreteMeasurableSpaceFinpartition {β : Type*} [Lattice β] [OrderBot β] (a : β) :
    DiscreteMeasurableSpace (Finpartition a) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Coalescent.Kingman

namespace Rhone.Coalescent
open Finset Rhone.Combinatorics

def coalRate (k : ℕ) : ℚ := k * (k - 1) / 2

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.KingmanPartition

namespace Rhone.Coalescent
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

theorem le_mergeBlocks (π : Finpartition (univ : Finset α)) (s : Finset (Finset α)) :
    π ≤ mergeBlocks π s := by
  by_cases h : s ⊆ π.parts ∧ s.Nonempty
  · intro b hb
    rw [parts_mergeBlocks h.1 h.2]
    by_cases hbs : b ∈ s
    · exact ⟨s.sup id, mem_insert_self _ _, Finset.le_sup (f := id) hbs⟩
    · exact ⟨b, mem_insert_of_mem (mem_sdiff.2 ⟨hb, hbs⟩), le_rfl⟩
  · rw [mergeBlocks, dite_eq_right h]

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

theorem card_parts_mergeBlocks (hs : s ⊆ π.parts) (hc : s.card = 2) :
    (mergeBlocks π s).parts.card + 1 = π.parts.card := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  have hx : s.sup id ∉ π.parts \ s := fun h => sup_notMem_parts hs hc (mem_sdiff.1 h).1
  have hle : s.card ≤ π.parts.card := card_le_card hs
  rw [parts_mergeBlocks hs hne, card_insert_of_notMem hx, card_sdiff_of_subset hs]
  omega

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

theorem le_of_mem_merges (h : σ ∈ merges π) : π ≤ σ := by
  obtain ⟨s, -, rfl⟩ := mem_image.1 h
  exact le_mergeBlocks π s

theorem card_parts_of_mem_merges (h : σ ∈ merges π) : σ.parts.card + 1 = π.parts.card := by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 h
  rw [mem_powersetCard] at hs
  exact card_parts_mergeBlocks hs.1 hs.2

theorem self_notMem_merges (π : Finpartition (univ : Finset α)) : π ∉ merges π := fun h => by
  have := card_parts_of_mem_merges h
  omega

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

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.VariableSizeClock

namespace Rhone.Coalescent
open MeasureTheory Filter Set
open scoped Topology

noncomputable def cumIntensity (ν : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (ν s)⁻¹

structure IsSizeFunction (ν : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < ν t
  intervalIntegrable : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => (ν s)⁻¹) volume 0 t
  tendsto_atTop : Tendsto (cumIntensity ν) atTop atTop

noncomputable def cumIntensityInv (ν : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ x ≤ cumIntensity ν t}

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.VariableSizeCoalescent

namespace Rhone.Coalescent
open MeasureTheory ProbabilityTheory Finset MarkovChain Filter
open scoped ENNReal

abbrev VariableSizePath (n : ℕ) :=
  (ℕ → Finpartition (Finset.univ : Finset (Fin n))) × (ℕ → ℝ)

noncomputable def variableSizeJumpTime (n : ℕ) (ν : ℝ → ℝ) (p : VariableSizePath n) (m : ℕ) :
    ℝ := cumIntensityInv ν ((partitionChain (Fin n)).jumpTime p m)

noncomputable def variableSizePath (n : ℕ) (ν : ℝ → ℝ) (p : VariableSizePath n) :
    VariableSizePath n := (p.1, variableSizeJumpTime n ν p)

noncomputable def variableSizeLaw (n : ℕ) (ν : ℝ → ℝ) : Measure (VariableSizePath n) :=
  ((partitionChain (Fin n)).jumpHoldLaw ⊥).map (variableSizePath n ν)

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.TajimaVarianceModel

namespace Rhone.Coalescent
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

abbrev KingmanMutationHistory (n : ℕ) :=
  (ℕ → Finpartition (Finset.univ : Finset (Fin n))) × (ℕ → ℝ)

abbrev KingmanMutationBranch (n : ℕ) := Fin (n - 1) × Finset (Fin n)

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Statistics.SfsMarkedSpectrum

namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Finset Coalescent Rhone.Combinatorics MarkovChain Probability
open Filter
open scoped NNReal

noncomputable def markedKingmanSfs (n i : ℕ)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) : ℝ :=
  ∑ b : KingmanMutationBranch n, if b.2.card = i then (x.2 b : ℝ) else 0

end Rhone.Statistics

clear_aux_proof_cache
set_main_module Rhone.Statistics.VariableSizeSfs

namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Finset MarkovChain Coalescent Rhone.Combinatorics Probability
open Filter
open scoped ENNReal NNReal Topology

noncomputable def variableSizeBranchMutationRate (n : ℕ) (θ : ℝ≥0)
    (q : KingmanMutationHistory n) (b : KingmanMutationBranch n) : ℝ≥0 :=
  ⟨if b.2 ∈ (q.1 b.1.val).parts ∧ 1 < (q.1 b.1.val).parts.card then
      max 0 ((θ : ℝ) / 2 * (q.2 (b.1.val + 1) - q.2 b.1.val))
    else 0, by split_ifs <;> positivity⟩

theorem measurable_variableSizeBranchMutationRate (n : ℕ) (θ : ℝ≥0)
    (b : KingmanMutationBranch n) :
    Measurable (fun q : KingmanMutationHistory n => variableSizeBranchMutationRate n θ q b) := by
  apply Measurable.subtype_mk
  apply Measurable.ite
  · have hm : Measurable (fun q : KingmanMutationHistory n => q.1 b.1.val) :=
      (measurable_pi_apply b.1.val).comp measurable_fst
    exact hm (MeasurableSet.of_discrete (s :=
      {π : Finpartition (Finset.univ : Finset (Fin n)) |
        b.2 ∈ π.parts ∧ 1 < π.parts.card}))
  · fun_prop
  · fun_prop

noncomputable def variableSizeBranchMutationKernel (n : ℕ) (θ : ℝ≥0) :
    Kernel (KingmanMutationHistory n) (KingmanMutationBranch n → ℕ) where
  toFun q := Measure.pi (fun b : KingmanMutationBranch n =>
    poissonMeasure (variableSizeBranchMutationRate n θ q b))
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he : (fun q : KingmanMutationHistory n =>
        Measure.pi (fun b : KingmanMutationBranch n =>
          poissonMeasure (variableSizeBranchMutationRate n θ q b)) s) =
        fun q => ∑' x : KingmanMutationBranch n → ℕ,
          s.indicator (fun x =>
            Measure.pi (fun b : KingmanMutationBranch n =>
              poissonMeasure (variableSizeBranchMutationRate n θ q b)) {x}) x := by
      funext q
      exact (Measure.tsum_indicator_apply_singleton _ s hs).symm
    rw [he]
    apply Measurable.tsum
    intro x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, Measure.pi_singleton, poissonMeasure_singleton]
      apply Finset.measurable_prod
      intro b _
      have hb := measurable_variableSizeBranchMutationRate n θ b
      fun_prop
    · simp only [Set.indicator_of_notMem hx]
      exact measurable_const

instance variableSizeBranchMutationKernel_markov (n : ℕ) (θ : ℝ≥0) :
    IsMarkovKernel (variableSizeBranchMutationKernel n θ) where
  isProbabilityMeasure q := by
    change IsProbabilityMeasure (Measure.pi (fun b : KingmanMutationBranch n =>
      poissonMeasure (variableSizeBranchMutationRate n θ q b)))
    infer_instance

noncomputable def variableSizeMarkedLaw (n : ℕ) (ν : ℝ → ℝ) (θ : ℝ≥0) :
    Measure (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
  (variableSizeLaw n ν).compProd (variableSizeBranchMutationKernel n θ)

structure IsEpochSchedule (K : ℕ) (c a : ℕ → ℝ) : Prop where
  start : c 0 = 0
  lt_succ : ∀ e, e < K → c e < c (e + 1)
  size_pos : ∀ e, e ≤ K → 0 < a e

noncomputable def piecewiseSize (K : ℕ) (c a : ℕ → ℝ) (t : ℝ) : ℝ :=
  a ((range K).filter fun e => c (e + 1) < t).card

end Rhone.Statistics

clear_aux_proof_cache
set_main_module Rhone.Statistics.VariableSizeSfsReduction

namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Finset MarkovChain Coalescent Rhone.Combinatorics Probability
open Filter
open scoped ENNReal NNReal Topology

noncomputable def clockLaplace (ν : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, Real.exp (-(r * cumIntensity ν t))

end Rhone.Statistics

clear_aux_proof_cache
set_main_module Rhone.Analysis.LaplaceNullFunction

namespace Rhone.Analysis
open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform

noncomputable def nullBeta : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * (2 + ((Real.pi / 2 : ℝ) : ℂ) * I)

noncomputable def laplaceNullFunction (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    (nullBeta * cexp (-nullBeta ^ 2 / t)).re * (Real.exp (-t / 8) / (t * Real.sqrt t))

end Rhone.Analysis

clear_aux_proof_cache
set_main_module Rhone.Statistics.Identifiability.NeutralEpochs.FiniteMomentGeometry

namespace Rhone.Statistics.Identifiability
open Coalescent Filter Finset Matrix MeasureTheory Set
open scoped Topology

def neutralMonomialCurve {m : ℕ} (p : Fin m → ℕ) (x : ℝ) : Fin m → ℝ :=
  fun i => x ^ p i

def kingmanMomentPower {m : ℕ} (i : Fin m) : ℕ := (i.val + 3).choose 2 - 1

end Rhone.Statistics.Identifiability

clear_aux_proof_cache
set_main_module Palomar.SfsDemographicIdentifiability.Challenge

namespace Rhone.Analysis

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform

theorem continuous_laplaceNullFunction : Continuous laplaceNullFunction := by
  sorry

theorem bounded_laplaceNullFunction : ∃ B : ℝ, ∀ t, |laplaceNullFunction t| ≤ B := by
  sorry

theorem laplaceNullFunction_two_ne_zero : laplaceNullFunction 2 ≠ 0 := by
  sorry

theorem integral_exp_mul_laplaceNullFunction (k : ℕ) (hk : 1 ≤ k) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / 2 * τ)) * laplaceNullFunction τ =
      0 := by
  sorry

end Rhone.Analysis

namespace Rhone.Statistics

open MeasureTheory ProbabilityTheory Finset MarkovChain Coalescent Rhone.Combinatorics Analysis
open Probability Filter
open scoped ENNReal NNReal Topology

/-- Source: myers_fefferman_patterson2008. -/
theorem exists_size_ne_one_sfs_eq_constant_all_sizes {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℝ → ℝ, IsSizeFunction ν ∧ Continuous ν ∧ (∀ t, |ν t - 1| ≤ ε) ∧
      (∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ ∀ u ∈ Set.Ioo s t, ν u ≠ 1) ∧
      ∀ n i : ℕ, 1 ≤ i → i < n → ∀ θ : ℝ≥0,
        ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ = (θ : ℝ) / i := by
  sorry

theorem exists_piecewiseSize_ne_same_sfs {K : ℕ} {c₀ a₀ : ℕ → ℝ}
    (h₀ : IsEpochSchedule K c₀ a₀) {n : ℕ} (hn : n ≤ K + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c a : ℕ → ℝ, IsEpochSchedule K c a ∧
      (∀ e, e ≤ K → |a e - a₀ e| ≤ ε * a₀ e) ∧
      (∃ s t : ℝ, 0 ≤ s ∧ s < t ∧
        ∀ u ∈ Set.Ioo s t, piecewiseSize K c a u ≠ piecewiseSize K c₀ a₀ u) ∧
      ∀ m i : ℕ, m ≤ n → 1 ≤ i → i < m → ∀ θ : ℝ≥0,
        ∫⁻ x, ENNReal.ofReal (markedKingmanSfs m i x)
            ∂variableSizeMarkedLaw m (piecewiseSize K c a) θ =
          ∫⁻ x, ENNReal.ofReal (markedKingmanSfs m i x)
            ∂variableSizeMarkedLaw m (piecewiseSize K c₀ a₀) θ := by
  sorry

end Rhone.Statistics

namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory Set
open scoped NNReal Topology

/-- Source: bhaskar_song2014, Thm. 5 and Cor. 7. -/
theorem piecewiseSize_eq_of_epoch_clock_samples {K L : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b)
    (R : Finset ℝ) (hR : K + L + 1 ≤ R.card) (hpos : ∀ r ∈ R, 0 < r)
    (hm : ∀ r ∈ R, clockLaplace (piecewiseSize K c a) r = clockLaplace (piecewiseSize L d b) r) :
    piecewiseSize K c a = piecewiseSize L d b := by
  sorry

/-- Source: bhaskar_song2014, Lemma 1 and Cor. 7. -/
theorem piecewiseSize_eq_of_epoch_mean_sfs {K L n : ℕ} {c a d b : ℕ → ℝ}
    (h₁ : IsEpochSchedule K c a) (h₂ : IsEpochSchedule L d b) (hn : K + L + 2 ≤ n)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0)
    (hm : ∀ i, 0 < i → i < n →
      (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize K c a) θ) =
        ∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n (piecewiseSize L d b) θ) :
    piecewiseSize K c a = piecewiseSize L d b := by
  sorry

/-- Source: rosen_bhaskar_roch_song2018, Prop. 3.3. Background: myers_fefferman_patterson2008. -/
theorem exists_positive_epochs_kingman_moments_iff {m : ℕ} (A : ℝ) (y : Fin m → ℝ) :
    (∃ (n : ℕ) (c a : ℕ → ℝ), IsEpochSchedule n c a ∧
      clockLaplace (piecewiseSize n c a) 1 = A ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize n c a) (coalRate (i.val + 3)) = A * y i) ↔
    0 < A ∧
      y ∈ interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Set.Icc 0 1)) := by
  sorry

end Rhone.Statistics.Identifiability
