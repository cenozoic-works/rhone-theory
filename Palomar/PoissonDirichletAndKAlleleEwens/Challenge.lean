/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # Poisson–Dirichlet(`θ`) uniqueness, `K → ∞` Wright–Fisher Ewens limits, and exact finite-`N` Moran ESF -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

-- namespaces opened by the copied modules
namespace Rhone.Analysis.TruncationRemainder
end Rhone.Analysis.TruncationRemainder
namespace Rhone.Coalescent.TwoLocusGenealogy
end Rhone.Coalescent.TwoLocusGenealogy
namespace Rhone.Coalescent.TypedAncestralChain
end Rhone.Coalescent.TypedAncestralChain
namespace Rhone.Combinatorics
end Rhone.Combinatorics
namespace Rhone.LinearAlgebra.Recursion.Config
end Rhone.LinearAlgebra.Recursion.Config

clear_aux_proof_cache
set_main_module Rhone.LinearAlgebra.Recursion.OneLocus
namespace Rhone.LinearAlgebra.Recursion
open Finset Config
section Rising
variable {F : Type*} [Field F]
def rising (x : F) (k : ℕ) : F := ∏ r ∈ Finset.range k, (x + (r : ℕ))
end Rising
section QOne
variable {K : ℕ} {F : Type*} [Field F] {θ : F} {π : Fin K → F}
def qOne (θ : F) (π : Fin K → F) (m : Fin K → ℕ) : F :=
  (∏ i, rising (θ * π i) (m i)) / rising θ (∑ i, m i)
variable [LinearOrder F] [IsStrictOrderedRing F]
end QOne
end Rhone.LinearAlgebra.Recursion

clear_aux_proof_cache
set_main_module Rhone.Coalescent.EsfPair.Defs
namespace Rhone.Coalescent.EsfPair
open Finset TwoLocusGenealogy TypedAncestralChain
variable {n : ℕ}
abbrev Blocks (n : ℕ) : Type := Finset (Finset (Fin n))
structure IsPartOf (S : Finset (Fin n)) (ζ : Blocks n) : Prop where
  ne : ∀ β ∈ ζ, β.Nonempty
  pd : ∀ β ∈ ζ, ∀ β' ∈ ζ, β ≠ β' → Disjoint β β'
  cover : ζ.biUnion id = S
end Rhone.Coalescent.EsfPair

clear_aux_proof_cache
set_main_module Rhone.Coalescent.EsfPair.Parts
namespace Rhone.Coalescent.EsfPair
open Finset TwoLocusGenealogy
variable {n : ℕ}
instance (S : Finset (Fin n)) (ζ : Blocks n) : Decidable (IsPartOf S ζ) :=
  decidable_of_iff ((∀ β ∈ ζ, β.Nonempty) ∧ (∀ β ∈ ζ, ∀ β' ∈ ζ, β ≠ β' → Disjoint β β')
      ∧ ζ.biUnion id = S)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.ne, h.pd, h.cover⟩⟩
end Rhone.Coalescent.EsfPair

clear_aux_proof_cache
set_main_module Rhone.Coalescent.EsfPair.Esf
namespace Rhone.Coalescent.EsfPair
open Finset TwoLocusGenealogy LinearAlgebra.Recursion
variable {n K : ℕ}
def countIn (σ : Fin n → Fin K) (i : Fin K) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun k => σ k = i).card
end Rhone.Coalescent.EsfPair

clear_aux_proof_cache
set_main_module Rhone.Coalescent.EsfPair.Marginal
namespace Rhone.Coalescent.EsfPair
open Finset TwoLocusGenealogy LinearAlgebra.Recursion
variable {n : ℕ} {θA θB ρ : ℝ}
noncomputable def esfPart (n : ℕ) (θ : ℝ) (ζ : Blocks n) : ℝ :=
  if IsPartOf (Finset.univ : Finset (Fin n)) ζ then
    (θ ^ ζ.card * ∏ β ∈ ζ, ((Nat.factorial (β.card - 1) : ℕ) : ℝ)) / rising θ n
  else 0
end Rhone.Coalescent.EsfPair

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
variable {R}
variable (R)
variable {R} {A : Finset S}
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
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
noncomputable def jumpHoldLaw (x : S) : Measure ((ℕ → S) × (ℕ → ℝ)) :=
  (R.jumpChain.pathLaw x).prod clockLaw
instance (x : S) : IsProbabilityMeasure (R.jumpHoldLaw x) := by
  rw [jumpHoldLaw]
  infer_instance
variable {R} {A : Finset S}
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

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.InfinitePartitions
namespace Rhone.Coalescent.ExchangeablePartition
abbrev EInf := Setoid ℕ
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.PartitionEncoding
namespace Rhone.Coalescent.ExchangeablePartition
open MeasureTheory
open Classical in
noncomputable def encode (R : EInf) : ℕ × ℕ → Bool := fun p ↦ decide (R.r p.1 p.2)
noncomputable scoped instance measurableSpace_EInf : MeasurableSpace EInf :=
  MeasurableSpace.comap encode inferInstance
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit
namespace Rhone.Coalescent
open Finset MeasureTheory ExchangeablePartition
open scoped ExchangeablePartition
noncomputable def finitePartitionOfSetoid {n : ℕ} (ξ : Setoid (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid ξ
end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxConstruction
namespace Rhone.Coalescent.ExchangeablePartition
open Filter Nat
def paintboxRel (Z : ℕ → ℕ) : Setoid ℕ where
  r i j := i = j ∨ (Z i = Z j ∧ 1 ≤ Z i)
  iseqv := by
    constructor
    · intro i
      exact Or.inl rfl
    · rintro i j (h | ⟨h, hz⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.symm, h ▸ hz⟩
    · rintro i j k (hij | ⟨hij, hzi⟩) (hjk | ⟨hjk, hzj⟩)
      · exact Or.inl (hij.trans hjk)
      · exact Or.inr (hij ▸ ⟨hjk, hzj⟩)
      · exact Or.inr ⟨hjk ▸ hij, hzi⟩
      · exact Or.inr ⟨hij.trans hjk, hzi⟩
theorem paintboxRel_rel (Z : ℕ → ℕ) (i j : ℕ) :
    (paintboxRel Z).r i j ↔ i = j ∨ (Z i = Z j ∧ 1 ≤ Z i) := Iff.rfl
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure
namespace Rhone.Coalescent.ExchangeablePartition
attribute [-instance] T35Space.toT0Space
open MeasureTheory ProbabilityTheory
theorem measurable_paintboxRel {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) :
    Measurable (fun ω => paintboxRel (fun i => Z i ω)) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  apply measurable_to_bool
  have hrel : {ω | encode (paintboxRel (fun i => Z i ω)) p = true} =
      {ω | p.1 = p.2 ∨ (Z p.1 ω = Z p.2 ω ∧ 1 ≤ Z p.1 ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, encode, decide_eq_true_eq]
    exact paintboxRel_rel _ _ _
  change MeasurableSet {ω | encode (paintboxRel (fun i => Z i ω)) p = true}
  rw [hrel]
  by_cases hp : p.1 = p.2
  · simp [hp]
  · simpa only [hp, false_or, Set.inter_def, Set.mem_ofPred_eq] using
      (measurableSet_eq_fun (hZ p.1) (hZ p.2)).inter
        (measurableSet_le measurable_const (hZ p.1))
noncomputable def colouringPartitionLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℕ) : Measure EInf :=
  μ.map (fun ω => paintboxRel (fun i => Z i ω))
theorem colouringPartitionLaw_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) : IsProbabilityMeasure (colouringPartitionLaw μ Z) := by
  refine ⟨?_⟩
  rw [colouringPartitionLaw, Measure.map_apply (measurable_paintboxRel hZ)
    MeasurableSet.univ]
  simp
noncomputable def iidColourMeasure (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)
instance iidColourMeasure_isProbabilityMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (iidColourMeasure p) := by
  unfold iidColourMeasure
  infer_instance
noncomputable def paintboxLaw (p : PMF ℕ) : Measure EInf :=
  colouringPartitionLaw (iidColourMeasure p) (fun i z => z i)
instance paintboxLaw_isProbabilityMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (paintboxLaw p) :=
  colouringPartitionLaw_isProbabilityMeasure _ (fun i => measurable_pi_apply i)
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.RankedPaintbox
namespace Rhone.Coalescent.ExchangeablePartition
attribute [-instance] CategoryTheory.CountableCategory.countableObj T35Space.toT0Space CompletelyRegularSpace.instRegularSpace
  MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace
  MeasureTheory.instInnerRegularOfIsCompletelyPseudoMetrizableSpace
open MeasureTheory ProbabilityTheory Set
def RankedMass := {p : PMF ℕ // Antitone (fun n => p (n + 1))}
instance rankedMassMeasurableSpace : MeasurableSpace RankedMass :=
  MeasurableSpace.comap (fun s : RankedMass => fun n => s.1 n) inferInstance
theorem measurable_rankedMass_apply (i : ℕ) :
    Measurable (fun s : RankedMass => s.1 i) :=
  (measurable_pi_apply i).comp (comap_measurable (fun s : RankedMass => fun n => s.1 n))
theorem measurable_iidColourMeasure {Ω : Type*} [MeasurableSpace Ω] (p : Ω → PMF ℕ)
    (hp : ∀ i, Measurable (fun ω => p ω i)) : Measurable (fun ω => iidColourMeasure (p ω)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have heq (ω : Ω) : iidColourMeasure (p ω) (cylinder I S) =
      ∑' x : I → ℕ, S.indicator (fun x => ∏ i : I, p ω (x i)) x := by
    change iidColourMeasure (p ω) (I.restrict ⁻¹' S) = _
    rw [← Measure.map_apply (f := I.restrict) (by fun_prop) hS]
    rw [iidColourMeasure, Measure.infinitePi_map_restrict]
    rw [← Measure.tsum_indicator_apply_singleton _ S hS]
    apply tsum_congr
    intro x
    simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [heq]
  apply Measurable.tsum
  intro x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact Finset.measurable_prod Finset.univ (fun i _ => hp (x i))
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const
theorem measurable_rankedPaintboxLaw : Measurable (fun s : RankedMass => paintboxLaw s.1) := by
  exact (Measure.measurable_map paintboxRel
    (measurable_paintboxRel (fun i => measurable_pi_apply i))).comp
      (measurable_iidColourMeasure (fun s : RankedMass => s.1) measurable_rankedMass_apply)
noncomputable def rankedPaintboxKernel : Kernel RankedMass EInf where
  toFun s := paintboxLaw s.1
  measurable' := measurable_rankedPaintboxLaw
instance rankedPaintboxKernel_isMarkovKernel : IsMarkovKernel rankedPaintboxKernel :=
  ⟨fun s => (show IsProbabilityMeasure (paintboxLaw s.1) from inferInstance)⟩
noncomputable def rankedPaintboxMixture (ν : Measure RankedMass) : Measure EInf :=
  rankedPaintboxKernel ∘ₘ ν
instance rankedPaintboxMixture_isProbabilityMeasure (ν : Measure RankedMass)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (rankedPaintboxMixture ν) := by
  unfold rankedPaintboxMixture
  infer_instance
end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache
set_main_module Rhone.Coalescent.TajimaVarianceModel
namespace Rhone.Coalescent
attribute [-instance] T35Space.toT0Space CompletelyRegularSpace.instRegularSpace
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
abbrev KingmanMutationHistory (n : ℕ) :=
  (ℕ → Finpartition (Finset.univ : Finset (Fin n))) × (ℕ → ℝ)
abbrev KingmanMutationBranch (n : ℕ) := Fin (n - 1) × Finset (Fin n)
noncomputable def kingmanBranchPairWeight (n : ℕ) (B : Finset (Fin n)) : ℝ :=
  2 * (B.card : ℝ) * (n - B.card) / ((n : ℝ) * (n - 1))
noncomputable def kingmanBranchMutationRate (n : ℕ) (θ : ℝ≥0)
    (h : KingmanMutationHistory n) (b : KingmanMutationBranch n) : ℝ≥0 :=
  ⟨if b.2 ∈ (h.1 b.1.val).parts ∧ 1 < (h.1 b.1.val).parts.card then
      max 0 ((θ : ℝ) / 2 *
        (Rhone.Coalescent.partitionChain (Fin n)).holdTime h b.1.val)
    else 0, by split_ifs <;> positivity⟩
theorem measurable_kingmanBranchMutationRate (n : ℕ) (θ : ℝ≥0)
    (b : KingmanMutationBranch n) :
    Measurable (fun h : KingmanMutationHistory n => kingmanBranchMutationRate n θ h b) := by
  apply Measurable.subtype_mk
  unfold Rhone.MarkovChain.RateChain.holdTime
  apply Measurable.ite
  · have hm : Measurable (fun h : KingmanMutationHistory n => h.1 b.1.val) :=
      (measurable_pi_apply b.1.val).comp measurable_fst
    exact hm (MeasurableSet.of_discrete (s :=
      {π : Finpartition (Finset.univ : Finset (Fin n)) |
        b.2 ∈ π.parts ∧ 1 < π.parts.card}))
  · have hr : Measurable (Rhone.Coalescent.partitionChain (Fin n)).rate :=
      Measurable.of_discrete
    fun_prop
  · fun_prop
noncomputable def kingmanBranchMutationKernel (n : ℕ) (θ : ℝ≥0) :
    Kernel (KingmanMutationHistory n) (KingmanMutationBranch n → ℕ) where
  toFun h := Measure.pi (fun b : KingmanMutationBranch n =>
    poissonMeasure (kingmanBranchMutationRate n θ h b))
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he : (fun h : KingmanMutationHistory n =>
        Measure.pi (fun b : KingmanMutationBranch n =>
          poissonMeasure (kingmanBranchMutationRate n θ h b)) s) =
        fun h => ∑' x : KingmanMutationBranch n → ℕ,
          s.indicator (fun x =>
            Measure.pi (fun b : KingmanMutationBranch n =>
              poissonMeasure (kingmanBranchMutationRate n θ h b)) {x}) x := by
      funext h
      exact (Measure.tsum_indicator_apply_singleton _ s hs).symm
    rw [he]
    apply Measurable.tsum
    intro x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, Measure.pi_singleton, poissonMeasure_singleton]
      apply Finset.measurable_prod
      intro b _
      have hb := measurable_kingmanBranchMutationRate n θ b
      fun_prop
    · simp only [Set.indicator_of_notMem hx]
      exact measurable_const
instance kingmanBranchMutationKernel_markov (n : ℕ) (θ : ℝ≥0) :
    IsMarkovKernel (kingmanBranchMutationKernel n θ) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (Measure.pi (fun b : KingmanMutationBranch n =>
      poissonMeasure (kingmanBranchMutationRate n θ h b)))
    infer_instance
noncomputable def markedKingmanLaw (n : ℕ) (θ : ℝ≥0) :
    Measure (KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) :=
  ((Rhone.Coalescent.partitionChain (Fin n)).jumpHoldLaw ⊥).compProd
    (kingmanBranchMutationKernel n θ)
instance markedKingmanLaw_probability (n : ℕ) (θ : ℝ≥0) :
    IsProbabilityMeasure (markedKingmanLaw n θ) := by
  unfold markedKingmanLaw
  infer_instance
end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Combinatorics.CycleIndex
namespace Rhone.Combinatorics
open Finset Polynomial
variable {F : Type*} [Field F]
def partWeight (F : Type*) [Field F] (s : Multiset ℕ) : F :=
  ((s.prod : F) * ∏ j ∈ s.toFinset, ((s.count j).factorial : F))⁻¹
end Rhone.Combinatorics

clear_aux_proof_cache
set_main_module Rhone.Diffusion.WeakSelectionGenerator
namespace Rhone.Diffusion
open MvPolynomial Finset LinearAlgebra.Recursion Analysis.TruncationRemainder
variable {KA KB : ℕ}
noncomputable def margA (i : Fin KA) : MvPolynomial (Fin KA × Fin KB) ℝ := ∑ j, X (i, j)
noncomputable def margB (j : Fin KB) : MvPolynomial (Fin KA × Fin KB) ℝ := ∑ i, X (i, j)
noncomputable def selDrift (i₀ : Fin KA) :
    Derivation ℝ (MvPolynomial (Fin KA × Fin KB) ℝ) (MvPolynomial (Fin KA × Fin KB) ℝ) :=
  mkDerivation ℝ fun ij => X ij * (C (if ij.1 = i₀ then 1 else 0) - margA i₀)
end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocusGenerator
namespace Rhone.Diffusion
open MvPolynomial Finset LinearAlgebra.Recursion Analysis.TruncationRemainder
variable {KA KB : ℕ}
def gameteSimplex (KA KB : ℕ) : Set (Fin KA × Fin KB → ℝ) :=
  {x | (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}
noncomputable def neutralDrift (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (g : Fin KA × Fin KB) : MvPolynomial (Fin KA × Fin KB) ℝ :=
  C θA * (C (πA g.1) * margB g.2 - X g) + C θB * (C (πB g.2) * margA g.1 - X g) +
    C ρ * (margA g.1 * margB g.2 - X g)
noncomputable def neutralGenerator (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) : MvPolynomial (Fin KA × Fin KB) ℝ :=
  (∑ g, ∑ h, X g * (C (if g = h then 1 else 0) - X h) * pderiv g (pderiv h f)) +
    ∑ g, neutralDrift θA θB ρ πA πB g * pderiv g f
noncomputable def twoLocusGenerator (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (i₀ : Fin KA) (σ : ℝ) (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    MvPolynomial (Fin KA × Fin KB) ℝ :=
  neutralGenerator θA θB ρ πA πB f + C σ * selDrift i₀ f
end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocusMaximumPrinciple
namespace Rhone.Diffusion
open MvPolynomial Finset
variable {G : Type*}
variable [Fintype G]
variable [DecidableEq G]
variable {KA KB : ℕ}
theorem isCompact_gameteSimplex : IsCompact (gameteSimplex KA KB) := by
  have hsub : gameteSimplex KA KB ⊆ Set.Icc 0 1 := by
    intro x hx
    refine ⟨fun g => hx.1 g, fun g => ?_⟩
    have h := single_le_sum (fun h _ => hx.1 h) (mem_univ g)
    rw [hx.2] at h
    exact h
  have hclosed : IsClosed (gameteSimplex KA KB) := by
    have : gameteSimplex KA KB = (⋂ g, {x : Fin KA × Fin KB → ℝ | 0 ≤ x g}) ∩
        {x | ∑ g, x g = 1} := by
      ext x
      simp [gameteSimplex]
    rw [this]
    exact (isClosed_iInter fun g => isClosed_le continuous_const (continuous_apply g)).inter
      (isClosed_eq (continuous_finsetSum _ fun g _ => continuous_apply g) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub
end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.TwoLocusStationary
namespace Rhone.Diffusion
open MvPolynomial Finset Set MeasureTheory
variable {KA KB : ℕ}
instance instCompactSpaceGameteSimplex : CompactSpace (gameteSimplex KA KB) :=
  isCompact_iff_compactSpace.mp isCompact_gameteSimplex
def IsStationaryLaw (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (i₀ : Fin KA) (σ : ℝ)
    (ν : Measure (gameteSimplex KA KB)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
    ∫ x, eval (x : Fin KA × Fin KB → ℝ) (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∂ν = 0
end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Probability.Ewens
namespace Rhone.Probability
open Finset Polynomial Rhone.Combinatorics
variable {F : Type*} [Field F]
noncomputable def esf (θ : F) {n : ℕ} (p : Nat.Partition n) : F :=
  (n.factorial : F) * θ ^ p.parts.card * partWeight F p.parts / (ascPochhammer F n).eval θ
end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.Probability.InfiniteAlleles.Esf
namespace Rhone.Probability.InfiniteAlleles
open Finset Filter Topology LinearAlgebra.Recursion LinearAlgebra.Recursion.Config
section Tail
variable {F : Type*} [Field F]
def risingTail (y : F) (k : ℕ) : F := ∏ r ∈ Finset.Ico 1 k, (y + (r : ℕ))
end Tail
variable {KA KB : ℕ} {θA θB ρ : ℝ}
end Rhone.Probability.InfiniteAlleles

clear_aux_proof_cache
set_main_module Rhone.Statistics.AllelicPartition
namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
def sameAllele (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ))
    (a b : Fin n) : Prop :=
  ∀ br : Coalescent.KingmanMutationBranch n, (a ∈ br.2 ↔ ¬ b ∈ br.2) → x.2 br = 0
instance instDecidableRelSameAllele (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)) :
    DecidableRel (sameAllele n x) := fun a b =>
  inferInstanceAs (Decidable
    (∀ br : Coalescent.KingmanMutationBranch n, (a ∈ br.2 ↔ ¬ b ∈ br.2) → x.2 br = 0))
theorem sameAllele_refl (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ))
    (a : Fin n) : sameAllele n x a a := fun _ h => absurd h (by tauto)
theorem sameAllele_symm {n : ℕ}
    {x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)}
    {a b : Fin n} (h : sameAllele n x a b) : sameAllele n x b a :=
  fun br hbr => h br (by tauto)
theorem sameAllele_trans {n : ℕ}
    {x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)}
    {a b c : Fin n} (hab : sameAllele n x a b) (hbc : sameAllele n x b c) :
    sameAllele n x a c := by
  intro br hbr
  by_cases h : (a ∈ br.2 ↔ ¬ b ∈ br.2)
  · exact hab br h
  · exact hbc br (by tauto)
def allelicSetoid (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)) :
    Setoid (Fin n) where
  r := sameAllele n x
  iseqv := ⟨sameAllele_refl n x, sameAllele_symm, sameAllele_trans⟩
instance instDecidableRelAllelicSetoid (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)) :
    DecidableRel (allelicSetoid n x).r :=
  instDecidableRelSameAllele n x
def allelicFinpartition (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)) :
    Finpartition (univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (allelicSetoid n x)
noncomputable def allelicPartition (n : ℕ)
    (x : Coalescent.KingmanMutationHistory n × (Coalescent.KingmanMutationBranch n → ℕ)) :
        Nat.Partition n
        where
  parts := (allelicFinpartition n x).parts.val.map Finset.card
  parts_pos := by
    intro i hi
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hi
    exact Finset.card_pos.2 ((allelicFinpartition n x).nonempty_of_mem_parts hB)
  parts_sum := by
    have h := (allelicFinpartition n x).sum_card_parts
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
end Rhone.Statistics

clear_aux_proof_cache
set_main_module Rhone.Statistics.EwensLabellingSum
namespace Rhone.Statistics
open Finset Polynomial Rhone.Combinatorics MarkovChain Probability
variable {κ : Type*} [DecidableEq κ]
def labelType (M : Multiset κ) : Multiset ℕ :=
  M.toFinset.val.map fun t => M.count t
variable (κ) [Fintype κ]
end Rhone.Statistics

clear_aux_proof_cache
set_main_module Rhone.Statistics.AllelicPartitionEwens
namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Finset MarkovChain Coalescent Rhone.Combinatorics
open scoped NNReal ENNReal
section matching
variable {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
  {P : Finpartition (univ : Finset α)} {c : α → κ}
def labelsMatch (P : Finpartition (univ : Finset α)) (c : α → κ) : Prop :=
  ∀ a b, (b ∈ P.part a ↔ c a = c b)
instance instDecidableLabelsMatch (P : Finpartition (univ : Finset α)) (c : α → κ) :
    Decidable (labelsMatch P c) := by
  unfold labelsMatch
  infer_instance
end matching
variable {n : ℕ}
end Rhone.Statistics

clear_aux_proof_cache
set_main_module Rhone.Statistics.SiteFrequencySpectrum.KingmanThreeSfsSignedCovariance
namespace Rhone.Statistics
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
private noncomputable def s : ℝ := 1 / 10000
private noncomputable def δ : ℝ := 1 / 10000000000
private noncomputable def U (x : ℝ × ℝ) : ℝ := x.1 / 3
private def V (x : ℝ × ℝ) : ℝ := x.2
private noncomputable def R (x : ℝ × ℝ) : ℝ := max 0 (s - U x)
private noncomputable def C (x : ℝ × ℝ) : ℝ := max 0 (R x - V x)
private noncomputable def W (x : ℝ × ℝ) : ℝ := max 0 (V x - R x)
private noncomputable def E (x : ℝ × ℝ) : ℝ := -C x + δ * W x
private noncomputable def B (x : ℝ × ℝ) : ℝ := E x + 3 * δ * max 0 (U x - s)
end Rhone.Statistics

clear_aux_proof_cache

set_main_module Palomar.PoissonDirichletAndKAlleleEwens.Challenge

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Set LinearAlgebra.Recursion
open scoped NNReal BoundedContinuousFunction

/-- Background: berestycki2009, sec. 1.1, Definition 1.1. -/
local instance ewensFiniteStateMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) := ⊤

variable {KA KB : ℕ}

/-- Model: ethier_kurtz1986, ch. 4, sec. 3. -/
structure IsTwoLocusProcessLaw (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (i₀ : Fin KA) (σ : ℝ) (ν : Measure (Diffusion.gameteSimplex KA KB))
    (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  initial : P.map (fun w => w 0) = ν.map Subtype.val
  mem : ∀ᵐ w ∂P, ∀ t, w t ∈ Diffusion.gameteSimplex KA KB
  martingale : ∀ f : MvPolynomial (Fin KA × Fin KB) ℝ, ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
      ∫ w, (eval (w t) f - eval (w s) f -
          ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (Diffusion.twoLocusGenerator θA θB ρ πA πB i₀ σ f)) *
        h (fun j => w (r j)) ∂P = 0

/-- Stationary continuous-time path process law for the finite-type two-locus diffusion.
Model: ethier_kurtz1986, ch. 4, sec. 9. -/
def IsProcessStationary (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (i₀ : Fin KA)
    (σ : ℝ) (ν : Measure (Diffusion.gameteSimplex KA KB))
        (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)) :
    Prop :=
  IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P ∧
    ∀ t : ℝ≥0, P.map (fun w => w t) = ν.map Subtype.val

end Rhone.Coalescent

namespace Rhone.Probability.FlemingViotEwens

open MeasureTheory Finset Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent Rhone.Coalescent.EsfPair
open Rhone.Coalescent.ExchangeablePartition
open Rhone.Diffusion Rhone.Probability Rhone.Probability.InfiniteAlleles Rhone.Statistics
open scoped NNReal ENNReal ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace

/-- Unique dust-free Poisson–Dirichlet(`θ`) equilibrium directing law on `RankedMass` whose
`n`-sample labelled and unlabelled allelic partition laws coincide with `esfPart` and `esf`. -/
theorem existsUnique_poissonDirichlet_ewens {θ : ℝ} (hθ : 0 < θ) :
    ∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧
      (∀ᵐ s ∂ρ, s.1 0 = 0) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))),
        (rankedPaintboxMixture ρ).map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) {P} =
          ENNReal.ofReal (esfPart n θ P.parts)) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ) (p : Nat.Partition n),
        (rankedPaintboxMixture ρ).real
          {R | (finitePartitionOfSetoid (Setoid.comap e R)).parts.val.map Finset.card =
            p.parts} = esf θ p) := by
  sorry

end Rhone.Probability.FlemingViotEwens

namespace Rhone.Diffusion

open MeasureTheory Finset Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent Rhone.Coalescent.EsfPair
open Rhone.Probability Rhone.Probability.InfiniteAlleles Rhone.Statistics
open scoped NNReal ENNReal

/-- Uniform parent-independent mutation weights on `Fin K`. -/
noncomputable def kAlleleUniformPi (K : ℕ) : Fin K → ℝ := fun _ => (1 : ℝ) / K

/-- Existence of a stationary continuous-time path process and uniqueness of the stationary
probability law for the neutral `K`-allele Wright–Fisher diffusion with uniform PIM. -/
theorem existsUnique_kAlleleStationaryLaw {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (ν : Measure (gameteSimplex K 1)) (P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      IsProcessStationary θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν P ∧
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν ∧
      ∀ ν', IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν' →
        ν' = ν := by
  sorry

/-- Exact equilibrium sampling moment of an ordered `n`-sample from the stationary `K`-allele
Wright–Fisher diffusion: equals the Dirichlet(`θ/K`, …, `θ/K`) multinomial moment `qOne`. -/
theorem kAlleleStationary_sampleMoment {K n : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν)
    (σ : Fin n → Fin K) :
    (∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν) =
      qOne θ (kAlleleUniformPi K) (fun i => countIn σ i Finset.univ) := by
  sorry

/-- Equilibrium probability that an i.i.d. `n`-sample from a `K`-allele simplex law `ν` induces
the labelled set partition `P`. -/
noncomputable def kAlleleLabelledPartitionProb {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (labelsMatch P),
    ∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν

/-- Equilibrium probability that an i.i.d. `n`-sample from a `K`-allele simplex law `ν` induces
the unlabelled integer partition `p : Nat.Partition n`. -/
noncomputable def kAllelePartitionProb {K n : ℕ} (ν : Measure (gameteSimplex K 1))
    (p : Nat.Partition n) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin K =>
      labelType ((Finset.univ : Finset (Fin n)).val.map σ) = p.parts),
    ∫ x, (∏ a : Fin n, (x : Fin K × Fin 1 → ℝ) (σ a, 0)) ∂ν

/-- Exact finite-`K` equilibrium labelled partition probability for the neutral `K`-allele
Wright–Fisher diffusion. -/
theorem kAlleleLabelledPartitionProb_eq {K n : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ)
    {ν : Measure (gameteSimplex K 1)}
    (hν : IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 ν)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    kAlleleLabelledPartitionProb ν P =
      ((K.descFactorial P.parts.card : ℕ) : ℝ) / (K : ℝ) ^ P.parts.card *
        ((θ ^ P.parts.card * ∏ B ∈ P.parts, risingTail (θ / K) B.card) / rising θ n) := by
  sorry

/-- Infinite-alleles limit (`K → ∞`) of the stationary `K`-allele Wright–Fisher diffusion's
unlabelled `n`-sample allelic partition law equals `esf θ p`. -/
theorem tendsto_kAllelePartitionProb_esf {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw θ 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ)) ⟨0, hK⟩ 0 (ν K hK))
    (p : Nat.Partition n) :
    Tendsto (fun K : ℕ =>
      if hK : 0 < K then kAllelePartitionProb (ν K hK) p else 0)
      atTop (𝓝 (esf θ p)) := by
  sorry

/-- Packaged existence + uniqueness + equilibrium `K → ∞` ESF limit + Kingman dual bridge for
the Wright–Fisher diffusion with mutation. -/
theorem wfDiffusion_kAllele_ewens_limit {θ : ℝ≥0} (hθ : 0 < (θ : ℝ)) :
    ∃ (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K 1))
      (P : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin 1 → ℝ)),
      (∀ (K : ℕ) (hK : 0 < K),
        IsProcessStationary (θ : ℝ) 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ))
          ⟨0, hK⟩ 0 (ν K hK) (P K hK) ∧
        (∀ ν', IsStationaryLaw (θ : ℝ) 1 0 (kAlleleUniformPi K) (fun _ : Fin 1 => (1 : ℝ))
          ⟨0, hK⟩ 0 ν' → ν' = ν K hK)) ∧
      (∀ (n K : ℕ) (hK : 0 < K),
        (∑ p : Nat.Partition n, kAllelePartitionProb (ν K hK) p) = 1) ∧
      (∀ (n : ℕ) (p : Nat.Partition n),
        Tendsto (fun K : ℕ =>
          if hK : 0 < K then kAllelePartitionProb (ν K hK) p else 0)
          atTop (𝓝 (esf (θ : ℝ) p)) ∧
        esf (θ : ℝ) p =
          (n.factorial : ℝ) / (ascPochhammer ℝ n).eval (θ : ℝ) *
            ∏ j ∈ Finset.Icc 1 n,
              ((θ : ℝ) / j) ^ p.parts.count j / ((p.parts.count j).factorial : ℝ) ∧
        esf (θ : ℝ) p =
          (markedKingmanLaw n θ).real {x | allelicPartition n x = p}) := by
  sorry

end Rhone.Diffusion

noncomputable section

namespace Rhone.Statistics.MoranEwensGenealogy

open Finset

variable {N : ℕ} {κ : Type*} [DecidableEq κ]

/-- An event records either a parent/death pair or a mutation death position.
Parent positions in mutation events have been summed out. -/
abbrev Event (N : ℕ) := (Fin N × Fin N) ⊕ Fin N

def eventWeight (u : ℝ) : Event N → ℝ :=
  Sum.elim (fun _ => (1 - u) / (N : ℝ)^2) (fun _ => u / (N : ℝ))

/-- The forward effect of the same Moran event. A mutation uses the fresh
allele supplied with that event. -/
def forwardEvent {α : Type*} (e : Event N) (fresh : α) (types : Fin N → α) : Fin N → α :=
  e.elim (fun pd => Function.update types pd.2 (types pd.1))
    (fun d => Function.update types d fresh)

/-- One spare allele name is enough to model the equality patterns of the
infinite-alleles process. A mutation always uses a name absent from the whole
pre-event population, even when the parent is the death position. -/
abbrev Roster (N : ℕ) := Fin N → Fin (N + 1)

open Classical in
/-- Shape of the actual allelic partition observed at distinct physical positions. -/
def sampleFinpartition {m : ℕ} (z : Roster N) (sample : Fin m ↪ Fin N) :
    Finpartition (univ : Finset (Fin m)) :=
  Finpartition.ofSetoid (Setoid.ker (fun j => z (sample j)))

end Rhone.Statistics.MoranEwensGenealogy

end

namespace Rhone.Palomar.PoissonDirichletAndKAlleleEwens

open Finset Matrix MeasureTheory
open Rhone.Coalescent Rhone.Statistics Rhone.Statistics.MoranEwensGenealogy
open scoped NNReal

/-- One-step transition probability matrix induced by a finite Moran event action. -/
noncomputable def eventTransition {N : ℕ} {S : Type*} [DecidableEq S] (u : ℝ)
    (action : Event N → S → S) (x y : S) : ℝ :=
  ∑ e : Event N, if action e x = y then eventWeight u e else 0

/-- At any stationary law of the actual finite Moran roster chain (which exists for every
`N > 0` and `0 < u < 1`), the unordered sample size-profile probabilities at any fixed physical
embedding `sample : Fin m ↪ Fin N` obey Ewens' sampling formula with `θ = N u / (1 - u)`.
Source: trajstman1974. Background: ewens1972; kelly1977; berestycki2009. -/
theorem stationarySampleProfile_eq_esf {N : ℕ} (hN : 0 < N) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1) :
    ∃ (fresh : Roster N → Fin (N + 1)) (C : Rhone.MarkovChain.FinChain (Roster N)),
      (∀ z i, fresh z ≠ z i) ∧
      (∀ z z', C.P z z' = eventTransition u (fun e w => forwardEvent e (fresh w) w) z z') ∧
      (∃ π : Roster N → ℝ, (∀ z, 0 ≤ π z) ∧ (∑ z, π z = 1) ∧ π ᵥ* C.P = π) ∧
      (∀ (π : Roster N → ℝ), (∑ z, π z = 1) → π ᵥ* C.P = π →
        ∀ (m : ℕ) (sample : Fin m ↪ Fin N) (profile : Nat.Partition m),
          (∑ z, π z *
            (if (sampleFinpartition z sample).parts.val.map Finset.card = profile.parts
              then 1 else 0)) =
            Rhone.Probability.esf ((N : ℝ) * u / (1 - u)) profile) := by
  sorry

end Rhone.Palomar.PoissonDirichletAndKAlleleEwens
