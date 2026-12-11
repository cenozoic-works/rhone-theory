/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # The infinite exchangeable Ewens partition law -/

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
set_main_module Rhone.Combinatorics.StirlingSetPartitions

namespace Rhone.Combinatorics

open Finset

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

def IsSetPartition (s : Finset α) (ζ : Finset (Finset α)) : Prop :=
  ∅ ∉ ζ ∧ (∀ B ∈ ζ, B ⊆ s) ∧ (∀ B ∈ ζ, ∀ C ∈ ζ, B ≠ C → Disjoint B C) ∧
    ∀ x ∈ s, ∃ B ∈ ζ, x ∈ B

def addElem (a : α) (ζ : Finset (Finset α)) : Option (Finset α) → Finset (Finset α)
  | none => insert {a} ζ
  | some B => insert (insert a B) (ζ.erase B)

section Basic

variable {s : Finset α} {ζ : Finset (Finset α)} {a : α}

theorem isSetPartition_addElem (hζ : IsSetPartition s ζ) (ha : a ∉ s) {o : Option (Finset α)}
    (ho : o ∈ insertNone ζ) : IsSetPartition (insert a s) (addElem a ζ o) := by
  obtain ⟨h0, hsub, hdis, hcov⟩ := hζ
  have hnot : ∀ B ∈ ζ, a ∉ B := fun B hB h => ha (hsub B hB h)
  have hsub' : ∀ B ∈ ζ, B ⊆ insert a s := fun B hB => (hsub B hB).trans (subset_insert _ _)
  cases o with
  | none =>
    refine ⟨by simp [addElem, h0, eq_comm (a := ∅)], by simpa [addElem] using hsub', ?_, ?_⟩
    · simp only [addElem, forall_mem_insert, disjoint_singleton_left, disjoint_singleton_right]
      exact ⟨⟨fun h => (h rfl).elim, fun C hC _ => hnot C hC⟩,
        fun B hB => ⟨fun _ => hnot B hB, hdis B hB⟩⟩
    · intro x hx
      by_cases hxa : x = a
      · exact ⟨{a}, mem_insert_self _ _, by simp [hxa]⟩
      · obtain ⟨B, hB, hxB⟩ := hcov x ((mem_insert.1 hx).resolve_left hxa)
        exact ⟨B, mem_insert_of_mem hB, hxB⟩
  | some B =>
    have hB : B ∈ ζ := by simpa using ho
    refine ⟨by simp [addElem, h0, eq_comm (a := ∅)], ?_, ?_, ?_⟩
    · simpa [addElem] using ⟨insert_subset_insert a (hsub B hB), fun C _ hC => hsub' C hC⟩
    · have hd : ∀ C ∈ ζ.erase B, Disjoint (insert a B) C := fun C hC =>
        disjoint_insert_left.2 ⟨hnot C (mem_of_mem_erase hC),
          hdis B hB C (mem_of_mem_erase hC) (Ne.symm (ne_of_mem_erase hC))⟩
      simp only [addElem, forall_mem_insert]
      exact ⟨⟨fun h => (h rfl).elim, fun C hC _ => hd C hC⟩,
        fun C hC => ⟨fun _ => (hd C hC).symm,
          fun D hD => hdis C (mem_of_mem_erase hC) D (mem_of_mem_erase hD)⟩⟩
    · intro x hx
      by_cases hxB : x = a ∨ x ∈ B
      · exact ⟨insert a B, mem_insert_self _ _, mem_insert.2 hxB⟩
      · obtain ⟨C, hC, hxC⟩ := hcov x ((mem_insert.1 hx).resolve_left (not_or.1 hxB).1)
        exact ⟨C, mem_insert_of_mem (mem_erase.2 ⟨fun h => (not_or.1 hxB).2 (h ▸ hxC), hC⟩), hxC⟩

end Basic

def finpartitionOfSetPartition {s : Finset α} {ζ : Finset (Finset α)} (h : IsSetPartition s ζ) :
    Finpartition s where
  parts := ζ
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B hB C hC hne
    exact h.2.2.1 B hB C hC hne
  sup_parts := by
    apply le_antisymm
    · exact Finset.sup_le (fun B hB => h.2.1 B hB)
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := h.2.2.2 x hx
      exact mem_sup.2 ⟨B, hB, hxB⟩
  bot_notMem := by simpa using h.1

end Rhone.Combinatorics

clear_aux_proof_cache
set_main_module Rhone.Probability.ChineseRestaurant

namespace Rhone.Probability
set_option linter.style.openClassical false

open Finset
open scoped ENNReal Classical

def initSeg (N m : ℕ) : Finset (Fin N) := univ.filter (fun i => i.val < m)

theorem mem_initSeg {N m : ℕ} {i : Fin N} : i ∈ initSeg N m ↔ i.val < m := by
  simp [initSeg]

theorem initSeg_self (N : ℕ) : initSeg N N = univ := by
  ext i
  simp [mem_initSeg]

theorem initSeg_zero (N : ℕ) : initSeg N 0 = ∅ := by
  ext i
  simp [mem_initSeg]

theorem insert_initSeg {N m : ℕ} (h : m < N) :
    insert (⟨m, h⟩ : Fin N) (initSeg N m) = initSeg N (m + 1) := by
  ext i
  simp only [mem_insert, mem_initSeg, Fin.ext_iff]
  omega

theorem notMem_initSeg {N m : ℕ} (h : m < N) : (⟨m, h⟩ : Fin N) ∉ initSeg N m := by
  simp [mem_initSeg]

theorem card_initSeg {N m : ℕ} (h : m ≤ N) : (initSeg N m).card = m := by
  simp [initSeg, Fin.card_filter_val_lt, h]

theorem sum_card_of_isSetPartition {α : Type*} [DecidableEq α] {s : Finset α}
    {ζ : Finset (Finset α)} (hζ : Combinatorics.IsSetPartition s ζ) : ∑ B ∈ ζ, B.card = s.card :=
  (Combinatorics.finpartitionOfSetPartition hζ).sum_card_parts

noncomputable def crpWeight {α : Type*} (θ : ℝ) (m : ℕ) (ζ : Finset (Finset α)) :
    Option (Finset α) → ℝ≥0∞
  | none => ENNReal.ofReal (θ / (θ + m))
  | some B => if B ∈ ζ then ENNReal.ofReal ((B.card : ℝ) / (θ + m)) else 0

theorem sum_crpWeight {α : Type*} [DecidableEq α] {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (ζ : Finset (Finset α)) (hζ : ∑ B ∈ ζ, B.card = m) :
    ∑ o ∈ insertNone ζ, crpWeight θ m ζ o = 1 := by
  have hm : 0 < θ + m := by positivity
  have hs : ∀ B ∈ ζ, crpWeight θ m ζ (some B) = ENNReal.ofReal ((B.card : ℝ) / (θ + m)) :=
    fun B hB => by simp [crpWeight, hB]
  rw [sum_insertNone, sum_congr rfl hs, crpWeight,
    ← ENNReal.ofReal_sum_of_nonneg fun B _ => by positivity,
    ← ENNReal.ofReal_add (by positivity) (sum_nonneg fun B _ => by positivity), ← sum_div,
    ← add_div, ← Nat.cast_sum, hζ, div_self hm.ne', ENNReal.ofReal_one]

noncomputable def crpStep (θ : ℝ) (N m : ℕ) (ζ : Finset (Finset (Fin N))) :
    PMF (Finset (Finset (Fin N))) :=
  if h : 0 < θ ∧ m < N ∧ ∑ B ∈ ζ, B.card = m then
    (PMF.ofFinset (crpWeight θ m ζ) (insertNone ζ) (sum_crpWeight h.1 ζ h.2.2)
      (by
        intro o ho
        cases o with
        | none => simp at ho
        | some B =>
          have : B ∉ ζ := fun hB => ho (by simpa using hB)
          simp [crpWeight, this])).map (Combinatorics.addElem ⟨m, h.2.1⟩ ζ)
  else PMF.pure ζ

noncomputable def crp (θ : ℝ) (N : ℕ) : ℕ → PMF (Finset (Finset (Fin N)))
  | 0 => PMF.pure ∅
  | m + 1 => (crp θ N m).bind (crpStep θ N m)

theorem isSetPartition_of_mem_support_crp {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} (hm : m ≤ N)
    {ζ : Finset (Finset (Fin N))} (h : ζ ∈ (crp θ N m).support) :
    Combinatorics.IsSetPartition (initSeg N m) ζ := by
  induction m generalizing ζ with
  | zero =>
    rw [crp, PMF.mem_support_pure_iff] at h
    subst h
    rw [initSeg_zero]
    exact ⟨by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    rw [crp, PMF.mem_support_bind_iff] at h
    obtain ⟨η, hη, h⟩ := h
    have hp := ih (by omega) hη
    rw [crpStep, dite_eq_left ⟨hθ, hm, by
      rw [sum_card_of_isSetPartition hp, card_initSeg (by omega)]⟩, PMF.mem_support_map_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    rw [← insert_initSeg hm]
    exact Combinatorics.isSetPartition_addElem hp (notMem_initSeg hm)
      ((PMF.mem_support_ofFinset_iff _ _ _).1 ho).1

noncomputable def crpPartition {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    PMF (Finpartition (Finset.univ : Finset (Fin N))) :=
  PMF.ofFintype (fun P => crp θ N N P.parts) (by
    rw [← (crp θ N N).tsum_coe, tsum_fintype]
    refine Fintype.sum_of_injective _ (fun P Q h => Finpartition.ext h) _ _ (fun ζ hζ => ?_)
      fun _ => rfl
    rw [PMF.apply_eq_zero_iff]
    intro h
    have hζ' := isSetPartition_of_mem_support_crp hθ le_rfl h
    rw [initSeg_self] at hζ'
    exact hζ ⟨Combinatorics.finpartitionOfSetPartition hζ', rfl⟩)

end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.InfinitePartitions

namespace Rhone.Coalescent.ExchangeablePartition

abbrev EInf := Setoid ℕ

def restrictInf (n : ℕ) (R : EInf) : Setoid (Fin n) := Setoid.comap (fun i : Fin n ↦ (i : ℕ)) R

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
set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxConstruction

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Nat

def permAction (σ : Equiv.Perm ℕ) (R : Setoid ℕ) : Setoid ℕ := Setoid.comap σ.symm R

end Rhone.Coalescent.ExchangeablePartition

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
set_main_module Rhone.Coalescent.ExchangeablePartition.EwensProjectiveLaw

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability

local instance ewensFiniteStateMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) := ⊤

local instance ewensFiniteStateDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Finpartition (Finset.univ : Finset (Fin n))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.ExchangeablePartition.InfiniteEwensPartitions

namespace Rhone.Coalescent
open Finset MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition

attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

noncomputable def finitePartitionRestriction (n : ℕ) (R : EInf) :
    Finpartition (Finset.univ : Finset (Fin n)) := finitePartitionOfSetoid (restrictInf n R)

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Palomar.InfiniteEwens.Challenge

namespace Rhone.Coalescent

open MeasureTheory Rhone.Probability ExchangeablePartition
open scoped ExchangeablePartition
attribute [local instance] ewensFiniteStateMeasurableSpace ewensFiniteStateDiscreteMeasurableSpace

/-- Source: berestycki2009, sec. 1.3.1, eq. (8), Thm 1.6, pp. 17–19. -/
theorem ewensPartitionLaw_unique {θ : ℝ} (hθ : 0 < θ) (ν κ : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure)
    (hκ : ∀ n, κ.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) :
    ν = κ := by
  sorry

/--
Source: berestycki2009, sec. 1.3.1, Thms 1.5 and 1.6, pp. 17–19. Background: berestycki2009,
sec. 1.1, Definition 1.1, p. 8. -/
theorem ewensPartitionLaw_sampling {θ : ℝ} (hθ : 0 < θ) (ν : Measure EInf)
    (hν : ∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure)
    {n : ℕ} (e : Fin n ↪ ℕ) :
    ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
      (crpPartition hθ n).toMeasure := by
  sorry

/--
Source: berestycki2009, sec. 1.3.1, eq. (8) and the paragraph after it, Thms 1.5 and 1.6,
pp. 17–19. Background: berestycki2009, sec. 1.1, Definition 1.1, p. 8. -/
theorem infiniteEwensLaw_existsUnique {θ : ℝ} (hθ : 0 < θ) :
    ∃! ν : Measure EInf, IsProbabilityMeasure ν ∧
      (∀ n, ν.map (finitePartitionRestriction n) = (crpPartition hθ n).toMeasure) ∧
      (∀ σ : Equiv.Perm ℕ, ν.map (permAction σ) = ν) ∧
      (∀ (n : ℕ) (e : Fin n ↪ ℕ),
        ν.map (fun R => finitePartitionOfSetoid (Setoid.comap e R)) =
          (crpPartition hθ n).toMeasure) := by
  sorry

end Rhone.Coalescent
