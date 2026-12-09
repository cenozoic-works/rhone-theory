/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Xi.Process
public import Rhone.Coalescent.MohleSagitov.RankedSimplexMass
public import Rhone.Coalescent.StructuredCoalescent
public import Rhone.Coalescent.Xi.NearKingmanGenerator
public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward
public import Rhone.MarkovChain.RateReach
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fundamental-matrix unfolded spectra for structured and multilocus coalescents

Source: hobolth_siri_jegousse_bladt2018, Thm. 2.5, sec. 3, eq. (8), pp. 11, 15–16;
hudson1983, pp. 188–189; durrett2008, sec. 4.6.2; pitman1999, Thm. 6;
schweinsberg2000, Thm. 2. -/

@[expose] public section

namespace Rhone.Statistics.StructuredMultilocusMarkedSfs

open Coalescent Coalescent.ExchangeablePartition Coalescent.MohleSagitov.XiExpansion
open MarkovChain Finset MeasureTheory ProbabilityTheory Rhone.Probability
open scoped ENNReal NNReal Matrix

abbrev Lineage (n L d : ℕ) := (Fin L → Finset (Fin n)) × Fin d

abbrev State (n L d : ℕ) := Finset (Lineage n L d)

def stopped (n L d : ℕ) : Finset (State n L d) :=
  univ.filter fun S => S.card ≤ 1

theorem mem_stopped {n L d : ℕ} {S : State n L d} :
    S ∈ stopped n L d ↔ S.card ≤ 1 := by
  simp [stopped]

instance instDecidablePredNotStopped (n L d : ℕ) :
    DecidablePred (fun S : State n L d => S ∉ stopped n L d) :=
  fun _ => inferInstance

instance instFintypeTransient (n L d : ℕ) :
    Fintype (FinChain.Transient (stopped n L d)) :=
  Subtype.fintype (fun S : State n L d => S ∉ stopped n L d)

instance instDecidableEqTransient (n L d : ℕ) :
    DecidableEq (FinChain.Transient (stopped n L d)) :=
  Subtype.instDecidableEq

def startLineage {n L d : ℕ} (deme : Fin n → Fin d) (j : Fin n) : Lineage n L d :=
  (fun _ => {j}, deme j)

def startState {n L d : ℕ} (deme : Fin n → Fin d) : State n L d :=
  univ.image (startLineage (L := L) deme)

theorem startLineage_injective {n L d : ℕ} (hL : 1 ≤ L) (deme : Fin n → Fin d) :
    Function.Injective (startLineage (L := L) deme) := by
  intro i j h
  have hm := congrFun (congrArg Prod.fst h) ⟨0, by omega⟩
  exact singleton_inj.mp hm

theorem startState_transient {n L d : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L) (deme : Fin n → Fin d) :
    startState (L := L) deme ∉ stopped n L d := by
  rw [mem_stopped, startState, card_image_of_injective _ (startLineage_injective hL deme),
    card_univ, Fintype.card_fin]
  omega

def demeGroup {n L d : ℕ} (S : State n L d) (dm : Fin d) : State n L d :=
  S.filter fun x => x.2 = dm

def mergeBlock {n L d : ℕ} {S : State n L d} (dm : Fin d)
    (B : Finset (demeGroup S dm)) : Lineage n L d :=
  (fun l => B.biUnion fun x => x.val.1 l, dm)

def applyDemeMerger {n L d : ℕ} (S : State n L d) (dm : Fin d)
    (σ : Finpartition (univ : Finset (demeGroup S dm))) : State n L d :=
  (S.filter fun x => x.2 ≠ dm) ∪ σ.parts.image (mergeBlock dm)

def migrateState {n L d : ℕ} (S : State n L d) (x : Lineage n L d) (b : Fin d) :
    State n L d :=
  insert (x.1, b) (S.erase x)

def leftMaterial {n L : ℕ} (g : Fin L) (m : Fin L → Finset (Fin n)) :
    Fin L → Finset (Fin n) :=
  fun l => if l ≤ g then m l else ∅

def rightMaterial {n L : ℕ} (g : Fin L) (m : Fin L → Finset (Fin n)) :
    Fin L → Finset (Fin n) :=
  fun l => if g < l then m l else ∅

def hasMaterial {n L : ℕ} (m : Fin L → Finset (Fin n)) : Prop :=
  ∃ l, (m l).Nonempty

def recombineState {n L d : ℕ} (S : State n L d) (x : Lineage n L d) (g : Fin L) :
    State n L d :=
  insert (leftMaterial g x.1, x.2) (insert (rightMaterial g x.1, x.2) (S.erase x))

private theorem card_parts_lt_of_ne_bot {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Finpartition (univ : Finset α)} (hσ : σ ≠ ⊥) :
    σ.parts.card < Fintype.card α := by
  have hex : ∃ B ∈ σ.parts, 1 < B.card := by
    by_contra h
    apply hσ
    refine eq_of_part_eq fun a => ?_
    rw [part_bot]
    have hmem : σ.part a ∈ σ.parts := σ.part_mem.2 (mem_univ a)
    have hle : (σ.part a).card ≤ 1 := not_lt.mp fun hlt => h ⟨σ.part a, hmem, hlt⟩
    have ha : a ∈ σ.part a := σ.mem_part (mem_univ a)
    ext b
    rw [mem_singleton]
    exact ⟨fun hb => card_le_one.mp hle b hb a ha, fun hb => hb ▸ ha⟩
  obtain ⟨B₀, hB₀, hlt⟩ := hex
  have hsum : ∑ B ∈ σ.parts, B.card = Fintype.card α := by
    simpa only [card_univ] using σ.sum_card_parts
  have hones : σ.parts.card = ∑ _B ∈ σ.parts, 1 := by simp
  rw [← hsum, hones]
  exact sum_lt_sum (fun B hB => card_pos.mpr (σ.nonempty_of_mem_parts hB)) ⟨B₀, hB₀, hlt⟩

private theorem card_applyDemeMerger_lt {n L d : ℕ} (S : State n L d) (dm : Fin d)
    {σ : Finpartition (univ : Finset (demeGroup S dm))} (hσ : σ ≠ ⊥) :
    (applyDemeMerger S dm σ).card < S.card := by
  have hpart : σ.parts.card < (demeGroup S dm).card := by
    simpa only [Fintype.card_coe] using card_parts_lt_of_ne_bot hσ
  have hsplit : (demeGroup S dm).card + (S.filter fun x => x.2 ≠ dm).card = S.card := by
    simpa only [demeGroup, ne_eq] using
      Finset.card_filter_add_card_filter_not (s := S) (p := fun x : Lineage n L d => x.2 = dm)
  have h1 : (applyDemeMerger S dm σ).card ≤
      (S.filter fun x => x.2 ≠ dm).card + (σ.parts.image (mergeBlock dm)).card :=
    card_union_le _ _
  have h2 : (σ.parts.image (mergeBlock dm)).card ≤ σ.parts.card := card_image_le
  omega

private theorem migrateState_ne {n L d : ℕ} {S : State n L d} {x : Lineage n L d}
    (hx : x ∈ S) {b : Fin d} (hb : x.2 ≠ b) : migrateState S x b ≠ S := by
  intro h
  have hmem : x ∈ migrateState S x b := h.symm ▸ hx
  simp only [migrateState, mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and,
    or_false] at hmem
  exact hb (congrArg Prod.snd hmem)

private theorem card_migrateState_le {n L d : ℕ} {S : State n L d} {x : Lineage n L d}
    (hx : x ∈ S) (b : Fin d) : (migrateState S x b).card ≤ S.card := by
  have h1 : (migrateState S x b).card ≤ (S.erase x).card + 1 := card_insert_le _ _
  have h2 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
  omega

open Classical in
noncomputable def mergeEventRate {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (S T : State n L d) : ℝ :=
  ∑ dm : Fin d, ∑ σ : Finpartition (univ : Finset (demeGroup S dm)),
    if σ ≠ ⊥ ∧ applyDemeMerger S dm σ = T then
      (xiPartitionChain (α := demeGroup S dm) Ξ).Q ⊥ σ
    else 0

open Classical in
noncomputable def migEventRate {n L d : ℕ} (M : Fin d → Fin d → ℝ)
    (S T : State n L d) : ℝ :=
  ∑ x ∈ S, ∑ b : Fin d,
    if x.2 ≠ b ∧ migrateState S x b = T then M x.2 b else 0

open Classical in
noncomputable def recEventRate {n L d : ℕ} (gapRho : Fin L → ℝ)
    (S T : State n L d) : ℝ :=
  ∑ x ∈ S, ∑ g : Fin L,
    if hasMaterial (leftMaterial g x.1) ∧ hasMaterial (rightMaterial g x.1) ∧
        recombineState S x g = T then
      gapRho g / 2
    else 0

noncomputable def rawEventRate {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (gapRho : Fin L → ℝ) (S T : State n L d) : ℝ :=
  mergeEventRate Ξ S T + migEventRate M S T + recEventRate gapRho S T

theorem mergeEventRate_nonneg {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (S T : State n L d) : 0 ≤ mergeEventRate Ξ S T := by
  classical
  unfold mergeEventRate
  refine sum_nonneg fun dm _ => sum_nonneg fun σ _ => ?_
  split_ifs with h
  · exact (xiPartitionChain (α := demeGroup S dm) Ξ).off_diag_nonneg ⊥ σ h.1.symm
  · exact le_rfl

theorem migEventRate_nonneg {n L d : ℕ} {M : Fin d → Fin d → ℝ}
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (S T : State n L d) : 0 ≤ migEventRate M S T := by
  classical
  unfold migEventRate
  refine sum_nonneg fun x _ => sum_nonneg fun b _ => ?_
  split_ifs with h
  · exact hM x.2 b h.1
  · exact le_rfl

theorem recEventRate_nonneg {n L d : ℕ} {gapRho : Fin L → ℝ}
    (hρ : ∀ g, 0 ≤ gapRho g) (S T : State n L d) : 0 ≤ recEventRate gapRho S T := by
  classical
  unfold recEventRate
  refine sum_nonneg fun x _ => sum_nonneg fun g _ => ?_
  split_ifs
  · exact div_nonneg (hρ g) zero_le_two
  · exact le_rfl

open Classical in
theorem mergeEventRate_lambdaRankedMeasure {n L d : ℕ} (Λ : Measure ℝ)
    (hf : Λ (Set.Icc 0 1) ≠ ⊤) (S T : State n L d) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) :=
      isFiniteMeasure_lambdaRankedMeasure Λ hf
    mergeEventRate (lambdaRankedMeasure Λ) S T =
      ∑ dm : Fin d, ∑ σ : Finpartition (univ : Finset (demeGroup S dm)),
        if σ ≠ ⊥ ∧ applyDemeMerger S dm σ = T then
          (lambdaPartitionChain (demeGroup S dm) Λ).Q ⊥ σ
        else 0 := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) :=
    isFiniteMeasure_lambdaRankedMeasure Λ hf
  unfold mergeEventRate
  refine sum_congr rfl fun dm _ => sum_congr rfl fun σ _ => ?_
  rw [xiPartitionChain_lambdaRankedMeasure_eq_of_finite_on_interval Λ hf]

noncomputable def kingmanMeasure : Measure RankedMass :=
  Measure.dirac (singleFamilyRankedMass (0 : unitInterval))

instance : IsFiniteMeasure kingmanMeasure := by
  unfold kingmanMeasure
  infer_instance

theorem kingmanMeasure_ne_zero : kingmanMeasure ≠ 0 := by
  intro h
  have hu := congrArg (fun μ : Measure RankedMass => μ Set.univ) h
  rw [kingmanMeasure, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.coe_zero, Pi.zero_apply] at hu
  exact one_ne_zero hu

open Classical in
theorem mergeEventRate_kingman {n L d : ℕ} (S T : State n L d) :
    mergeEventRate kingmanMeasure S T =
      ∑ dm : Fin d, ∑ σ : Finpartition (univ : Finset (demeGroup S dm)),
        if σ ≠ ⊥ ∧ applyDemeMerger S dm σ = T then
          (partitionChain (demeGroup S dm)).Q ⊥ σ
        else 0 := by
  unfold mergeEventRate kingmanMeasure
  have hp : paintboxCollisionMass (singleFamilyRankedMass (0 : unitInterval)) = 0 := by
    rw [paintboxCollisionMass_singleFamilyRankedMass]
    simp
  refine sum_congr rfl fun dm _ => sum_congr rfl fun σ _ => ?_
  by_cases h : σ ≠ ⊥ ∧ applyDemeMerger S dm σ = T
  · rw [ite_eq_left h, ite_eq_left h]
    exact congrFun (congrFun (xiPartitionChain_dirac_zero_Q _ hp) ⊥) σ
  · rw [ite_eq_right h, ite_eq_right h]

noncomputable def genealogyQ {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (gapRho : Fin L → ℝ) (S T : State n L d) : ℝ :=
  if S ∈ stopped n L d then 0
  else rawEventRate Ξ M gapRho S T -
    if S = T then ∑ U, rawEventRate Ξ M gapRho S U else 0

noncomputable def genealogy {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g) : RateChain (State n L d) where
  Q := genealogyQ Ξ M gapRho
  off_diag_nonneg S T hST := by
    unfold genealogyQ
    by_cases hS : S ∈ stopped n L d
    · rw [ite_eq_left hS]
    · rw [ite_eq_right hS, ite_eq_right hST, sub_zero]
      exact add_nonneg
        (add_nonneg (mergeEventRate_nonneg Ξ S T) (migEventRate_nonneg hM S T))
        (recEventRate_nonneg hρ S T)
  row_sum S := by
    unfold genealogyQ
    by_cases hS : S ∈ stopped n L d
    · simp [hS]
    · simp only [ite_eq_right hS, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sub_self]

theorem genealogy_absorbs {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g) :
    (genealogy (n := n) Ξ M hM gapRho hρ).jumpChain.IsAbsorbingSet (stopped n L d) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro S hS
  simp [RateChain.rate, genealogy, genealogyQ, hS]

private theorem top_two_ne_bot :
    (⊤ : Finpartition (univ : Finset (Fin 2))) ≠ ⊥ := by
  intro he
  have h := card_le_card (Finpartition.parts_top_subset (univ : Finset (Fin 2)))
  rw [he, Finpartition.card_bot, card_singleton, card_univ, Fintype.card_fin] at h
  omega

private theorem exists_xi_merger {α : Type*} [Fintype α] [DecidableEq α]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ ≠ 0)
    (hcard : 2 ≤ Fintype.card α) :
    ∃ σ : Finpartition (univ : Finset α),
      σ ≠ ⊥ ∧ 0 < (xiPartitionChain (α := α) Ξ).Q ⊥ σ := by
  classical
  obtain ⟨a, -, b, -, hab⟩ := Finset.one_lt_card.mp
    (by rw [card_univ]; omega : 1 < (univ : Finset α).card)
  let f : Fin 2 → α := fun i => if i = 0 then a else b
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hsum : (∑ σ with restrictAlong f σ = (⊤ : Finpartition (univ : Finset (Fin 2))),
      (xiPartitionChain (α := α) Ξ).Q ⊥ σ) = Ξ.real Set.univ := by
    have hl := xiPartitionChain_lumps_restrictAlong Ξ f (⊥ : Finpartition (univ : Finset α))
      (⊤ : Finpartition (univ : Finset (Fin 2)))
    rw [restrictAlong_bot hf, xiPartitionChain_two_pair_eq_mass] at hl
    exact hl
  have hpos : 0 < Ξ.real Set.univ := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top Ξ Set.univ⟩
    rw [pos_iff_ne_zero]
    intro hz
    exact hΞ (Measure.measure_univ_eq_zero.mp hz)
  have hne : (∑ σ with restrictAlong f σ = (⊤ : Finpartition (univ : Finset (Fin 2))),
      (xiPartitionChain (α := α) Ξ).Q ⊥ σ) ≠ 0 := by
    rw [hsum]
    exact hpos.ne'
  obtain ⟨σ, hσ, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hσne : σ ≠ ⊥ := by
    intro he
    have htop : restrictAlong f ⊥ = ⊤ := he ▸ (mem_filter.mp hσ).2
    rw [restrictAlong_bot hf] at htop
    exact top_two_ne_bot htop.symm
  have hnn : 0 ≤ (xiPartitionChain (α := α) Ξ).Q ⊥ σ :=
    (xiPartitionChain (α := α) Ξ).off_diag_nonneg ⊥ σ hσne.symm
  exact ⟨σ, hσne, lt_of_le_of_ne hnn (Ne.symm hq)⟩

private theorem genealogy_adj_merge {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    {S : State n L d} (hS : S ∉ stopped n L d) (dm : Fin d)
    {σ : Finpartition (univ : Finset (demeGroup S dm))} (hσ : σ ≠ ⊥)
    (hq : 0 < (xiPartitionChain (α := demeGroup S dm) Ξ).Q ⊥ σ) :
    (genealogy Ξ M hM gapRho hρ).Adj S (applyDemeMerger S dm σ) := by
  classical
  have hlt : (applyDemeMerger S dm σ).card < S.card := card_applyDemeMerger_lt S dm hσ
  have hne : S ≠ applyDemeMerger S dm σ := fun h => by
    have hc := congrArg Finset.card h
    omega
  refine ⟨hne, ?_⟩
  change 0 < genealogyQ Ξ M gapRho S (applyDemeMerger S dm σ)
  rw [genealogyQ, ite_eq_right hS, ite_eq_right hne, sub_zero, rawEventRate]
  have hm : (xiPartitionChain (α := demeGroup S dm) Ξ).Q ⊥ σ ≤
      mergeEventRate Ξ S (applyDemeMerger S dm σ) := by
    unfold mergeEventRate
    have hinner : (xiPartitionChain (α := demeGroup S dm) Ξ).Q ⊥ σ ≤
        ∑ τ : Finpartition (univ : Finset (demeGroup S dm)),
          if τ ≠ ⊥ ∧ applyDemeMerger S dm τ = applyDemeMerger S dm σ then
            (xiPartitionChain (α := demeGroup S dm) Ξ).Q ⊥ τ
          else 0 := by
      have hterm := single_le_sum (f := fun τ : Finpartition (univ : Finset (demeGroup S dm)) =>
        if τ ≠ ⊥ ∧ applyDemeMerger S dm τ = applyDemeMerger S dm σ then
          (xiPartitionChain (α := demeGroup S dm) Ξ).Q ⊥ τ
        else 0) (fun τ _ => by
          split_ifs with h
          · exact (xiPartitionChain (α := demeGroup S dm) Ξ).off_diag_nonneg ⊥ τ h.1.symm
          · exact le_rfl) (mem_univ σ)
      rw [ite_eq_left ⟨hσ, rfl⟩] at hterm
      exact hterm
    exact hinner.trans (single_le_sum
      (f := fun dm' : Fin d => ∑ τ : Finpartition (univ : Finset (demeGroup S dm')),
        if τ ≠ ⊥ ∧ applyDemeMerger S dm' τ = applyDemeMerger S dm σ then
          (xiPartitionChain (α := demeGroup S dm') Ξ).Q ⊥ τ
        else 0)
      (fun dm' _ => sum_nonneg fun τ _ => by
        split_ifs with h
        · exact (xiPartitionChain (α := demeGroup S dm') Ξ).off_diag_nonneg ⊥ τ h.1.symm
        · exact le_rfl) (mem_univ dm))
  have hmig := migEventRate_nonneg hM S (applyDemeMerger S dm σ)
  have hrec := recEventRate_nonneg hρ S (applyDemeMerger S dm σ)
  linarith

private theorem genealogy_adj_mig {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    {S : State n L d} (hS : S ∉ stopped n L d) {x : Lineage n L d} (hx : x ∈ S)
    {b : Fin d} (hmig : Structured.MigAdj M x.2 b) :
    (genealogy Ξ M hM gapRho hρ).Adj S (migrateState S x b) := by
  classical
  have hne : S ≠ migrateState S x b := (migrateState_ne hx hmig.1).symm
  refine ⟨hne, ?_⟩
  change 0 < genealogyQ Ξ M gapRho S (migrateState S x b)
  rw [genealogyQ, ite_eq_right hS, ite_eq_right hne, sub_zero, rawEventRate]
  have hm : M x.2 b ≤ migEventRate M S (migrateState S x b) := by
    unfold migEventRate
    have hinner : M x.2 b ≤ ∑ b' : Fin d,
        if x.2 ≠ b' ∧ migrateState S x b' = migrateState S x b then M x.2 b' else 0 := by
      have hterm := single_le_sum (f := fun b' : Fin d =>
        if x.2 ≠ b' ∧ migrateState S x b' = migrateState S x b then M x.2 b' else 0)
        (fun b' _ => by
          split_ifs with h
          · exact hM x.2 b' h.1
          · exact le_rfl) (mem_univ b)
      rw [ite_eq_left ⟨hmig.1, rfl⟩] at hterm
      exact hterm
    exact hinner.trans (single_le_sum
      (f := fun x' : Lineage n L d => ∑ b' : Fin d,
        if x'.2 ≠ b' ∧ migrateState S x' b' = migrateState S x b then M x'.2 b' else 0)
      (fun x' _ => sum_nonneg fun b' _ => by
        split_ifs with h
        · exact hM x'.2 b' h.1
        · exact le_rfl) hx)
  have hmg := mergeEventRate_nonneg Ξ S (migrateState S x b)
  have hrec := recEventRate_nonneg hρ S (migrateState S x b)
  linarith [hmig.2]

private theorem exists_card_lt_of_migPath {n L d : ℕ} (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (hΞ : Ξ ≠ 0) (M : Fin d → Fin d → ℝ)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    {a b : Fin d} (hab : Relation.ReflTransGen (Structured.MigAdj M) a b)
    (y : Lineage n L d) (hyb : y.2 = b)
    (S : State n L d) (x : Lineage n L d)
    (hx : x ∈ S) (hxa : x.2 = a) (hy : y ∈ S) (hyx : y ≠ x) :
    ∃ T : State n L d,
      Relation.ReflTransGen (genealogy Ξ M hM gapRho hρ).Adj S T ∧ T.card < S.card := by
  induction hab using Relation.ReflTransGen.head_induction_on generalizing S x with
  | refl =>
    have hS : S ∉ stopped n L d := by
      rw [mem_stopped, not_le]
      exact one_lt_card.mpr ⟨x, hx, y, hy, hyx.symm⟩
    have hcard : 2 ≤ Fintype.card (demeGroup S b) := by
      rw [Fintype.card_coe]
      exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hxa⟩, y, mem_filter.mpr ⟨hy, hyb⟩, hyx.symm⟩
    obtain ⟨σ, hσ, hq⟩ := exists_xi_merger (α := demeGroup S b) Ξ hΞ hcard
    exact ⟨applyDemeMerger S b σ,
      Relation.ReflTransGen.single (genealogy_adj_merge Ξ M hM gapRho hρ hS b hσ hq),
      card_applyDemeMerger_lt S b hσ⟩
  | @head _ c hac _ ih =>
    have hS : S ∉ stopped n L d := by
      rw [mem_stopped, not_le]
      exact one_lt_card.mpr ⟨x, hx, y, hy, hyx.symm⟩
    have hstep := genealogy_adj_mig Ξ M hM gapRho hρ hS hx (hxa.symm ▸ hac)
    let S₁ := migrateState S x c
    by_cases hlt : S₁.card < S.card
    · exact ⟨S₁, Relation.ReflTransGen.single hstep, hlt⟩
    · have hle : S₁.card ≤ S.card := card_migrateState_le hx c
      have heq : S₁.card = S.card := by omega
      let x₁ : Lineage n L d := (x.1, c)
      have hx₁ : x₁ ∈ S₁ := mem_insert_self x₁ (S.erase x)
      have hy₁ : y ∈ S₁ := mem_insert_of_mem (mem_erase.mpr ⟨hyx, hy⟩)
      have hyx₁ : y ≠ x₁ := by
        intro h
        have hmem : x₁ ∈ S.erase x := h ▸ mem_erase.mpr ⟨hyx, hy⟩
        have hcard : S₁.card = (S.erase x).card := by
          dsimp only [S₁, migrateState]
          rw [insert_eq_of_mem hmem]
        have herase := card_erase_add_one hx
        omega
      obtain ⟨T, hpath, hTlt⟩ := ih S₁ x₁ hx₁ rfl hy₁ hyx₁
      exact ⟨T, Relation.ReflTransGen.head hstep hpath, heq ▸ hTlt⟩

theorem genealogy_reaches {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (hirr : Structured.MigIrreducible M) (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g) :
    (genealogy (n := n) Ξ M hM gapRho hρ).jumpChain.Reaches (stopped n L d) := by
  apply RateChain.reaches_of_reflTransGen
  intro S
  induction hm : S.card using Nat.strong_induction_on generalizing S with
  | h _ ih =>
    by_cases hS : S ∈ stopped n L d
    · exact ⟨S, hS, Relation.ReflTransGen.refl⟩
    · have hgt : 1 < S.card := lt_of_not_ge (fun h => hS (mem_stopped.mpr h))
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
      obtain ⟨T, hST, hlt⟩ := exists_card_lt_of_migPath Ξ hΞ M hM gapRho hρ
        (hirr x.2 y.2) y rfl S x hx rfl hy hxy.symm
      obtain ⟨A, hA, hTA⟩ := ih T.card (hm ▸ hlt) T rfl
      exact ⟨A, hA, hST.trans hTA⟩

theorem genealogy_rate_pos {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (hirr : Structured.MigIrreducible M) (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    {S : State n L d} (hS : S ∉ stopped n L d) :
    0 < (genealogy Ξ M hM gapRho hρ).rate S := by
  have hgt : 1 < S.card := lt_of_not_ge (fun h => hS (mem_stopped.mpr h))
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
  obtain ⟨T, hST, hlt⟩ := exists_card_lt_of_migPath Ξ hΞ M hM gapRho hρ
    (hirr x.2 y.2) y rfl S x hx rfl hy hxy.symm
  have hne : S ≠ T := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  exact RateChain.rate_pos_of_reflTransGen_of_ne hST hne

abbrev ProperClade (n : ℕ) :=
  (univ.filter (fun c : Finset (Fin n) => c.Nonempty ∧ c ≠ univ) : Finset (Finset (Fin n)))

abbrev MarkerClade (n L : ℕ) := Fin L × ProperClade n

def localParts {n L d : ℕ} (l : Fin L) (S : State n L d) : Finset (Finset (Fin n)) :=
  S.image fun x => x.1 l

def cladeReward {n L d : ℕ} (s : MarkerClade n L) (S : State n L d) : ℝ :=
  if s.2.val ∈ localParts s.1 S then 1 else 0

theorem cladeReward_nonneg {n L d : ℕ} (s : MarkerClade n L) (S : State n L d) :
    0 ≤ cladeReward s S := by
  unfold cladeReward
  split_ifs <;> norm_num

def binWeight {n L : ℕ} (l : Fin L) (i : ℕ) (s : MarkerClade n L) : ℝ :=
  if s.1 = l ∧ s.2.val.card = i then 1 else 0

theorem binWeight_nonneg {n L : ℕ} (l : Fin L) (i : ℕ) (s : MarkerClade n L) :
    0 ≤ binWeight l i s := by
  unfold binWeight
  split_ifs <;> norm_num

def binReward {n L d : ℕ} (l : Fin L) (i : ℕ) (S : State n L d) : ℝ :=
  ∑ s : MarkerClade n L, binWeight l i s * cladeReward s S

theorem binReward_nonneg {n L d : ℕ} (l : Fin L) (i : ℕ) (S : State n L d) :
    0 ≤ binReward l i S :=
  sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (cladeReward_nonneg s S)

theorem binReward_eq_card {n L d : ℕ} (l : Fin L) (i : ℕ) (S : State n L d) :
    binReward l i S =
      ((univ.filter fun s : MarkerClade n L =>
        s.1 = l ∧ s.2.val.card = i ∧ s.2.val ∈ localParts s.1 S).card : ℝ) := by
  classical
  rw [binReward, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  unfold binWeight cladeReward
  by_cases h : s.1 = l ∧ s.2.val.card = i <;>
    by_cases h' : s.2.val ∈ localParts s.1 S <;> simp [h, h']

def locusDisjoint {n L d : ℕ} (l : Fin L) (S : State n L d) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (x.1 l) (y.1 l)

theorem binReward_eq_lineageCard {n L d : ℕ} {l : Fin L} {i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    {S : State n L d} (hdisj : locusDisjoint l S) :
    binReward l i S = ((S.filter fun x => (x.1 l).card = i).card : ℝ) := by
  classical
  rw [binReward_eq_card]
  congr 1
  let D := S.filter fun x => (x.1 l).card = i
  have hproper (x : Lineage n L d) (hx : x ∈ D) : x.1 l ∈ ProperClade n := by
    have hsz : (x.1 l).card = i := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, card_pos.mp (by omega), ?_⟩
    intro hu
    rw [hu, card_univ, Fintype.card_fin] at hsz
    omega
  refine (card_bij (fun x hx => ((l, ⟨x.1 l, hproper x hx⟩) : MarkerClade n L)) ?_ ?_ ?_).symm
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hx).2, ?_⟩
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  · intro x hx y hy hxy
    have heq : x.1 l = y.1 l := congrArg (fun s : MarkerClade n L => s.2.val) hxy
    by_contra hne
    have hdj := hdisj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    rw [heq] at hdj
    have hne' : (y.1 l).Nonempty := card_pos.mp (by rw [(mem_filter.mp hy).2]; omega)
    exact hne'.ne_empty (disjoint_self.mp hdj)
  · rintro ⟨l', c⟩ hs
    obtain ⟨-, hl', hci, hmem⟩ := mem_filter.mp hs
    change l' = l at hl'
    subst hl'
    obtain ⟨x, hxS, hxc⟩ := mem_image.mp hmem
    refine ⟨x, mem_filter.mpr ⟨hxS, hxc.symm ▸ hci⟩, ?_⟩
    exact Prod.ext rfl (Subtype.ext hxc)

abbrev Path (n L d : ℕ) := (ℕ → State n L d) × (ℕ → ℝ)

noncomputable def exposure {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (s : MarkerClade n L) (p : Path n L d) : ℝ≥0∞ :=
  (genealogy Ξ M hM gapRho hρ).costBefore (stopped n L d) (cladeReward s) p

theorem sum_binExposure {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (l : Fin L) (i : ℕ) (p : Path n L d) :
    (∑ s : MarkerClade n L,
      ENNReal.ofReal (binWeight l i s) * exposure Ξ M hM gapRho hρ s p) =
      (genealogy Ξ M hM gapRho hρ).costBefore (stopped n L d) (binReward l i) p := by
  classical
  let R := genealogy (n := n) Ξ M hM gapRho hρ
  let A := stopped n L d
  let f (s : MarkerClade n L) (k : ℕ) :=
    ENNReal.ofReal (binWeight l i s) *
      (if p.1 k ∈ A then 0 else ENNReal.ofReal (cladeReward s (p.1 k) * R.holdTime p k))
  calc
    _ = ∑' s : MarkerClade n L, ∑' k : ℕ, f s k := by
      rw [tsum_fintype]
      apply sum_congr rfl
      intro s _
      exact ENNReal.tsum_mul_left.symm
    _ = ∑' k : ℕ, ∑' s : MarkerClade n L, f s k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ s, f s k) =
        if p.1 k ∈ A then 0 else ENNReal.ofReal (binReward l i (p.1 k) * R.holdTime p k)
      by_cases ht : p.1 k ∈ A
      · simp [f, ht]
      · by_cases hh : 0 ≤ R.holdTime p k
        · simp only [f, ht, ite_false]
          simp_rw [← ENNReal.ofReal_mul (binWeight_nonneg l i _)]
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            simp_rw [← mul_assoc]
            rw [← sum_mul, binReward]
          · exact fun s _ => mul_nonneg (binWeight_nonneg l i s)
              (mul_nonneg (cladeReward_nonneg s _) hh)
        · have hs (s : MarkerClade n L) :
              ENNReal.ofReal (cladeReward s (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (cladeReward_nonneg s _) (le_of_not_ge hh))
          have hb : ENNReal.ofReal (binReward l i (p.1 k) * R.holdTime p k) = 0 :=
            ENNReal.ofReal_eq_zero.mpr
              (mul_nonpos_of_nonneg_of_nonpos (binReward_nonneg l i _) (le_of_not_ge hh))
          simp [f, ht, hs, hb]

noncomputable def markKernel {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g) (θ : Fin L → ℝ≥0) :
    Kernel (Path n L d) (MarkerClade n L → ℕ) :=
  (finitePoissonCountKernel (ι := MarkerClade n L) 1).comap
    (fun p s => (θ s.1 : ℝ) / 2 * (exposure Ξ M hM gapRho hρ s p).toReal)
    (measurable_pi_iff.mpr fun s =>
      ((genealogy Ξ M hM gapRho hρ).measurable_costBefore (stopped n L d)
        (cladeReward s)).ennreal_toReal.const_mul _)

instance {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g) (θ : Fin L → ℝ≥0) :
    IsMarkovKernel (markKernel (n := n) Ξ M hM gapRho hρ θ) := by
  unfold markKernel
  infer_instance

noncomputable def markedLaw {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g) (θ : Fin L → ℝ≥0)
    (x : State n L d) : Measure (Path n L d × (MarkerClade n L → ℕ)) :=
  (genealogy Ξ M hM gapRho hρ).jumpHoldLaw x ⊗ₘ markKernel Ξ M hM gapRho hρ θ

abbrev Site {n L : ℕ} (counts : MarkerClade n L → ℕ) :=
  (s : MarkerClade n L) × Fin (counts s)

def alleleAt {n L : ℕ} {counts : MarkerClade n L → ℕ} (site : Site counts)
    (j : Fin n) : Bool :=
  decide (j ∈ site.1.2.val)

noncomputable def binCount {n L : ℕ} (l : Fin L) (i : ℕ)
    (counts : MarkerClade n L → ℕ) : ℝ :=
  ∑ s : MarkerClade n L, binWeight l i s * (counts s : ℝ)

theorem binCount_eq_siteSum {n L : ℕ} (l : Fin L) (i : ℕ)
    (counts : MarkerClade n L → ℕ) :
    binCount l i counts = ∑ site : Site counts,
      if site.1.1 = l ∧ (univ.filter fun j : Fin n => alleleAt site j = true).card = i
      then 1 else 0 := by
  classical
  rw [Fintype.sum_sigma]
  unfold binCount
  apply sum_congr rfl
  intro s _
  have he (k : Fin (counts s)) :
      (univ.filter fun j : Fin n => alleleAt (⟨s, k⟩ : Site counts) j = true) = s.2.val := by
    ext j
    simp [alleleAt]
  simp_rw [he]
  by_cases h : s.1 = l ∧ s.2.val.card = i <;> simp [binWeight, h]

/-- Source: hobolth_siri_jegousse_bladt2018, Thm. 2.5, sec. 3, eq. (8), pp. 11, 15–16. -/
theorem mean_binCount_eq_inverse {n L d : ℕ} (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (hirr : Structured.MigIrreducible M) (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (θ : Fin L → ℝ≥0) (l : Fin L) (i : ℕ) (x : FinChain.Transient (stopped n L d)) :
    (∫ z, binCount l i z.2 ∂markedLaw Ξ M hM gapRho hρ θ x.val) =
      (θ l : ℝ) / 2 *
        (((-(genealogy Ξ M hM gapRho hρ).transientGenerator (stopped n L d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n L d) => binReward l i y.val) x) := by
  classical
  let R := genealogy (n := n) Ξ M hM gapRho hρ
  let A := stopped n L d
  let μ := R.jumpHoldLaw x.val
  let K := markKernel (n := n) Ξ M hM gapRho hρ θ
  let T := R.costBefore A (binReward l i)
  have hA := genealogy_absorbs (n := n) Ξ M hM gapRho hρ
  have hR := genealogy_reaches (n := n) Ξ hΞ M hM hirr gapRho hρ
  have hpos (S : State n L d) (hS : S ∉ A) : R.rate S ≠ 0 :=
    (genealogy_rate_pos Ξ hΞ M hM hirr gapRho hρ hS).ne'
  have hT : Measurable T := R.measurable_costBefore A (binReward l i)
  have hEt : (∫⁻ p, T p ∂μ) = ENNReal.ofReal (R.expectedCost A (binReward l i) x.val) :=
    RateChain.lintegral_costBefore hA hR (binReward_nonneg l i) x.val
  have hiT : Integrable (fun p => (T p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable (hEt.trans_ne ENNReal.ofReal_ne_top)
  have hfin : ∀ᵐ p ∂μ, ∀ s : MarkerClade n L, exposure Ξ M hM gapRho hρ s p < ⊤ := by
    rw [ae_all_iff]
    intro s
    apply ae_lt_top (R.measurable_costBefore A (cladeReward s))
    rw [RateChain.lintegral_costBefore hA hR (cladeReward_nonneg s) x.val]
    exact ENNReal.ofReal_ne_top
  let rates (p : Path n L d) (s : MarkerClade n L) :=
    Real.toNNReal ((θ s.1 : ℝ) / 2 * (exposure Ξ M hM gapRho hρ s p).toReal)
  have hk (p : Path n L d) : K p = Measure.pi (fun s => poissonMeasure (1 * rates p s)) := rfl
  have hmean : (fun p => ∫ counts, binCount l i counts ∂K p) =ᵐ[μ]
      (fun p => ((θ l : ℝ) / 2) * (T p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hk]
    unfold binCount
    rw [pi_poisson_integral_weighted_count]
    simp only [one_mul]
    have hr (s : MarkerClade n L) : (rates p s : ℝ) =
        ((θ s.1 : ℝ) / 2) * (exposure Ξ M hM gapRho hρ s p).toReal :=
      Real.coe_toNNReal _ (by positivity)
    simp_rw [hr]
    have hs (s : MarkerClade n L) :
        binWeight l i s * ((θ s.1 : ℝ) / 2 * (exposure Ξ M hM gapRho hρ s p).toReal) =
          ((θ l : ℝ) / 2) * (binWeight l i s * (exposure Ξ M hM gapRho hρ s p).toReal) := by
      by_cases hh : s.1 = l ∧ s.2.val.card = i
      · simp [binWeight, hh]
      · simp [binWeight, hh]
    simp_rw [hs]
    rw [← mul_sum]
    congr 1
    have h := congrArg ENNReal.toReal (sum_binExposure Ξ M hM gapRho hρ l i p)
    rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp s).ne)] at h
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (binWeight_nonneg l i _)] at h
    exact h
  have hobs : Measurable (fun z : Path n L d × (MarkerClade n L → ℕ) => binCount l i z.2) :=
    (Measurable.of_discrete (f := binCount l i)).comp measurable_snd
  have hi : Integrable (fun z => binCount l i z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hk]
      exact pi_poisson_integrable_weighted_count (fun s => 1 * rates p s) (binWeight l i)
    · have hn' (counts : MarkerClade n L → ℕ) : 0 ≤ binCount l i counts :=
        sum_nonneg fun s _ => mul_nonneg (binWeight_nonneg l i s) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hn' _)]
      exact (hiT.const_mul ((θ l : ℝ) / 2)).congr hmean.symm
  change (∫ z, binCount l i z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT (hEt.trans_ne ENNReal.ofReal_ne_top)), hEt,
    ENNReal.toReal_ofReal (R.expectedCost_nonneg A (binReward_nonneg l i) x.val)]
  congr 1
  exact congrFun (RateChain.expectedCost_eq_inverse_transientGenerator hA hR hpos
    (binReward l i)) x

theorem mean_startState_binCount {n L d : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hΞ : Ξ ≠ 0)
    (M : Fin d → Fin d → ℝ) (hM : ∀ a b, a ≠ b → 0 ≤ M a b)
    (hirr : Structured.MigIrreducible M) (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (deme : Fin n → Fin d) (θ : Fin L → ℝ≥0) (l : Fin L) (i : ℕ) :
    (∫ z, binCount l i z.2 ∂markedLaw Ξ M hM gapRho hρ θ (startState (L := L) deme)) =
      (θ l : ℝ) / 2 *
        (((-(genealogy Ξ M hM gapRho hρ).transientGenerator (stopped n L d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n L d) => binReward l i y.val)
            ⟨startState (L := L) deme, startState_transient hn hL deme⟩) :=
  mean_binCount_eq_inverse Ξ hΞ M hM hirr gapRho hρ θ l i
    ⟨startState (L := L) deme, startState_transient hn hL deme⟩

/-! ## Symmetric island and panmictic migration matrices -/

noncomputable def islandM (d : ℕ) (m : ℝ) (_ _ : Fin d) : ℝ :=
  m / (d - 1 : ℕ)

theorem islandM_pos {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) (a b : Fin d) :
    0 < islandM d m a b := by
  unfold islandM
  exact div_pos hm (by exact_mod_cast (show 0 < d - 1 by omega))

theorem islandM_nonneg {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m)
    (a b : Fin d) (_ : a ≠ b) : 0 ≤ islandM d m a b :=
  (islandM_pos hd hm a b).le

theorem islandM_irreducible {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) :
    Structured.MigIrreducible (islandM d m) := by
  intro a b
  by_cases h : a = b
  · subst b
    exact .refl
  · exact Relation.ReflTransGen.single ⟨h, islandM_pos hd hm a b⟩

def zeroM (d : ℕ) (_ _ : Fin d) : ℝ := 0

theorem zeroM_nonneg (d : ℕ) (a b : Fin d) (_ : a ≠ b) : 0 ≤ zeroM d a b := le_rfl

theorem zeroM_irreducible_one : Structured.MigIrreducible (zeroM 1) := by
  intro a b
  rw [Subsingleton.elim a b]

def zeroGapRho (L : ℕ) (_ : Fin L) : ℝ := 0

theorem zeroGapRho_nonneg (L : ℕ) (g : Fin L) : 0 ≤ zeroGapRho L g := le_rfl

/-! ## Structured ARG -/

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
durrett2008, sec. 4.6.2; hudson1983, pp. 188–189. -/
theorem arg_structure_mean_spectrum {n L d : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L) (hd : 2 ≤ d)
    (m : ℝ) (hm : 0 < m) (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (deme : Fin n → Fin d) (θ : Fin L → ℝ≥0) (l : Fin L) (i : ℕ) :
    (∫ z, binCount l i z.2
      ∂markedLaw kingmanMeasure (islandM d m) (islandM_nonneg hd hm) gapRho hρ θ
        (startState (L := L) deme)) =
      (θ l : ℝ) / 2 *
        (((-(genealogy kingmanMeasure (islandM d m) (islandM_nonneg hd hm)
          gapRho hρ).transientGenerator (stopped n L d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n L d) => binReward l i y.val)
            ⟨startState (L := L) deme, startState_transient hn hL deme⟩) :=
  mean_startState_binCount hn hL kingmanMeasure kingmanMeasure_ne_zero (islandM d m)
    (islandM_nonneg hd hm) (islandM_irreducible hd hm) gapRho hρ deme θ l i

theorem arg_structure_two_deme_two_locus_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (deme : Fin n → Fin 2) (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    (∫ z, binCount l i z.2
      ∂markedLaw kingmanMeasure (islandM 2 1) (islandM_nonneg (by decide) one_pos)
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one) θ
        (startState (L := 2) deme)) =
      (θ l : ℝ) / 2 *
        (((-(genealogy kingmanMeasure (islandM 2 1) (islandM_nonneg (by decide) one_pos)
          (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one)).transientGenerator
            (stopped n 2 2))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 2 2) => binReward l i y.val)
            ⟨startState (L := 2) deme, startState_transient hn (by decide) deme⟩) :=
  arg_structure_mean_spectrum hn (by decide) (by decide) 1 one_pos _
    (fun _ => zero_le_one) deme θ l i

/-! ## Multilocus ARG -/

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
hudson1983, pp. 188–189. -/
theorem arg_multilocus_mean_spectrum {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (θ : Fin L → ℝ≥0) (l : Fin L) (i : ℕ) :
    (∫ z, binCount l i z.2
      ∂markedLaw kingmanMeasure (zeroM 1) (zeroM_nonneg 1) gapRho hρ θ
        (startState (L := L) (fun _ : Fin n => (0 : Fin 1)))) =
      (θ l : ℝ) / 2 *
        (((-(genealogy kingmanMeasure (zeroM 1) (zeroM_nonneg 1)
          gapRho hρ).transientGenerator (stopped n L 1))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n L 1) => binReward l i y.val)
            ⟨startState (L := L) (fun _ : Fin n => (0 : Fin 1)),
              startState_transient hn hL (fun _ : Fin n => (0 : Fin 1))⟩) :=
  mean_startState_binCount hn hL kingmanMeasure kingmanMeasure_ne_zero (zeroM 1)
    (zeroM_nonneg 1) zeroM_irreducible_one gapRho hρ (fun _ : Fin n => (0 : Fin 1)) θ l i

def threeLocusGapRho (ρ₁ ρ₂ : ℝ) (g : Fin 3) : ℝ :=
  if g = 0 then ρ₁ else if g = 1 then ρ₂ else 0

theorem threeLocusGapRho_nonneg {ρ₁ ρ₂ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (g : Fin 3) :
    0 ≤ threeLocusGapRho ρ₁ ρ₂ g := by
  unfold threeLocusGapRho
  split_ifs
  · exact h₁
  · exact h₂
  · exact le_rfl

theorem arg_multilocus_three_locus_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    {ρ₁ ρ₂ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (θ : Fin 3 → ℝ≥0) (l : Fin 3) (i : ℕ) :
    (∫ z, binCount l i z.2
      ∂markedLaw kingmanMeasure (zeroM 1) (zeroM_nonneg 1)
        (threeLocusGapRho ρ₁ ρ₂) (threeLocusGapRho_nonneg h₁ h₂) θ
        (startState (L := 3) (fun _ : Fin n => (0 : Fin 1)))) =
      (θ l : ℝ) / 2 *
        (((-(genealogy kingmanMeasure (zeroM 1) (zeroM_nonneg 1)
          (threeLocusGapRho ρ₁ ρ₂) (threeLocusGapRho_nonneg h₁ h₂)).transientGenerator
            (stopped n 3 1))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 3 1) => binReward l i y.val)
            ⟨startState (L := 3) (fun _ : Fin n => (0 : Fin 1)),
              startState_transient hn (by decide) (fun _ : Fin n => (0 : Fin 1))⟩) :=
  arg_multilocus_mean_spectrum hn (by decide)
    (threeLocusGapRho ρ₁ ρ₂) (threeLocusGapRho_nonneg h₁ h₂) θ l i

/-! ## Structured Λ-coalescent -/

private theorem lambdaRankedMeasure_ne_zero {Λ : Measure ℝ}
    (hΛ : Λ (Set.Icc 0 1) ≠ 0) : lambdaRankedMeasure Λ ≠ 0 := by
  intro h
  exact hΛ (by rw [← lambdaRankedMeasure_univ, h]; simp)

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
pitman1999, Thm. 6; durrett2008, sec. 4.6.2. -/
theorem lambda_structure_mean_spectrum (Λ : Measure ℝ) (hf : Λ (Set.Icc 0 1) ≠ ⊤)
    (hΛ : Λ (Set.Icc 0 1) ≠ 0) {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (m : ℝ) (hm : 0 < m) (deme : Fin n → Fin d) (θ : Fin 1 → ℝ≥0) (i : ℕ) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) :=
      isFiniteMeasure_lambdaRankedMeasure Λ hf
    (∫ z, binCount (0 : Fin 1) i z.2
      ∂markedLaw (lambdaRankedMeasure Λ) (islandM d m) (islandM_nonneg hd hm)
        (zeroGapRho 1) (zeroGapRho_nonneg 1) θ (startState (L := 1) deme)) =
      (θ 0 : ℝ) / 2 *
        (((-(genealogy (lambdaRankedMeasure Λ) (islandM d m) (islandM_nonneg hd hm)
          (zeroGapRho 1) (zeroGapRho_nonneg 1)).transientGenerator (stopped n 1 d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 1 d) => binReward (0 : Fin 1) i y.val)
            ⟨startState (L := 1) deme, startState_transient hn le_rfl deme⟩) := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) :=
    isFiniteMeasure_lambdaRankedMeasure Λ hf
  exact mean_startState_binCount hn le_rfl (lambdaRankedMeasure Λ)
    (lambdaRankedMeasure_ne_zero hΛ) (islandM d m) (islandM_nonneg hd hm)
    (islandM_irreducible hd hm) (zeroGapRho 1) (zeroGapRho_nonneg 1) deme θ 0 i

noncomputable def diracHalf : Measure ℝ := Measure.dirac (1 / 2 : ℝ)

theorem diracHalf_Icc : diracHalf (Set.Icc 0 1) = 1 := by
  unfold diracHalf
  rw [Measure.dirac_apply' _ measurableSet_Icc,
    Set.indicator_of_mem (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)]
  rfl

theorem diracHalf_Icc_ne_top : diracHalf (Set.Icc 0 1) ≠ ⊤ := by
  rw [diracHalf_Icc]
  exact ENNReal.one_ne_top

theorem diracHalf_Icc_ne_zero : diracHalf (Set.Icc 0 1) ≠ 0 := by
  rw [diracHalf_Icc]
  exact one_ne_zero

theorem lambda_structure_dirac_half_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (deme : Fin n → Fin 2) (θ : Fin 1 → ℝ≥0) (i : ℕ) :
    letI : IsFiniteMeasure (lambdaRankedMeasure diracHalf) :=
      isFiniteMeasure_lambdaRankedMeasure diracHalf diracHalf_Icc_ne_top
    (∫ z, binCount (0 : Fin 1) i z.2
      ∂markedLaw (lambdaRankedMeasure diracHalf) (islandM 2 1)
        (islandM_nonneg (by decide) one_pos) (zeroGapRho 1) (zeroGapRho_nonneg 1) θ
        (startState (L := 1) deme)) =
      (θ 0 : ℝ) / 2 *
        (((-(genealogy (lambdaRankedMeasure diracHalf) (islandM 2 1)
          (islandM_nonneg (by decide) one_pos) (zeroGapRho 1)
          (zeroGapRho_nonneg 1)).transientGenerator (stopped n 1 2))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 1 2) => binReward (0 : Fin 1) i y.val)
            ⟨startState (L := 1) deme, startState_transient hn le_rfl deme⟩) :=
  lambda_structure_mean_spectrum diracHalf diracHalf_Icc_ne_top diracHalf_Icc_ne_zero
    hn (by decide) 1 one_pos deme θ i

/-! ## Multilocus Λ-coalescent -/

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
pitman1999, Thm. 6; hudson1983, pp. 188–189. -/
theorem lambda_multilocus_mean_spectrum (Λ : Measure ℝ) (hf : Λ (Set.Icc 0 1) ≠ ⊤)
    (hΛ : Λ (Set.Icc 0 1) ≠ 0) {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (θ : Fin L → ℝ≥0) (l : Fin L) (i : ℕ) :
    letI : IsFiniteMeasure (lambdaRankedMeasure Λ) :=
      isFiniteMeasure_lambdaRankedMeasure Λ hf
    (∫ z, binCount l i z.2
      ∂markedLaw (lambdaRankedMeasure Λ) (zeroM 1) (zeroM_nonneg 1) gapRho hρ θ
        (startState (L := L) (fun _ : Fin n => (0 : Fin 1)))) =
      (θ l : ℝ) / 2 *
        (((-(genealogy (lambdaRankedMeasure Λ) (zeroM 1) (zeroM_nonneg 1)
          gapRho hρ).transientGenerator (stopped n L 1))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n L 1) => binReward l i y.val)
            ⟨startState (L := L) (fun _ : Fin n => (0 : Fin 1)),
              startState_transient hn hL (fun _ : Fin n => (0 : Fin 1))⟩) := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) :=
    isFiniteMeasure_lambdaRankedMeasure Λ hf
  exact mean_startState_binCount hn hL (lambdaRankedMeasure Λ)
    (lambdaRankedMeasure_ne_zero hΛ) (zeroM 1) (zeroM_nonneg 1) zeroM_irreducible_one
    gapRho hρ (fun _ : Fin n => (0 : Fin 1)) θ l i

theorem lambda_multilocus_dirac_half_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    letI : IsFiniteMeasure (lambdaRankedMeasure diracHalf) :=
      isFiniteMeasure_lambdaRankedMeasure diracHalf diracHalf_Icc_ne_top
    (∫ z, binCount l i z.2
      ∂markedLaw (lambdaRankedMeasure diracHalf) (zeroM 1) (zeroM_nonneg 1)
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one) θ
        (startState (L := 2) (fun _ : Fin n => (0 : Fin 1)))) =
      (θ l : ℝ) / 2 *
        (((-(genealogy (lambdaRankedMeasure diracHalf) (zeroM 1) (zeroM_nonneg 1)
          (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one)).transientGenerator
            (stopped n 2 1))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 2 1) => binReward l i y.val)
            ⟨startState (L := 2) (fun _ : Fin n => (0 : Fin 1)),
              startState_transient hn (by decide) (fun _ : Fin n => (0 : Fin 1))⟩) :=
  lambda_multilocus_mean_spectrum diracHalf diracHalf_Icc_ne_top diracHalf_Icc_ne_zero
    hn (by decide) _ (fun _ => zero_le_one) θ l i

/-! ## Structured Ξ-coalescent -/

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
schweinsberg2000, Thm. 2; durrett2008, sec. 4.6.2. -/
theorem xi_structure_mean_spectrum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (m : ℝ) (hm : 0 < m) (deme : Fin n → Fin d) (θ : Fin 1 → ℝ≥0) (i : ℕ) :
    (∫ z, binCount (0 : Fin 1) i z.2
      ∂markedLaw Ξ (islandM d m) (islandM_nonneg hd hm)
        (zeroGapRho 1) (zeroGapRho_nonneg 1) θ (startState (L := 1) deme)) =
      (θ 0 : ℝ) / 2 *
        (((-(genealogy Ξ (islandM d m) (islandM_nonneg hd hm)
          (zeroGapRho 1) (zeroGapRho_nonneg 1)).transientGenerator (stopped n 1 d))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 1 d) => binReward (0 : Fin 1) i y.val)
            ⟨startState (L := 1) deme, startState_transient hn le_rfl deme⟩) :=
  mean_startState_binCount hn le_rfl Ξ hΞ (islandM d m) (islandM_nonneg hd hm)
    (islandM_irreducible hd hm) (zeroGapRho 1) (zeroGapRho_nonneg 1) deme θ 0 i

noncomputable def xiBAtom : RankedSimplex :=
  ⟨fun k => if k = 0 then (1 / 2 : ℝ) else if k = 1 then (1 / 4 : ℝ) else 0, by
    refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · intro i j hij
      change (if j = 0 then (1 / 2 : ℝ) else if j = 1 then 1 / 4 else 0) ≤
        if i = 0 then 1 / 2 else if i = 1 then 1 / 4 else 0
      split_ifs <;> first | omega | norm_num
    · intro n
      by_cases hn : 2 ≤ n
      · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hn) (fun i _ hi => by
          simp only [mem_range, not_lt] at hi
          have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          simp [h0, h1])]
        norm_num [Finset.sum_range_succ]
      · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · simp
        · norm_num [Finset.sum_range_succ]⟩

noncomputable def xiBMeasure : Measure RankedMass :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • kingmanMeasure +
    ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (simplexToMass xiBAtom)

theorem xiBMeasure_univ : xiBMeasure Set.univ = 1 := by
  unfold xiBMeasure kingmanMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add]
  have h1 : (1 / 4 : ℝ≥0) + (3 / 4 : ℝ≥0) = 1 := by norm_num
  rw [h1, ENNReal.coe_one]

instance : IsFiniteMeasure xiBMeasure :=
  ⟨by rw [xiBMeasure_univ]; exact ENNReal.one_lt_top⟩

theorem xiBMeasure_ne_zero : xiBMeasure ≠ 0 := by
  intro h
  have hu := congrArg (fun μ : Measure RankedMass => μ Set.univ) h
  rw [xiBMeasure_univ, Measure.coe_zero, Pi.zero_apply] at hu
  exact one_ne_zero hu

theorem xi_structure_xiB_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (deme : Fin n → Fin 2) (θ : Fin 1 → ℝ≥0) (i : ℕ) :
    (∫ z, binCount (0 : Fin 1) i z.2
      ∂markedLaw xiBMeasure (islandM 2 1) (islandM_nonneg (by decide) one_pos)
        (zeroGapRho 1) (zeroGapRho_nonneg 1) θ (startState (L := 1) deme)) =
      (θ 0 : ℝ) / 2 *
        (((-(genealogy xiBMeasure (islandM 2 1) (islandM_nonneg (by decide) one_pos)
          (zeroGapRho 1) (zeroGapRho_nonneg 1)).transientGenerator (stopped n 1 2))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 1 2) => binReward (0 : Fin 1) i y.val)
            ⟨startState (L := 1) deme, startState_transient hn le_rfl deme⟩) :=
  xi_structure_mean_spectrum xiBMeasure xiBMeasure_ne_zero hn (by decide) 1 one_pos deme θ i

/-! ## Multilocus Ξ-coalescent -/

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 3, eq. (8), pp. 15–16;
schweinsberg2000, Thm. 2; hudson1983, pp. 188–189. -/
theorem xi_multilocus_mean_spectrum (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) {n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L)
    (gapRho : Fin L → ℝ) (hρ : ∀ g, 0 ≤ gapRho g)
    (θ : Fin L → ℝ≥0) (l : Fin L) (i : ℕ) :
    (∫ z, binCount l i z.2
      ∂markedLaw Ξ (zeroM 1) (zeroM_nonneg 1) gapRho hρ θ
        (startState (L := L) (fun _ : Fin n => (0 : Fin 1)))) =
      (θ l : ℝ) / 2 *
        (((-(genealogy Ξ (zeroM 1) (zeroM_nonneg 1)
          gapRho hρ).transientGenerator (stopped n L 1))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n L 1) => binReward l i y.val)
            ⟨startState (L := L) (fun _ : Fin n => (0 : Fin 1)),
              startState_transient hn hL (fun _ : Fin n => (0 : Fin 1))⟩) :=
  mean_startState_binCount hn hL Ξ hΞ (zeroM 1) (zeroM_nonneg 1) zeroM_irreducible_one
    gapRho hρ (fun _ : Fin n => (0 : Fin 1)) θ l i

theorem xi_multilocus_xiB_mean_spectrum {n : ℕ} (hn : 2 ≤ n)
    (θ : Fin 2 → ℝ≥0) (l : Fin 2) (i : ℕ) :
    (∫ z, binCount l i z.2
      ∂markedLaw xiBMeasure (zeroM 1) (zeroM_nonneg 1)
        (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one) θ
        (startState (L := 2) (fun _ : Fin n => (0 : Fin 1)))) =
      (θ l : ℝ) / 2 *
        (((-(genealogy xiBMeasure (zeroM 1) (zeroM_nonneg 1)
          (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one)).transientGenerator
            (stopped n 2 1))⁻¹ *ᵥ
          fun y : FinChain.Transient (stopped n 2 1) => binReward l i y.val)
            ⟨startState (L := 2) (fun _ : Fin n => (0 : Fin 1)),
              startState_transient hn (by decide) (fun _ : Fin n => (0 : Fin 1))⟩) :=
  xi_multilocus_mean_spectrum xiBMeasure xiBMeasure_ne_zero hn (by decide) _
    (fun _ => zero_le_one) θ l i

end Rhone.Statistics.StructuredMultilocusMarkedSfs
