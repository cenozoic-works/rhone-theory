/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.MultipleMergerCoagulation
public import Rhone.Coalescent.TwoLocus.CalendarTreeMoments
public import Rhone.Coalescent.Lambda.NeutralTreeMoments
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.Xi.Uniqueness
public import Rhone.Coalescent.Xi.TwoPairTest
public import Rhone.MarkovChain.JumpProcesses.PhaseTypeRewardMoments
public import Rhone.MarkovChain.RateReach

/-! # Joint finite two-locus Λ and Ξ tree rewards

Pair-normalized merger partition rates act on all current carriers.
A linked carrier splits at rate `ρ / 2`. The graph is stopped when
both loci have been retired. The two local heights and lengths and
the physically counted whole-graph rewards use the same holding path. -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.TwoLocusMultipleMerger

open Finset ArgLumping TwoLocusGenealogy TwoLocusCalendarTreeMoments
open MarkovChain MarkovChain.PhaseType MeasureTheory Matrix
open scoped ENNReal NNReal

variable {n : ℕ}

local instance (n : ℕ) : MeasurableSpace (Sts n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Sts n) := ⟨fun _ => trivial⟩

/-- The local event law is a partition generator on the current physical carriers. -/
abbrev MergerChains (n : ℕ) := ∀ L : Sts n, RateChain (MergerPartition L.val)

def lambdaMergers (Λ : Measure ℝ) : MergerChains n :=
  fun L => lambdaPartitionChain (Carrier L.val) Λ

def xiMergers (Ξ : Measure ExchangeablePartition.RankedMass) [IsFiniteMeasure Ξ] :
    MergerChains n :=
  fun L => ExchangeablePartition.xiPartitionChain (α := Carrier L.val) Ξ

def mergeRate (K : MergerChains n) (L M : Sts n) : ℝ :=
  ∑ σ : MergerPartition L.val,
    if σ ≠ ⊥ ∧ M.val = coagulate σ then (K L).Q ⊥ σ else 0

theorem mergeRate_nonneg (K : MergerChains n) (L M : Sts n) : 0 ≤ mergeRate K L M := by
  unfold mergeRate
  refine sum_nonneg fun σ _ => ?_
  split_ifs with h
  · exact (K L).off_diag_nonneg _ _ h.1.symm
  · exact le_rfl

def moveRate (K : MergerChains n) (ρ : ℝ) (L M : Sts n) : ℝ :=
  mergeRate K L M + ((recLins L.val).filter fun p => recT L.val p = M.val).card * (ρ / 2)

theorem moveRate_nonneg (K : MergerChains n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L M : Sts n) : 0 ≤ moveRate K ρ L M :=
  add_nonneg (mergeRate_nonneg K L M) (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hρ (by norm_num)))

/-- The complete event generator at the example recombination clock. -/
def chain (K : MergerChains n) (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain (Sts n) where
  Q L M := moveRate K ρ L M - if L = M then ∑ z, moveRate K ρ L z else 0
  off_diag_nonneg L M h := by simpa [h] using moveRate_nonneg K hρ L M
  row_sum L := by classical simp [sum_sub_distrib]

theorem empty_card {L : Sts n} (hL : L ∉ jointEnd n) : 2 ≤ L.val.card := by
  have hn : L.val ≠ ∅ := fun h => hL (mem_singleton.mpr (Subtype.ext h))
  have hpos : 0 < L.val.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  by_contra! hle
  obtain ⟨l, hl⟩ := card_eq_one.mp (by omega : L.val.card = 1)
  have hl' : l ∈ L.val := by simp [hl]
  rcases L.property.wf.carries l hl' with hA | hB
  · apply card_filter_ne_one L.property.sideA
    rw [hl, Finset.filter_singleton, ite_eq_left hA.ne_empty]
    simp
  · apply card_filter_ne_one L.property.sideB
    rw [hl, Finset.filter_singleton, ite_eq_left hB.ne_empty]
    simp

theorem empty_absorbing (K : MergerChains n) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (chain K ρ hρ).jumpChain.IsAbsorbingSet (jointEnd n) := by
  classical
  apply RateChain.jumpChain_isAbsorbingSet
  intro L hL
  obtain rfl := mem_singleton.mp hL
  have hmove (M : Sts n) : moveRate K ρ (emptyState n) M = 0 := by
    unfold moveRate mergeRate
    have hs (σ : MergerPartition (emptyState n).val) : σ = ⊥ := by
      by_contra h
      have hlt := coagulate_card_lt h
      change _ < (0 : ℕ) at hlt
      omega
    have hsum : (∑ σ : MergerPartition (emptyState n).val,
        if σ ≠ ⊥ ∧ M.val = coagulate σ then (K (emptyState n)).Q ⊥ σ else 0) = 0 :=
      Finset.sum_eq_zero fun σ _ => by simp [hs σ]
    have hrec : recLins (emptyState n).val = ∅ := by simp [recLins, emptyState]
    rw [hsum, hrec]
    simp
  change -(moveRate K ρ (emptyState n) (emptyState n) -
    if emptyState n = emptyState n then ∑ z, moveRate K ρ (emptyState n) z else 0) = 0
  simp [hmove]

theorem adj_coagulate (K : MergerChains n) {ρ : ℝ} (hρ : 0 ≤ ρ) {L : Sts n}
    {σ : MergerPartition L.val} (hσ : σ ≠ ⊥) (hpos : 0 < (K L).Q ⊥ σ)
    (hn : (∅ : Finset (Fin n)) ≠ univ) :
    (chain K ρ hρ).Adj L ⟨coagulate σ, inv_coagulate L.property σ hn⟩ := by
  classical
  let M : Sts n := ⟨coagulate σ, inv_coagulate L.property σ hn⟩
  have hLM : L ≠ M := fun h =>
    (coagulate_card_lt hσ).ne (congrArg (fun x : Sts n => x.val.card) h.symm)
  refine ⟨hLM, ?_⟩
  change 0 < moveRate K ρ L M - if L = M then _ else 0
  rw [ite_eq_right hLM, sub_zero]
  apply add_pos_of_pos_of_nonneg
  · let f (τ : MergerPartition L.val) :=
        if τ ≠ ⊥ ∧ M.val = coagulate τ then (K L).Q ⊥ τ else 0
    have hle : f σ ≤ ∑ τ, f τ := single_le_sum (fun τ _ => by
      unfold f
      split_ifs with h
      · exact (K L).off_diag_nonneg _ _ h.1.symm
      · exact le_rfl) (mem_univ σ)
    exact (show 0 < f σ by simpa [f, M, hσ] using hpos).trans_le hle
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hρ (by norm_num))

theorem reaches_empty (K : MergerChains n) {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (hK : ∀ L : Sts n, 2 ≤ L.val.card → 0 < (K L).rate ⊥) :
    (chain K ρ hρ).jumpChain.Reaches (jointEnd n) := by
  classical
  refine FinChain.reaches_of_rank _ _ (fun L => L.val.card) fun L hL => ?_
  have hn' : (∅ : Finset (Fin n)) ≠ univ := by
    intro h
    have he := congrArg Finset.card h
    simp at he
    omega
  have hr := hK L (empty_card hL)
  rw [RateChain.rate_eq_sum] at hr
  obtain ⟨σ, hσ, hp⟩ := (sum_pos_iff_of_nonneg
    (fun σ hσ => (K L).off_diag_nonneg _ _ (ne_of_mem_erase hσ).symm)).mp hr
  have hne := ne_of_mem_erase hσ
  exact ⟨⟨coagulate σ, inv_coagulate L.property σ hn'⟩,
    RateChain.jumpChain_P_pos_of_adj (adj_coagulate K hρ hne hp hn'), coagulate_card_lt hne⟩

theorem lambdaMergers_rate_pos (Λ : Measure ℝ) (hfin : Λ (Set.Icc 0 1) ≠ ⊤)
    (hΛ : Λ (Set.Icc 0 1) ≠ 0) (L : Sts n) (hL : 2 ≤ L.val.card) :
    0 < (lambdaMergers Λ L).rate ⊥ := by
  classical
  let π : MergerPartition L.val := ⊥
  have hmerge : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ π := by
    intro s hs he
    obtain ⟨hsub, hcard⟩ := mem_mergeSets.mp hs
    have h := card_parts_mergeBlocks_add hsub hcard
    rw [he] at h
    omega
  change 0 < -(lambdaPartitionQ Λ π π)
  rw [lambdaPartitionQ, ite_eq_left rfl, sum_eq_zero fun s hs => ite_eq_right (hmerge s hs),
    zero_sub, neg_neg, lambdaPartitionRate_eq]
  exact lambdaTotalRate_pos hfin hΛ (by simpa [π, Finpartition.card_bot] using hL)

open ExchangeablePartition in
theorem xiMergers_rate_pos (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (hΞ : Ξ ≠ 0) (L : Sts n) (hL : 2 ≤ L.val.card) : 0 < (xiMergers Ξ L).rate ⊥ := by
  classical
  let b := Fintype.card (Carrier L.val)
  let e : Fin b ≃ Carrier L.val := (Fintype.equivFin _).symm
  let π : MergerPartition L.val := ⊥
  let σ : Finpartition (univ : Finset (Fin b)) := ⊥
  have hσ : xiBlockCount σ ∉ coalesced b := by
    rw [mem_coalesced, coe_xiBlockCount, Finpartition.card_bot, card_univ, Fintype.card_fin]
    simpa [b] using (by omega : ¬ L.val.card ≤ 1)
  have h := xiBlockChain_rate_pos hΞ hσ
  rw [xiBlockChain_rate_eq] at h
  change 0 < -(xiPartitionChain Ξ).Q σ σ at h
  change 0 < -(xiPartitionChain Ξ).Q π π
  rw [xiPartitionChain_Q_restrictAlong_equiv Ξ e, show restrictAlong e π = σ by
    exact restrictAlong_bot e.injective]
  exact h

/-- Two locus-local rewards and physically counted whole-graph rewards. -/
inductive Reward
  | heightLeft | heightRight | heightWhole
  | lengthLeft | lengthRight | lengthWhole

def reward (kind : Reward) (L : Sts n) : ℝ :=
  match kind with
  | .heightLeft => if na L.val = 0 then 0 else 1
  | .heightRight => if nb L.val = 0 then 0 else 1
  | .heightWhole => 1
  | .lengthLeft => na L.val
  | .lengthRight => nb L.val
  | .lengthWhole => L.val.card

theorem reward_nonneg (kind : Reward) (L : Sts n) : 0 ≤ reward kind L := by
  cases kind <;> simp only [reward] <;> positivity

/-- The whole occupation formula uses one labelled path, including cross terms
between either pair of marginal and whole-graph rewards. -/
def HasJointMoments (R : RateChain (Sts n)) (hn : 2 ≤ n) (i j : Reward) : Prop :=
  let A := jointEnd n
  let x := sampleStart n hn
  let U := occ R A
  let v := rew A (reward i)
  let w := rew A (reward j)
  (∫⁻ p, R.costBefore A (reward i) p ∂(R.jumpHoldLaw x.val)) = ENNReal.ofReal ((U *ᵥ v) x) ∧
  (∫⁻ p, R.costBefore A (reward i) p * R.costBefore A (reward j) p ∂(R.jumpHoldLaw x.val)) =
    ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x + (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x)

/-- The stopped path has the occupation-matrix first and mixed second moments. -/
theorem joint_moments (K : MergerChains n) {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (hK : ∀ L : Sts n, 2 ≤ L.val.card → 0 < (K L).rate ⊥) (i j : Reward) :
    HasJointMoments (chain K ρ hρ) hn i j := by
  have ha := empty_absorbing K ρ hρ
  have hr := reaches_empty K hρ hn hK
  exact ⟨phaseType_first_moment ha hr (reward_nonneg i) (sampleStart n hn),
    phaseType_cross_moment ha hr (reward_nonneg i) (reward_nonneg j) (sampleStart n hn)⟩

/-- The example Λ source concentrates at the half-size merger mark. -/
def exampleLambda : Measure ℝ := Measure.dirac (1 / 2)

def colourWeight (k : ℕ) : ℝ≥0 :=
  if k = 1 then 1 / 2 else if k ≤ 2 then 1 / 4 else 0

def halfQuarterColour : PMF ℕ :=
  PMF.ofFinset (fun k => (colourWeight k : ℝ≥0∞)) {0, 1, 2}
    (by
      exact_mod_cast (show ∑ k ∈ ({0, 1, 2} : Finset ℕ), colourWeight k = 1 by
        norm_num [colourWeight, sum_insert]))
    (fun k hk => by
      have hk' : 2 < k := by
        simp only [mem_insert, mem_singleton, not_or] at hk
        omega
      have hk₁ : k ≠ 1 := by omega
      simp [colourWeight, hk₁, not_le.mpr hk'])

/-- Colour 0 is dust, and the two active colours have masses 1/2 and 1/4. -/
def halfQuarterMass : ExchangeablePartition.RankedMass :=
  ⟨halfQuarterColour, by
    intro i j hij
    change (colourWeight (j + 1) : ℝ≥0∞) ≤ (colourWeight (i + 1) : ℝ≥0∞)
    apply ENNReal.coe_le_coe.mpr
    by_cases hi : i = 0
    · subst i
      simp only [colourWeight, zero_add, ↓reduceIte]
      split_ifs <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> norm_num
    · have hi' : i + 1 ≠ 1 := by omega
      have hj' : j + 1 ≠ 1 := by omega
      rw [colourWeight, colourWeight, ite_eq_right hi', ite_eq_right hj']
      split_ifs with hj hi2
      · exact le_rfl
      · omega
      · positivity
      · exact le_rfl⟩

theorem halfQuarterMass_weights :
    halfQuarterMass.val 0 = 1 / 4 ∧ halfQuarterMass.val 1 = 1 / 2 ∧
      halfQuarterMass.val 2 = 1 / 4 := by
  norm_num [halfQuarterMass, halfQuarterColour, colourWeight]

/-- The atom at the zero paintbox contributes Kingman binary events. -/
def zeroMergerMass : ExchangeablePartition.RankedMass :=
  ⟨PMF.pure 0, fun i j _ => by simp [PMF.pure_apply]⟩

open ExchangeablePartition in
theorem zeroMergerMass_collisionMass : paintboxCollisionMass zeroMergerMass = 0 := by
  rw [paintboxCollisionMass_eq_zero_iff]
  intro i
  simp [zeroMergerMass, PMF.pure_apply]

/-- The example Ξ source mixes the zero and two-family paintboxes. -/
def exampleXi : Measure ExchangeablePartition.RankedMass :=
  (1 / 4 : ℝ≥0) • Measure.dirac zeroMergerMass + (3 / 4 : ℝ≥0) • Measure.dirac halfQuarterMass

instance : IsFiniteMeasure exampleXi := by unfold exampleXi; infer_instance

theorem exampleXi_univ : exampleXi Set.univ = 1 := by
  have h : (1 / 4 : ℝ≥0) + 3 / 4 = 1 := by norm_num
  simpa [exampleXi, Measure.add_apply, ENNReal.coe_add] using congrArg ENNReal.ofNNReal h

open ExchangeablePartition in
/-- A prescribed pair-of-pairs has positive off-diagonal rate under the
example Ξ source. The same partition has zero Λ rate. -/
theorem paired_partition_rate :
    0 < (xiPartitionChain (α := Fin 4) exampleXi).Q ⊥ xiTwoPairPartition ∧
      (lambdaPartitionChain (Fin 4) exampleLambda).Q ⊥ xiTwoPairPartition = 0 := by
  classical
  let π : Finpartition (univ : Finset (Fin 4)) := ⊥
  let σ := xiTwoPairPartition
  have hp : halfQuarterMass.val 2 ≠ 0 := by
    change (colourWeight 2 : ℝ≥0∞) ≠ 0
    norm_num [colourWeight]
  have hpos := xiPaintboxQ_twoPair_pos halfQuarterMass hp
  have hzero := xiPaintboxQ_off_diag_nonneg zeroMergerMass π σ
    (Ne.symm xiTwoPairPartition_ne_bot)
  constructor
  · change 0 < ∫ s, xiPaintboxQ s π σ ∂exampleXi
    rw [exampleXi, integral_add_measure (integrable_xiPaintboxQ _ π σ)
      (integrable_xiPaintboxQ _ π σ)]
    simp only [integral_smul_nnreal_measure]
    rw [integral_dirac' _ _ (measurable_xiPaintboxQ π σ).stronglyMeasurable,
      integral_dirac' _ _ (measurable_xiPaintboxQ π σ).stronglyMeasurable]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hzero)
      (mul_pos (by positivity) hpos)
  · change lambdaPartitionQ exampleLambda π σ = 0
    rw [lambdaPartitionQ, ite_eq_right xiTwoPairPartition_ne_bot, sub_zero]
    exact sum_eq_zero fun t ht => ite_eq_right (mergeBlocks_bot_ne_xiTwoPairPartition ht)

open ExchangeablePartition in
/-- The positive Ξ partition rate induces one ARG jump that applies both
group unions. The equivalence names the four actual carriers. -/
theorem paired_partition_adj {L : Sts n} (e : Fin 4 ≃ Carrier L.val)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : (∅ : Finset (Fin n)) ≠ univ) :
    let σ := restrictAlong e.symm xiTwoPairPartition
    (chain (xiMergers exampleXi) ρ hρ).Adj L ⟨coagulate σ, inv_coagulate L.property σ hn⟩ := by
  let σ := restrictAlong e.symm xiTwoPairPartition
  have he : (e.symm : Carrier L.val → Fin 4) ∘ (e : Fin 4 → Carrier L.val) = id :=
    funext e.symm_apply_apply
  have hσ : restrictAlong e σ = xiTwoPairPartition := by
    rw [show σ = restrictAlong e.symm xiTwoPairPartition from rfl, ← restrictAlong_comp,
      he, restrictAlong_id]
  have hbot : restrictAlong e (⊥ : MergerPartition L.val) = ⊥ :=
    restrictAlong_bot e.injective
  have hne : σ ≠ ⊥ := fun h => xiTwoPairPartition_ne_bot (hσ.symm.trans (h ▸ hbot))
  apply adj_coagulate (xiMergers exampleXi) hρ hne _ hn
  change 0 < (xiPartitionChain (α := Carrier L.val) exampleXi).Q ⊥ σ
  rw [xiPartitionChain_Q_restrictAlong_equiv exampleXi e, hbot, hσ]
  exact paired_partition_rate.1

theorem exampleLambda_joint_moments {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n) (i j : Reward) :
    HasJointMoments (chain (lambdaMergers exampleLambda) ρ hρ) hn i j := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hlam : exampleLambda (Set.Icc 0 1) = 1 := Measure.dirac_apply_of_mem hp
  exact joint_moments _ hρ hn
    (lambdaMergers_rate_pos _ (by simp [hlam]) (by simp [hlam])) i j

theorem exampleXi_joint_moments {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n) (i j : Reward) :
    HasJointMoments (chain (xiMergers exampleXi) ρ hρ) hn i j := by
  have hΞ : exampleXi ≠ 0 := fun h => by simpa [h] using exampleXi_univ
  exact joint_moments _ hρ hn (xiMergers_rate_pos _ hΞ) i j

/-- The two marginal trees and the genealogy of both loci. -/
inductive Scope
  | left | right | whole

def Scope.height : Scope → Reward
  | .left => .heightLeft
  | .right => .heightRight
  | .whole => .heightWhole

def Scope.length : Scope → Reward
  | .left => .lengthLeft
  | .right => .lengthRight
  | .whole => .lengthWhole

theorem exampleLambda_height_moments {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (i : Scope) (j : Reward) :
    HasJointMoments (chain (lambdaMergers exampleLambda) ρ hρ) hn i.height j :=
  exampleLambda_joint_moments hρ hn i.height j

theorem exampleLambda_length_moments {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (i : Scope) (j : Reward) :
    HasJointMoments (chain (lambdaMergers exampleLambda) ρ hρ) hn i.length j :=
  exampleLambda_joint_moments hρ hn i.length j

theorem exampleXi_height_moments {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (i : Scope) (j : Reward) :
    HasJointMoments (chain (xiMergers exampleXi) ρ hρ) hn i.height j :=
  exampleXi_joint_moments hρ hn i.height j

theorem exampleXi_length_moments {ρ : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (i : Scope) (j : Reward) :
    HasJointMoments (chain (xiMergers exampleXi) ρ hρ) hn i.length j :=
  exampleXi_joint_moments hρ hn i.length j

end Rhone.Coalescent.TwoLocusMultipleMerger
