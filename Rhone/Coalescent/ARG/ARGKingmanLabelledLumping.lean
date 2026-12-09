/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocusCountLumping
public import Rhone.Coalescent.BranchLengthMoments.Length
public import Rhone.Coalescent.KingmanPartition
public import Rhone.Coalescent.MarginalLumping.LengthB
public import Rhone.MarkovChain.JumpProcesses.RateLumpingCylinder
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity

/-!
# Labelled Kingman projections of a two-locus ARG

Source: hudson1983, pp. 188–189; kingman1982, pp. 236–237. -/

@[expose] public section

namespace Rhone.Coalescent.ARGKingmanLabelledLumping
open Finset MarkovChain TwoLocusGenealogy TypedAncestralChain IntervalCounts

def Legal {n : ℕ} (L : Finset (Lin n)) : Prop :=
  WF L ∧ coverA L = univ ∧ coverB L = univ

abbrev State (n : ℕ) := {L : Finset (Lin n) // Legal L}
abbrev Parts (n : ℕ) := Finpartition (univ : Finset (Fin n))

noncomputable instance (n : ℕ) : Fintype (State n) :=
  by classical exact Subtype.fintype _

theorem legal_coal {n : ℕ} {L : Finset (Lin n)} (h : Legal L)
    {p q : Lin n} (hp : p ∈ L) (hq : q ∈ L.erase p) :
    Legal (coalL L p q) :=
  ⟨h.1.coal hp (mem_of_mem_erase hq),
    (coverA_coal hp hq).trans h.2.1, (coverB_coal hp hq).trans h.2.2⟩

theorem legal_rec {n : ℕ} {L : Finset (Lin n)} (h : Legal L) {p : Lin n} (hp : p ∈ carC L) :
    Legal (recL L p) := by
  obtain ⟨hL, hA, hB⟩ := mem_carC.mp hp
  exact ⟨h.1.recomb hL hA hB, (coverA_rec h.1 hL).trans h.2.1,
    (coverB_rec h.1 hL).trans h.2.2⟩

theorem q_zero_outside {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {L M : Finset (Lin n)} (hL : Legal L) (hM : ¬ Legal M) :
    (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L M = 0 := by
  have hn : L ≠ M := fun e => hM (e ▸ hL)
  rw [argRateChain_Q_of_ne le_rfl le_rfl hρ hn, stepU]
  simp only [zero_mul, add_zero]
  have hc : (∑ p ∈ L, ∑ q ∈ L.erase p, if coalL L p q = M then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    exact ite_eq_right (fun (e : coalL L p q = M) => hM (e ▸ legal_coal hL hp hq))
  have hr : (∑ p ∈ carC L, if recL L p = M then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro p hp
    exact ite_eq_right (fun (e : recL L p = M) => hM (e ▸ legal_rec hL hp))
  rw [hc, hr]
  ring

theorem sum_legal {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (L : State n)
    (g : Finset (Lin n) → ℝ) :
    (∑ M : State n, (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M.val * g M.val) =
      ∑ M : Finset (Lin n), (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M * g M := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (Legal (n := n))
    (fun M : Finset (Lin n) => (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M * g M)
  have hz : (∑ M : {M : Finset (Lin n) // ¬ Legal M},
      (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M.val * g M.val) = 0 := by
    apply sum_eq_zero
    intro M _
    rw [q_zero_outside ρ hρ L.property M.property, zero_mul]
  simpa only [hz, add_zero] using hs

noncomputable def legalChain (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain (State n) where
  Q L M := (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M.val
  off_diag_nonneg L M hn :=
    (argRateChain 0 0 ρ le_rfl le_rfl hρ).off_diag_nonneg _ _ (fun e => hn (Subtype.ext e))
  row_sum L := by
    have h := sum_legal ρ hρ L (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans ((argRateChain (n := n) 0 0 ρ le_rfl le_rfl hρ).row_sum L.val)

def projectA {n : ℕ} (L : State n) : Parts n where
  parts := partA L.val
  supIndep := by
    apply supIndep_iff_pairwiseDisjoint.mpr
    intro B hB C hC hne
    obtain ⟨p, hp, rfl⟩ := mem_partA.mp hB
    obtain ⟨q, hq, rfl⟩ := mem_partA.mp hC
    exact L.property.1.disjA p (mem_carA.mp hp).1 q (mem_carA.mp hq).1
      (fun e => hne (congrArg Prod.fst e))
  sup_parts := by
    apply eq_univ_of_forall
    intro i
    have hi : i ∈ coverA L.val := by rw [L.property.2.1]; exact mem_univ _
    obtain ⟨p, hp, hip⟩ := mem_coverA.mp hi
    exact mem_sup.mpr ⟨p.1, mem_partA.mpr ⟨p, mem_carA.mpr ⟨hp, ⟨i, hip⟩⟩, rfl⟩, hip⟩
  bot_notMem := by
    intro h
    obtain ⟨p, hp, he⟩ := mem_partA.mp h
    exact (mem_carA.mp hp).2.ne_empty he

private theorem sum_ordered_pairs {α : Type*} [DecidableEq α] (s : Finset α)
    (f : Finset α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s.erase a, f {a,b}) =
      2 * ∑ u ∈ s.powersetCard 2, f u := by
  induction s using Finset.induction_on with
  | empty =>
    rw [powersetCard_eq_empty.mpr (by simp)]
    simp
  | @insert a s ha ih =>
    rw [sum_insert ha, erase_insert ha]
    have ho (b : α) (hb : b ∈ s) :
        (∑ c ∈ (insert a s).erase b, f {b,c}) =
          f {a,b} + ∑ c ∈ s.erase b, f {b,c} := by
      have hn : a ≠ b := fun h => ha (h.symm ▸ hb)
      rw [erase_insert_of_ne hn, sum_insert (fun ht => ha (mem_of_mem_erase ht))]
      congr 1
      rw [pair_comm]
    rw [sum_congr rfl (fun b hb => ho b hb), sum_add_distrib, ih,
      powersetCard_succ_insert ha 1]
    have hd : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      apply disjoint_left.mpr
      intro t ht hu
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hu
      exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self a u))
    rw [sum_union hd]
    have hinj : Set.InjOn (insert a) (↑(s.powersetCard 1) : Set (Finset α)) := by
      intro t ht u hu he
      have hat : a ∉ t := fun h => ha ((mem_powersetCard.mp ht).1 h)
      have hau : a ∉ u := fun h => ha ((mem_powersetCard.mp hu).1 h)
      have h := congrArg (fun t : Finset α => t.erase a) he
      simpa [hat, hau] using h
    rw [sum_image hinj, powersetCard_one, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    ring

private theorem parts_mergePair {n : ℕ} (π : Parts n) {a b : Finset (Fin n)}
    (ha : a ∈ π.parts) (hb : b ∈ π.parts) :
    (mergeBlocks π {a,b}).parts = mergeP π.parts a b := by
  have hs : ({a,b} : Finset (Finset (Fin n))) ⊆ π.parts := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    exact hu.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  rw [parts_mergeBlocks hs (Finset.insert_nonempty _ _), mergeP]
  congr 1
  · simp
  · ext u
    simp [and_left_comm, and_comm, and_assoc, eq_comm]

private noncomputable def extendParts {n : ℕ} (g : Parts n → ℝ) :
    Finset (Finset (Fin n)) → ℝ := fun P => by
  classical
  exact if hp : ∃ π : Parts n, π.parts = P then g hp.choose else 0

private theorem extendParts_eq {n : ℕ} (g : Parts n → ℝ) (π : Parts n) :
    extendParts g π.parts = g π := by
  classical
  let H : ∃ σ : Parts n, σ.parts = π.parts := ⟨π,rfl⟩
  unfold extendParts
  rw [dite_eq_left H, Finpartition.ext H.choose_spec]

private theorem sum_kingman {n : ℕ} (π : Parts n) (g : Parts n → ℝ) :
    (∑ u ∈ π.parts.powersetCard 2, (g (mergeBlocks π u) - g π)) =
      ∑ σ : Parts n, (partitionChain (Fin n)).Q π σ * g σ := by
  classical
  have hI : Set.InjOn (mergeBlocks π) (↑(π.parts.powersetCard 2) : Set (Finset (Finset (Fin n)))) := by
    intro a ha b hb he
    rw [mem_coe, mem_powersetCard] at ha hb
    rw [← parts_sdiff_parts_mergeBlocks ha.1 ha.2, ← parts_sdiff_parts_mergeBlocks hb.1 hb.2, he]
  have hM :
      (∑ σ ∈ merges π, (g σ - g π)) =
        ∑ u ∈ π.parts.powersetCard 2, (g (mergeBlocks π u) - g π) :=
    sum_image (f := fun σ => g σ - g π) hI
  rw [← hM]
  have hsum : (∑ σ : Parts n, if σ ∈ merges π then g σ else 0) = ∑ σ ∈ merges π, g σ := by
    rw [← sum_filter]
    exact sum_congr (by ext σ; simp) (fun _ _ => rfl)
  have hd : (∑ σ : Parts n, if σ = π then (coalRate π.parts.card : ℝ) * g σ else 0) =
      (coalRate π.parts.card : ℝ) * g π := by simp
  simp only [partitionChain_Q, partitionQ, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  rw [hsum, hd, sum_const, nsmul_eq_mul, coalRate_cast_eq_choose, card_merges]

theorem generator_projectA {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (L : State n) (g : Parts n → ℝ) :
    (∑ M : State n, (legalChain n ρ hρ).Q L M * g (projectA M)) =
      ∑ σ : Parts n, (partitionChain (Fin n)).Q (projectA L) σ * g σ := by
  classical
  let f := extendParts g
  let π := projectA L
  calc
    _ = ∑ M : State n, (argRateChain 0 0 ρ le_rfl le_rfl hρ).Q L.val M.val * f (partA M.val) := by
      apply sum_congr rfl
      intro M _
      have hm : f (partA M.val) = g (projectA M) := extendParts_eq g (projectA M)
      rw [hm]
      rfl
    _ = (stepArg ρ (fun M => f (partA M)) L.val - dtotArg ρ L.val * f (partA L.val)) / 2 := by
      rw [sum_legal ρ hρ L (fun M => f (partA M))]
      refine (argRateChain_generator_stepU ρ hρ L.val (fun M => f (partA M))).trans ?_
      rw [BranchLengthMoments.stepU_zero_eq_stepArg, BranchLengthMoments.dtot_zero_eq_dtotArg]
      ring
    _ = (∑ a ∈ π.parts, ∑ b ∈ π.parts.erase a, (g (mergeBlocks π {a,b}) - g π)) / 2 := by
      rw [kingman_generator L.property.1]
      congr 1
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have hparts := parts_mergePair π ha (mem_of_mem_erase hb)
      rw [← show π.parts = partA L.val from rfl, ← hparts]
      exact congrArg₂ (· - ·) (extendParts_eq g (mergeBlocks π {a,b})) (extendParts_eq g π)
    _ = _ := by
      rw [sum_ordered_pairs π.parts (fun u => g (mergeBlocks π u) - g π)]
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sum_kingman]

theorem legalChain_lumps_projectA (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (legalChain n ρ hρ).Lumps projectA (partitionChain (Fin n)) := by
  classical
  intro L t
  have h := generator_projectA ρ hρ L (fun σ => if σ = t then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, sum_filter, sum_ite_eq', mem_univ, ite_true] using h

def sampleStart (n : ℕ) : State n :=
  ⟨fullState n, fullState_wf, BranchLengthMoments.coverA_fullState,
    MarginalLumping.coverB_fullState⟩

theorem projectA_sampleStart (n : ℕ) : projectA (sampleStart n) = ⊥ := by
  apply Finpartition.ext
  change partA (fullState n) = (⊥ : Parts n).parts
  rw [BranchLengthMoments.partA_fullState, Finpartition.parts_bot, map_eq_image]
  rfl

theorem projectA_fdd (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (L : State n)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (z : Fin (m + 1) → Parts n) :
    (∑ y : {y : Fin (m + 1) → State n // ∀ i, projectA (y i) = z i},
      (legalChain n ρ hρ).semigroup (v 0) L (y.val 0) *
        ∏ j : Fin m, (legalChain n ρ hρ).semigroup (v j.succ - v j.castSucc)
          (y.val j.castSucc) (y.val j.succ)) =
      (partitionChain (Fin n)).semigroup (v 0) (projectA L) (z 0) *
        ∏ j : Fin m, (partitionChain (Fin n)).semigroup (v j.succ - v j.castSucc)
          (z j.castSucc) (z j.succ) :=
  (legalChain_lumps_projectA n ρ hρ).sum_semigroup_cylinder_subtype L v z

open MeasureTheory External.RandomTrees.Skorokhod in
theorem projectA_pathLaw (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (L : State n)
    [MetricSpace (State n)] [MetricSpace (Parts n)]
    [MeasurableSpace (State n)] [DiscreteMeasurableSpace (State n)]
    [MeasurableSpace (Parts n)] [DiscreteMeasurableSpace (Parts n)]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (State n))] [BorelSpace (D T (State n))]
    [MeasurableSpace (D T (Parts n))] [BorelSpace (D T (Parts n))] :
    (((legalChain n ρ hρ).jumpHoldLaw L).map
        ((legalChain n ρ hρ).uncappedJumpHoldPath hT id)).map
      (skorokhodStateMap (continuous_of_discreteTopology :
        Continuous (projectA (n := n)))) =
        ((partitionChain (Fin n)).jumpHoldLaw (projectA L)).map
          ((partitionChain (Fin n)).uncappedJumpHoldPath hT id) :=
  (legalChain_lumps_projectA n ρ hρ).map_uncappedJumpHoldPath hT L

end Rhone.Coalescent.ARGKingmanLabelledLumping
