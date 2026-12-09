/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.StructuredCoalescentReach
public import Rhone.Coalescent.Lambda.NeutralTreeMoments
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.Xi.Uniqueness
public import Rhone.MarkovChain.JumpProcesses.PhaseTypeRewardMoments

/-! # Finite labelled island generators with local multiple mergers

Each active block is represented by a root in the structured state. The
local partition generator starts from the discrete partition of the roots
in the event's deme. This transports the full local partition transition
to a single jump of the spatial process.

Sources: Pitman (1999), Sec. 1, Eq. (1); Schweinsberg (2000), Thm. 2,
Eq. (11). -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.IslandMultipleMerger

open Structured Finset MarkovChain MeasureTheory
open scoped BigOperators ENNReal NNReal

variable {n d : ℕ}

/-- The active block representatives in a specified deme. -/
abbrev LocalRoots (x : State n d) (a : Fin d) := {i : Fin n // x i = Sum.inr a}

/-- Each local coagulation is a partition of the extant blocks in its deme. -/
abbrev LocalPartition (x : State n d) (a : Fin d) :=
  Finpartition (univ : Finset (LocalRoots x a))

/-- Choose the least active representative of the new local block. -/
def representative {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (i : LocalRoots x a) : LocalRoots x a :=
  (σ.part i).min' ⟨i, (σ.mem_part_self).2 (mem_univ i)⟩

theorem representative_mem {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (i : LocalRoots x a) : representative σ i ∈ σ.part i :=
  min'_mem _ _

/-- A local quartet can, for instance, send its first pair to one
representative and its second pair to another in a single update. Members
of an old block follow its representative. Outside roots and their
blocks retain their locations. -/
def relocate {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (v : Fin n ⊕ Fin d) (i : Fin n) : Fin n ⊕ Fin d :=
  match v with
  | .inl root =>
      if h : x root = .inr a then .inl (representative σ ⟨root, h⟩).1 else .inl root
  | .inr _ =>
      if h : x i = .inr a then
        let root := (representative σ ⟨i, h⟩).1
        if root = i then v else .inl root
      else v

/-- Apply all groups in the same local paintbox partition simultaneously. -/
def coagulate {x : State n d} {a : Fin d} (σ : LocalPartition x a) : State n d :=
  fun i => relocate σ (x i) i

theorem representative_eq_iff {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (i j : LocalRoots x a) : representative σ i = representative σ j ↔ σ.part i = σ.part j := by
  constructor
  · intro h
    exact σ.eq_of_mem_parts (σ.part_mem.mpr (mem_univ i)) (σ.part_mem.mpr (mem_univ j))
      (representative_mem σ i) (h.symm ▸ representative_mem σ j)
  · intro h
    exact le_antisymm
      (min'_le _ _ (h.symm ▸ representative_mem σ j))
      (min'_le _ _ (h ▸ representative_mem σ i))

theorem representative_fixed {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (i : LocalRoots x a) : representative σ (representative σ i) = representative σ i := by
  exact (representative_eq_iff σ _ _).2
    (σ.part_eq_of_mem (σ.part_mem.2 (mem_univ i)) (representative_mem σ i))

theorem coagulate_at_representative {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (i : LocalRoots x a) : coagulate σ (representative σ i).1 = Sum.inr a := by
  simp [coagulate, relocate, (representative σ i).property, representative_fixed]

/-- Each inherited label points directly to a live representative. -/
def Valid (x : State n d) : Prop :=
  ∀ i r, x i = Sum.inl r → ∃ a, x r = Sum.inr a

theorem valid_migrate {x : State n d} (hx : Valid x) (i : Fin n) (b : Fin d) :
    Valid (migrate x i b) := by
  intro k r hk
  have hki : k ≠ i := fun he => by
    subst k
    simp [migrate_apply_self] at hk
  rw [migrate_apply_of_ne x hki b] at hk
  by_cases hri : r = i
  · subst r
    exact ⟨b, migrate_apply_self x i b⟩
  · obtain ⟨c, hc⟩ := hx k r hk
    exact ⟨c, (migrate_apply_of_ne x hri b).trans hc⟩

theorem valid_coagulate {x : State n d} {a : Fin d} (hx : Valid x)
    (σ : LocalPartition x a) : Valid (coagulate σ) := by
  intro i r hr
  cases hi : x i with
  | inr b =>
      by_cases hba : b = a
      · subst b
        by_cases he : (representative σ ⟨i, hi⟩).1 = i
        · simp [coagulate, relocate, hi, he] at hr
        · have h : (representative σ ⟨i, hi⟩).1 = r := by
            simpa [coagulate, relocate, hi, he] using hr
          exact ⟨a, h ▸ coagulate_at_representative σ ⟨i, hi⟩⟩
      · simp [coagulate, relocate, hi, hba] at hr
  | inl q =>
      by_cases ha : x q = Sum.inr a
      · have h : (representative σ ⟨q, ha⟩).1 = r := by
          simpa [coagulate, relocate, hi, ha] using hr
        exact ⟨a, h ▸ coagulate_at_representative σ ⟨q, ha⟩⟩
      · have h : q = r := by simpa [coagulate, relocate, hi, ha] using hr
        subst r
        obtain ⟨b, hb⟩ := hx i q hi
        have hba : b ≠ a := fun he => ha (he ▸ hb)
        exact ⟨b, by simp [coagulate, relocate, hb, hba]⟩

/-- Read the current root of a sampled label from the structured state. -/
def rootOf (x : State n d) (i : Fin n) : Fin n :=
  match x i with
  | .inl r => r
  | .inr _ => i

theorem rootOf_coagulate_local {x : State n d} {a : Fin d} (σ : LocalPartition x a)
    (i : LocalRoots x a) :
    rootOf (coagulate σ) i.1 = (representative σ i).1 := by
  by_cases h : (representative σ i).1 = i.1
  · simp [rootOf, coagulate, relocate, i.property, h]
  · simp [rootOf, coagulate, relocate, i.property, h]

/-- Exactly the roots in a common group of the local partition coalesce.
Distinct simultaneous merger groups retain distinct new representatives. -/
theorem same_root_after_coagulate_iff {x : State n d} {a : Fin d}
    (σ : LocalPartition x a) (i j : LocalRoots x a) :
    rootOf (coagulate σ) i.1 = rootOf (coagulate σ) j.1 ↔ σ.part i = σ.part j := by
  rw [rootOf_coagulate_local, rootOf_coagulate_local, ← representative_eq_iff]
  exact Subtype.val_injective.eq_iff

theorem coagulate_lineages_lt {x : State n d} {a : Fin d} {σ : LocalPartition x a}
    (hσ : σ ≠ ⊥) : lineages (coagulate σ) < lineages x := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    cases h : x i with
    | inl r => by_cases hr : x r = Sum.inr a <;> simp [coagulate, relocate, h, hr] at hi
    | inr b => rfl
  · intro heq
    apply hσ
    have hrep (i : LocalRoots x a) : representative σ i = i := by
      apply Subtype.ext
      have hi : i.1 ∈ univ.filter fun k => (coagulate σ k).isRight = true := by
        rw [heq]
        simp [i.property]
      by_contra hne
      simp [coagulate, relocate, i.property, hne] at hi
    apply eq_of_part_eq
    intro i
    rw [part_bot]
    ext j
    rw [mem_singleton, σ.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i),
      ← representative_eq_iff, hrep, hrep]

/-- Local paintboxes may vary with the deme. The dependence on the state
provides the finite index type for the active blocks in that deme. -/
abbrev LocalChains (n d : ℕ) :=
  ∀ (x : State n d) (a : Fin d), RateChain (LocalPartition x a)

/-- Kingman atoms of the local Λ measure are already included by the
finite Λ partition chain. -/
def lambdaLocal (Λ : Fin d → Measure ℝ) : LocalChains n d :=
  fun x a => lambdaPartitionChain (LocalRoots x a) (Λ a)

theorem lambdaLocal_rate_pos (Λ : Fin d → Measure ℝ)
    (hfin : ∀ a, Λ a (Set.Icc 0 1) ≠ ⊤) (hpos : ∀ a, Λ a (Set.Icc 0 1) ≠ 0)
    (x : State n d) (a : Fin d) (hc : 2 ≤ Fintype.card (LocalRoots x a)) :
    0 < (lambdaLocal Λ x a).rate ⊥ := by
  classical
  let π : LocalPartition x a := ⊥
  have hmerge : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ π := by
    intro s hs he
    obtain ⟨hsub, hcard⟩ := mem_mergeSets.mp hs
    have h := card_parts_mergeBlocks_add hsub hcard
    rw [he] at h
    omega
  change 0 < -(lambdaPartitionQ (Λ a) π π)
  rw [lambdaPartitionQ, ite_eq_left rfl, sum_eq_zero (fun s hs => ite_eq_right (hmerge s hs)),
    zero_sub, neg_neg, lambdaPartitionRate_eq]
  apply lambdaTotalRate_pos (hfin a) (hpos a)
  simpa [π, Finpartition.card_bot] using hc

/-- Each local Ξ clock retains its simultaneous disjoint merger groups. -/
def xiLocal (Ξ : Fin d → Measure ExchangeablePartition.RankedMass)
    [∀ a, IsFiniteMeasure (Ξ a)] : LocalChains n d :=
  fun _ a => ExchangeablePartition.xiPartitionChain (Ξ a)

open ExchangeablePartition in
theorem xiLocal_rate_pos (Ξ : Fin d → Measure RankedMass) [∀ a, IsFiniteMeasure (Ξ a)]
    (hpos : ∀ a, Ξ a ≠ 0) (x : State n d) (a : Fin d)
    (hc : 2 ≤ Fintype.card (LocalRoots x a)) : 0 < (xiLocal Ξ x a).rate ⊥ := by
  classical
  let b := Fintype.card (LocalRoots x a)
  let e : Fin b ≃ LocalRoots x a := (Fintype.equivFin _).symm
  let π : LocalPartition x a := ⊥
  let σ : Finpartition (univ : Finset (Fin b)) := ⊥
  have hσ : xiBlockCount σ ∉ coalesced b := by
    rw [mem_coalesced, coe_xiBlockCount, Finpartition.card_bot, card_univ, Fintype.card_fin]
    omega
  have h := xiBlockChain_rate_pos (hpos a) hσ
  rw [xiBlockChain_rate_eq] at h
  change 0 < -(xiPartitionChain (Ξ a)).Q σ σ at h
  change 0 < -(xiPartitionChain (Ξ a)).Q π π
  rw [xiPartitionChain_Q_restrictAlong_equiv (Ξ a) e, show restrictAlong e π = σ by
    exact restrictAlong_bot e.injective]
  exact h

/-- Spatial jump rates, with terminal rows stopped at the MRCA. -/
def eventRate (M : Fin d → Fin d → ℝ) (localChain : LocalChains n d)
    (x y : State n d) : ℝ :=
  if x = y ∨ x ∈ single n d then 0 else
    Structured.eventRate M (fun _ => 0) x y +
    ∑ a, ∑ σ : LocalPartition x a,
      if σ ≠ ⊥ ∧ y = coagulate σ then (localChain x a).Q ⊥ σ else 0

theorem eventRate_nonneg (M : Fin d → Fin d → ℝ) (localChain : LocalChains n d)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) (x y : State n d) :
    0 ≤ eventRate M localChain x y := by
  classical
  unfold eventRate
  split_ifs with h
  · exact le_rfl
  · refine add_nonneg (Structured.eventRate_nonneg _ _ hM (fun _ => le_rfl) x y) ?_
    refine sum_nonneg fun a _ => sum_nonneg fun σ _ => ?_
    split_ifs with hσ
    · exact (localChain x a).off_diag_nonneg ⊥ σ hσ.1.symm
    · exact le_rfl

/-- The stopped island chain adds all rates yielding a given labelled target
and puts the negative exit rate on the diagonal. -/
def chain (M : Fin d → Fin d → ℝ) (localChain : LocalChains n d)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) : RateChain (State n d) where
  Q x y := eventRate M localChain x y - if x = y then ∑ z, eventRate M localChain x z else 0
  off_diag_nonneg x y hxy := by
    simpa [hxy] using eventRate_nonneg M localChain hM x y
  row_sum x := by
    classical
    simp [sum_sub_distrib]

theorem absorbing (M : Fin d → Fin d → ℝ) (localChain : LocalChains n d)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b) :
    (chain M localChain hM).jumpChain.IsAbsorbingSet (single n d) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro x hx
  change -(eventRate M localChain x x - if x = x then
    ∑ z, eventRate M localChain x z else 0) = 0
  simp [eventRate, hx]

variable (M : Fin d → Fin d → ℝ) (localChain : LocalChains n d)
    (hM : ∀ a b, a ≠ b → 0 ≤ M a b)

theorem adj_migrate {x : State n d} (hx : x ∉ single n d) {i : Fin n}
    {a b : Fin d} (hi : x i = Sum.inr a) (hab : MigAdj M a b) :
    (chain M localChain hM).Adj x (migrate x i b) := by
  classical
  have hne := migrate_ne x hi hab.1
  refine ⟨hne, ?_⟩
  change 0 < eventRate M localChain x (migrate x i b) -
    if x = migrate x i b then _ else 0
  rw [ite_eq_right hne, sub_zero, eventRate, ite_eq_right (not_or_intro hne hx),
    Structured.eventRate_migrate M (fun _ => 0) x hi hab.1]
  exact add_pos_of_pos_of_nonneg hab.2 (sum_nonneg fun a _ => sum_nonneg fun σ _ => by
    split_ifs with h
    · exact (localChain x a).off_diag_nonneg _ _ h.1.symm
    · exact le_rfl)

theorem adj_coagulate {x : State n d} (hx : x ∉ single n d) {a : Fin d}
    {σ : LocalPartition x a} (hσ : σ ≠ ⊥) (hr : 0 < (localChain x a).Q ⊥ σ) :
    (chain M localChain hM).Adj x (coagulate σ) := by
  classical
  have hne : x ≠ coagulate σ := fun h => (coagulate_lineages_lt hσ).ne (congrArg lineages h.symm)
  refine ⟨hne, ?_⟩
  change 0 < eventRate M localChain x (coagulate σ) -
    if x = coagulate σ then _ else 0
  rw [ite_eq_right hne, sub_zero, eventRate, ite_eq_right (not_or_intro hne hx)]
  apply add_pos_of_nonneg_of_pos (Structured.eventRate_nonneg _ _ hM (fun _ => le_rfl) _ _)
  let f (a : Fin d) (σ' : LocalPartition x a) :=
    if σ' ≠ ⊥ ∧ coagulate σ = coagulate σ' then (localChain x a).Q ⊥ σ' else 0
  have hf (a : Fin d) (σ' : LocalPartition x a) : 0 ≤ f a σ' := by
    unfold f
    split_ifs with h
    · exact (localChain x a).off_diag_nonneg _ _ h.1.symm
    · exact le_rfl
  have ha : 0 < ∑ σ', f a σ' :=
    (by simpa [f, hσ] using hr : 0 < f a σ).trans_le
      (single_le_sum (fun σ' _ => hf a σ') (mem_univ σ))
  change 0 < ∑ b, ∑ σ' : LocalPartition x b, f b σ'
  exact ha.trans_le (single_le_sum (f := fun b => ∑ σ' : LocalPartition x b, f b σ')
    (fun b _ => sum_nonneg fun σ' _ => hf b σ') (mem_univ a))

theorem migrates {x : State n d} (hx : x ∉ single n d) {i : Fin n}
    {a b : Fin d} (hi : x i = Sum.inr a) (hab : Relation.ReflTransGen (MigAdj M) a b) :
    Relation.ReflTransGen (chain M localChain hM).Adj x (migrate x i b) := by
  induction hab with
  | refl => rw [migrate, ← hi, Function.update_eq_self]
  | @tail b' b'' _ hbc ih =>
    have hx' : migrate x i b' ∉ single n d := by
      rwa [mem_single, lineages_migrate x hi, ← mem_single]
    have h := adj_migrate M localChain hM hx' (migrate_apply_self x i b') hbc
    apply ih.tail
    simpa only [migrate, Function.update_idem] using h

/-- Any nonzero local exit rate with at least two extant blocks suffices.
Migration first brings two roots into one deme and a local positive jump
strictly reduces the number of roots. -/
theorem reaches_single (hirr : MigIrreducible M)
    (hlocal : ∀ x a, 2 ≤ Fintype.card (LocalRoots x a) → 0 < (localChain x a).rate ⊥) :
    (chain M localChain hM).jumpChain.Reaches (single n d) := by
  classical
  apply RateChain.reaches_of_reflTransGen
  have key : ∀ k (x : State n d), lineages x ≤ k → ∃ y ∈ single n d,
      Relation.ReflTransGen (chain M localChain hM).Adj x y := by
    intro k
    induction k with
    | zero => exact fun x hx => ⟨x, mem_single.2 (by omega), .refl⟩
    | succ k ih =>
      intro x hx
      by_cases h1 : x ∈ single n d
      · exact ⟨x, h1, .refl⟩
      have hn : 1 < lineages x := not_le.mp (mt mem_single.mpr h1)
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hn
      obtain ⟨a, ha⟩ := Sum.isRight_iff.mp (mem_filter.mp hi).2
      obtain ⟨b, hb⟩ := Sum.isRight_iff.mp (mem_filter.mp hj).2
      let y := migrate x i b
      have hy : lineages y = lineages x := lineages_migrate x ha b
      have hy₁ : y ∉ single n d := by simpa [mem_single, hy] using h1
      have hi' : y i = Sum.inr b := migrate_apply_self x i b
      have hj' : y j = Sum.inr b := (migrate_apply_of_ne x hij.symm b).trans hb
      let i' : LocalRoots y b := ⟨i, hi'⟩
      let j' : LocalRoots y b := ⟨j, hj'⟩
      have hij' : i' ≠ j' := fun he => hij (congrArg Subtype.val he)
      have hc : 2 ≤ Fintype.card (LocalRoots y b) := by
        rw [← card_univ]
        calc 2 = ({i', j'} : Finset (LocalRoots y b)).card := by simp [hij']
          _ ≤ _ := card_le_card (subset_univ _)
      have h := hlocal y b hc
      rw [RateChain.rate_eq_sum] at h
      obtain ⟨σ, hσ, hp⟩ := (sum_pos_iff_of_nonneg
        (fun σ hσ => (localChain y b).off_diag_nonneg _ _ (ne_of_mem_erase hσ).symm)).mp h
      have hne := ne_of_mem_erase hσ
      obtain ⟨z, hz, hpath⟩ := ih (coagulate σ) (by have := coagulate_lineages_lt hne; omega)
      exact ⟨z, hz, ((migrates M localChain hM h1 ha (hirr a b)).tail
        (adj_coagulate M localChain hM hy₁ hne hp)).trans hpath⟩
  exact fun x => key (lineages x) x le_rfl

open PhaseType Matrix

/-- A sample starts with one active block for each sampled label. -/
def sample (demes : Fin n → Fin d) (hn : 2 ≤ n) : Tr (single n d) :=
  ⟨fun i => Sum.inr (demes i), by simpa [mem_single, lineages] using (by omega : ¬ n ≤ 1)⟩

/-- Unit time accrual for height, and one unit per active block for length. -/
inductive TreeReward | height | length
  deriving DecidableEq

def reward (i : TreeReward) (x : State n d) : ℝ :=
  match i with
  | .height => 1
  | .length => lineages x

theorem reward_nonneg (i : TreeReward) (x : State n d) : 0 ≤ reward i x := by
  cases i <;> simp [reward]

/-- The occupation formulas for two accumulated rewards from a fixed
point source in the transient island genealogy. -/
def HasTreeRewardMoments (R : RateChain (State n d)) (x : Tr (single n d))
    (i j : TreeReward) : Prop :=
    let A := single n d
    let U := occ R A
    let v := rew A (reward i)
    let w := rew A (reward j)
    (∫⁻ p, R.costBefore A (reward i) p ∂R.jumpHoldLaw x.1) = ENNReal.ofReal ((U *ᵥ v) x) ∧
    (∫⁻ p, R.costBefore A (reward i) p * R.costBefore A (reward j) p ∂R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x +
        (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x)

/-- Joint raw moments of height and length from every labelled sample
placement, using the stopped CTMC with actual exponential holding times. -/
theorem moments (hirr : MigIrreducible M)
    (hlocal : ∀ x a, 2 ≤ Fintype.card (LocalRoots x a) → 0 < (localChain x a).rate ⊥)
    (x : Tr (single n d)) (i j : TreeReward) :
    HasTreeRewardMoments (chain M localChain hM) x i j := by
  have ha := absorbing M localChain hM
  have hr := reaches_single M localChain hM hirr hlocal
  exact ⟨phaseType_first_moment ha hr (reward_nonneg i) x,
    phaseType_cross_moment ha hr (reward_nonneg i) (reward_nonneg j) x⟩

/-- The initial distribution chooses the transient labelled state. -/
def mixedLaw (R : RateChain (State n d)) (α : Tr (single n d) → ℝ≥0) :
    Measure ((ℕ → State n d) × (ℕ → ℝ)) :=
  Measure.sum fun x : Tr (single n d) => (α x : ℝ≥0∞) • R.jumpHoldLaw x.1

private theorem lintegral_mixedLaw (R : RateChain (State n d)) (α : Tr (single n d) → ℝ≥0)
    (f : ((ℕ → State n d) × (ℕ → ℝ)) → ℝ≥0∞) {v : Tr (single n d) → ℝ}
    (hv : ∀ x, 0 ≤ v x)
    (rows : ∀ x : Tr (single n d), ∫⁻ p, f p ∂R.jumpHoldLaw x.1 = ENNReal.ofReal (v x)) :
    ∫⁻ p, f p ∂mixedLaw R α = ENNReal.ofReal ((fun x => (α x : ℝ)) ⬝ᵥ v) := by
  rw [mixedLaw, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, rows, smul_eq_mul]
  unfold dotProduct
  rw [ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun i => (α i : ℝ) * v i)
    (fun i _ => mul_nonneg (α i).2 (hv i))]
  apply sum_congr rfl
  intro i _
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_mul (p := (α i : ℝ)) (q := v i) (α i).2).symm

/-- First and mixed second moments under an arbitrary initial distribution
on the transient labelled island states. -/
def HasMixedTreeRewardMoments (R : RateChain (State n d))
    (α : Tr (single n d) → ℝ≥0) (i j : TreeReward) : Prop :=
  let A := single n d
  let U := occ R A
  let v := rew A (reward i)
  let w := rew A (reward j)
  let a := fun x => (α x : ℝ)
  let law := mixedLaw R α
  IsProbabilityMeasure law ∧
  (∫⁻ p, R.costBefore A (reward i) p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
  (∫⁻ p, R.costBefore A (reward i) p * R.costBefore A (reward j) p ∂law) =
    ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) +
                    a ⬝ᵥ (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))))

theorem mixed_moments (hirr : MigIrreducible M)
    (hlocal : ∀ x a, 2 ≤ Fintype.card (LocalRoots x a) → 0 < (localChain x a).rate ⊥)
    (α : Tr (single n d) → ℝ≥0) (hα : ∑ x, α x = 1) (i j : TreeReward) :
    HasMixedTreeRewardMoments (chain M localChain hM) α i j := by
  let R := chain M localChain hM
  let A := single n d
  let U := occ R A
  let v := rew A (reward i)
  let w := rew A (reward j)
  have ha := absorbing M localChain hM
  have hr := reaches_single M localChain hM hirr hlocal
  have hn (v : Tr A → ℝ) (hv : ∀ x, 0 ≤ v x) (x : Tr A) : 0 ≤ (U *ᵥ v) x := by
    let r (s : State n d) : ℝ := if h : s ∈ A then 0 else v ⟨s,h⟩
    have hnn : ∀ s, 0 ≤ r s := by
      intro s
      dsimp [r]
      split_ifs
      · exact le_rfl
      · exact hv _
    have he : rew A r = v := by funext z; simp [rew, r, z.2]
    rw [← he, ← momentVec_one]
    exact momentVec_nonneg ha hr hnn 1 x
  have hi : ∀ x : Tr A, 0 ≤ v x := fun x => reward_nonneg i x.1
  have hj : ∀ x : Tr A, 0 ≤ w x := fun x => reward_nonneg j x.1
  have pos (v w : Tr A → ℝ) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) (x : Tr A) :
      0 ≤ (U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x := by
    apply hn _ _ x
    intro z
    rw [Matrix.mulVec_diagonal]
    exact mul_nonneg (hv z) (hn w hw z)
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp [mixedLaw, ← ENNReal.ofNNReal_finsetSum, hα]
  · exact lintegral_mixedLaw R α _ (hn v hi) fun x => (moments M localChain hM hirr hlocal x i j).1
  · let p := U *ᵥ (diagonal v *ᵥ (U *ᵥ w))
    let q := U *ᵥ (diagonal w *ᵥ (U *ᵥ v))
    have hx : ∀ x, 0 ≤ (p + q) x := fun x => add_nonneg (pos v w hi hj x) (pos w v hj hi x)
    simpa only [dotProduct_add] using lintegral_mixedLaw R α _ hx
      (fun x => (moments M localChain hM hirr hlocal x i j).2)

/-- Fixed two-deme reading: each extant block migrates to the other deme
at rate one. The diagonal is excluded by the migration event rule. -/
def twoDemeMigration (a b : Fin 2) : ℝ := if a = b then 0 else 1

theorem twoDemeMigration_nonneg (a b : Fin 2) (h : a ≠ b) :
    0 ≤ twoDemeMigration a b := by simp [twoDemeMigration, h]

theorem twoDemeMigration_irreducible : MigIrreducible twoDemeMigration := by
  intro a b
  by_cases h : a = b
  · subst b
    exact .refl
  · exact .single ⟨h, by simp [twoDemeMigration, h]⟩

/-- In the fixed two-deme Λ model, the transient row is selected by the
labelled placement of the initial sample. Both raw second moments and
the mixed moment are obtained by choosing the two rewards. -/
theorem lambda_two_deme_moments (Λ : Measure ℝ) (hfin : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : Λ (Set.Icc 0 1) ≠ 0) (demes : Fin n → Fin 2) (hn : 2 ≤ n) (i j : TreeReward) :
    HasTreeRewardMoments (chain twoDemeMigration (lambdaLocal fun _ => Λ) twoDemeMigration_nonneg)
      (sample demes hn) i j :=
  moments twoDemeMigration (lambdaLocal fun _ => Λ) twoDemeMigration_nonneg
    twoDemeMigration_irreducible (lambdaLocal_rate_pos _ (fun _ => hfin) (fun _ => hpos))
    (sample demes hn) i j

/-- In the fixed two-deme Ξ model, the full local partition jump enters
the stopped holding-time law even when more than one group merges. -/
theorem xi_two_deme_moments (Ξ : Measure ExchangeablePartition.RankedMass) [IsFiniteMeasure Ξ]
    (hpos : Ξ ≠ 0) (demes : Fin n → Fin 2) (hn : 2 ≤ n) (i j : TreeReward) :
    HasTreeRewardMoments (chain twoDemeMigration (xiLocal fun _ => Ξ) twoDemeMigration_nonneg)
      (sample demes hn) i j :=
  moments twoDemeMigration (xiLocal fun _ => Ξ) twoDemeMigration_nonneg
    twoDemeMigration_irreducible (xiLocal_rate_pos _ (fun _ => hpos))
    (sample demes hn) i j

/-- The Λ island reward formula with height in the first component. -/
theorem lambda_height_moments {Λ : Measure ℝ} (hfin : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : Λ (Set.Icc 0 1) ≠ 0) (α : Tr (single n 2) → ℝ≥0) (hα : ∑ x, α x = 1)
    (j : TreeReward) :
    HasMixedTreeRewardMoments
      (chain twoDemeMigration (lambdaLocal fun _ => Λ) twoDemeMigration_nonneg) α .height j :=
  mixed_moments twoDemeMigration (lambdaLocal fun _ => Λ) twoDemeMigration_nonneg
    twoDemeMigration_irreducible
    (lambdaLocal_rate_pos _ (fun _ => hfin) (fun _ => hpos)) α hα .height j

/-- The Λ island reward formula with total length in the first component. -/
theorem lambda_length_moments {Λ : Measure ℝ} (hfin : Λ (Set.Icc 0 1) ≠ ⊤)
    (hpos : Λ (Set.Icc 0 1) ≠ 0) (α : Tr (single n 2) → ℝ≥0) (hα : ∑ x, α x = 1)
    (j : TreeReward) :
    HasMixedTreeRewardMoments
      (chain twoDemeMigration (lambdaLocal fun _ => Λ) twoDemeMigration_nonneg) α .length j :=
  mixed_moments twoDemeMigration (lambdaLocal fun _ => Λ) twoDemeMigration_nonneg
    twoDemeMigration_irreducible
    (lambdaLocal_rate_pos _ (fun _ => hfin) (fun _ => hpos)) α hα .length j

/-- The Ξ island reward formula with height in the first component. -/
theorem xi_height_moments {Ξ : Measure ExchangeablePartition.RankedMass} [IsFiniteMeasure Ξ]
    (hpos : Ξ ≠ 0) (α : Tr (single n 2) → ℝ≥0) (hα : ∑ x, α x = 1) (j : TreeReward) :
    HasMixedTreeRewardMoments (chain twoDemeMigration (xiLocal fun _ => Ξ) twoDemeMigration_nonneg)
      α .height j :=
  mixed_moments twoDemeMigration (xiLocal fun _ => Ξ) twoDemeMigration_nonneg
    twoDemeMigration_irreducible (xiLocal_rate_pos _ (fun _ => hpos)) α hα .height j

/-- The Ξ island reward formula with total length in the first component. -/
theorem xi_length_moments {Ξ : Measure ExchangeablePartition.RankedMass} [IsFiniteMeasure Ξ]
    (hpos : Ξ ≠ 0) (α : Tr (single n 2) → ℝ≥0) (hα : ∑ x, α x = 1) (j : TreeReward) :
    HasMixedTreeRewardMoments (chain twoDemeMigration (xiLocal fun _ => Ξ) twoDemeMigration_nonneg)
      α .length j :=
  mixed_moments twoDemeMigration (xiLocal fun _ => Ξ) twoDemeMigration_nonneg
    twoDemeMigration_irreducible (xiLocal_rate_pos _ (fun _ => hpos)) α hα .length j

end Rhone.Coalescent.IslandMultipleMerger
