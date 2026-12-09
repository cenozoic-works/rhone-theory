/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.ParentPattern
public import Rhone.Coalescent.MohleSagitov.CanonicalProfile
public import Rhone.MarkovChain.TwoTypeAncestry.ExcursionLaw
public import Rhone.MarkovChain.TwoTypeAncestry.ParentCapture

/-! # A two-merger event in one excursion of the three-lineage chain -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory Rhone.Coalescent Rhone.Coalescent.MohleSagitov
  TwoTypeCapture TwoTypeLineageState
open Filter
open scoped ENNReal Topology

private theorem state_ext {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {x y : TwoTypeLineageState N α} (hcount : x.count = y.count)
    (hpart : x.partition = y.partition) (hhigh : x.highBlocks = y.highBlocks) : x = y := by
  obtain ⟨j, π, H, hH⟩ := x
  obtain ⟨k, σ, K, hK⟩ := y
  change j = k at hcount
  change π = σ at hpart
  change H = K at hhigh
  subst k
  subst σ
  subst K
  rfl

private theorem assignmentOutput_eq_of_relations {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (a z : {B // B ∈ x.partition.parts} → ParentId j)
    (heq : ∀ i k, a (blockOf x.partition i) = a (blockOf x.partition k) ↔
      z (blockOf x.partition i) = z (blockOf x.partition k))
    (hhigh : ∀ i, (a (blockOf x.partition i)).isRight = (z (blockOf x.partition i)).isRight) :
    assignmentOutput j x a = assignmentOutput j x z := by
  let y := assignmentOutput j x a
  let u := assignmentOutput j x z
  have hp : y.partition = u.partition := by
    unfold y u
    rw [assignmentOutput_partition, assignmentOutput_partition]
    apply finpartition_eq_of_mem_part_iff
    intro i k
    rw [mem_part_kerPartition, mem_part_kerPartition]
    exact heq i k
  refine state_ext (x := y) (y := u) rfl hp ?_
  ext B
  by_cases hB : B ∈ y.partition.parts
  · obtain ⟨i, _, hi⟩ := exists_blockOf_eq (⟨B, hB⟩ : {C // C ∈ y.partition.parts})
    have hi' := congrArg Subtype.val hi
    change y.partition.part i = B at hi'
    have hu : u.partition.part i = B := hp ▸ hi'
    conv_lhs => rw [← hi']
    conv_rhs => rw [← hu]
    exact (assignmentOutput_highBlock_iff j x a i).trans
      ((congrArg (· = true) (hhigh i)).to_iff.trans (assignmentOutput_highBlock_iff j x z i).symm)
  · have hy : B ∉ y.highBlocks := fun h => hB (y.2.2.property.1 h)
    have hu : B ∉ u.highBlocks := fun h => hB (hp.symm ▸ (u.2.2.property.1 h))
    exact ⟨fun h => (hy h).elim, fun h => (hu h).elim⟩

def founderThenTwo : ExcursionWord :=
  ⟨1, fun i => ⟨i.val + 1, Nat.succ_ne_zero _⟩⟩

theorem founderThenTwo_word_mass_pos {φ r : ℝ} (hφ : 0 < φ) (hr : 0 < r) :
    0 < (ExcursionWord.law ((twoTypePoissonProcess φ r hφ hr.le).pathLaw 1)).real
      {founderThenTwo} := by
  rw [measureReal_def, ExcursionWord.law_apply_singleton, ← measureReal_def,
    ExcursionWord.event, DiscreteProcess.pathLaw_real_cylinder]
  have h0 : founderThenTwo.trajectory 0 = 1 := rfl
  have h1 : founderThenTwo.trajectory 1 = 2 := rfl
  have h2 : founderThenTwo.trajectory 2 = 0 := rfl
  change 0 < (if (1 : ℕ) = founderThenTwo.trajectory 0 then (1 : ℝ) else 0) *
    ∏ i ∈ range 2, ((twoTypePoissonProcess φ r hφ hr.le).step (founderThenTwo.trajectory i)).real
      {founderThenTwo.trajectory (i + 1)}
  rw [prod_range_succ, prod_range_one, Nat.zero_add, h0, h1, h2,
    ite_eq_left rfl, one_mul]
  rw [twoTypePoissonProcess_step_real, twoTypePoissonProcess_step_real]
  positivity

section Three
variable {N : ℕ} (h3 : 3 ≤ N)

local notation "Part3" => Finpartition (univ : Finset (Fin 3))
local notation "State3" => TwoTypeLineageState N (Fin 3)

def twoHighCount : Fin (N + 1) := ⟨2, by omega⟩
def founderCount : Fin (N + 1) := ⟨1, by omega⟩

def highZero (j : Fin (N + 1)) (h : 0 < j.val) : ParentId j := Sum.inr ⟨0, h⟩
def lowZero (j : Fin (N + 1)) (h : j.val < N) : ParentId j :=
  Sum.inl ⟨0, Nat.sub_pos_of_lt h⟩

abbrev initialThree : State3 := quiet (⊥ : Part3)

theorem twoHighCount_pos : 0 < (twoHighCount h3).val := by change 0 < 2; omega
theorem twoHighCount_lt : (twoHighCount h3).val < N := by
  change 2 < N
  omega

noncomputable def midDraw (B : {B // B ∈ (initialThree (N := N)).partition.parts}) :
    ParentId (twoHighCount h3) := if 2 ∈ B.val then lowZero _ (twoHighCount_lt h3)
      else highZero _ (twoHighCount_pos h3)

noncomputable def midThree : State3 := assignmentOutput (twoHighCount h3) initialThree (midDraw h3)

private theorem two_mem_initial_block_iff (i : Fin 3) :
    (2 : Fin 3) ∈ (blockOf (initialThree (N := N)).partition i).val ↔ i = 2 := by
  change (2 : Fin 3) ∈ (⊥ : Part3).part i ↔ i = 2
  rw [part_bot]
  exact ⟨fun h => (mem_singleton.1 h).symm, fun h => mem_singleton.2 h.symm⟩

private theorem midDraw_at (i : Fin 3) :
    midDraw h3 (blockOf (initialThree (N := N)).partition i) =
      if i = 2 then lowZero _ (twoHighCount_lt h3) else highZero _ (twoHighCount_pos h3) := by
  simp only [midDraw, two_mem_initial_block_iff]

private theorem midThree_block_eq (i k : Fin 3) :
    blockOf (midThree h3).partition i = blockOf (midThree h3).partition k ↔ (i = 2 ↔ k = 2) := by
  have hk : k ∈ (midThree h3).partition.part i ↔
      blockOf (midThree h3).partition i = blockOf (midThree h3).partition k := by
    rw [mem_part_iff_part_eq]
    exact ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
  rw [← hk, midThree, assignmentOutput_partition, mem_part_kerPartition, midDraw_at, midDraw_at]
  by_cases hi : i = 2 <;> by_cases hh : k = 2 <;> simp [hi, hh, lowZero, highZero]

private theorem midThree_high_iff (i : Fin 3) :
    (blockOf (midThree h3).partition i).val ∈ (midThree h3).highBlocks ↔ i ≠ 2 := by
  change (midThree h3).partition.part i ∈ (midThree h3).highBlocks ↔ _
  rw [midThree, assignmentOutput_highBlock_iff, midDraw_at]
  by_cases hi : i = 2 <;> simp [hi, lowZero, highZero]

private noncomputable def midThreeBlockEquiv :
    Fin 2 ≃ {B // B ∈ (midThree h3).partition.parts} := by
  let m := (midThree h3).partition
  let f (i : Fin 2) := if i = 0 then blockOf m 0 else blockOf m 2
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i k h
    fin_cases i <;> fin_cases k <;>
      simp [f, m, midThree_block_eq] at h ⊢
  · intro B
    obtain ⟨i, _, hi⟩ := exists_blockOf_eq B
    by_cases h : i = 2
    · exact ⟨1, by simpa [f, h] using hi⟩
    · refine ⟨0, ?_⟩
      rw [← hi]
      simp [f, m, midThree_block_eq, h]

noncomputable def endThree : State3 := assignmentOutput (founderCount h3) (midThree h3)
  (fun _ => highZero _ (by change 0 < 1; omega))

theorem midThree_partition_ne_initial : (midThree h3).partition ≠
    (initialThree (N := N)).partition := by
  intro h
  have hb : blockOf (midThree h3).partition (0 : Fin 3) = blockOf (midThree h3).partition 1 :=
    (midThree_block_eq h3 _ _).2 (by decide)
  rw [h] at hb
  exact (by decide : (0 : Fin 3) ≠ 1) ((discreteBlockEquiv (Fin 3)).injective hb)

theorem endThree_partition_ne_mid : (endThree h3).partition ≠ (midThree h3).partition := by
  intro h
  have hmem : (2 : Fin 3) ∈ (endThree h3).partition.part 0 := by
    rw [endThree, assignmentOutput_partition, mem_part_kerPartition]
  rw [h, mem_part_iff_part_eq] at hmem
  have hb : blockOf (midThree h3).partition (0 : Fin 3) = blockOf (midThree h3).partition 2 :=
    Subtype.ext hmem.symm
  exact (by decide : ¬ (((0 : Fin 3) = 2) ↔ (2 : Fin 3) = 2)) ((midThree_block_eq h3 _ _).1 hb)

variable (w ρ ε : ℝ) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

include h3 in
theorem midThree_conditionalRow_lower :
    (highParentGivenLow N w ρ ε 2 / 2) ^ 2 * (1 - highParentGivenLow N w ρ ε 2) ≤
      (conditionalRow (by omega) w ρ ε hw hρ hε (twoHighCount h3) initialThree).real
        {midThree h3} := by
  classical
  let j := twoHighCount h3
  have hj₀ : 0 < j.val := twoHighCount_pos h3
  have hjN : j.val < N := twoHighCount_lt h3
  have hN : 0 < N := by omega
  let x : State3 := initialThree
  let U (B : {B // B ∈ x.partition.parts}) : Set (ParentId j) :=
    if (2 : Fin 3) ∈ B.val then {a | a.isRight = false} else {highZero j hj₀}
  have hforce (a : {B // B ∈ x.partition.parts} → ParentId j) (ha : ∀ B, a B ∈ U B) :
      assignmentOutput j x a = midThree h3 := by
    have hlo (i : Fin 3) (hi : i = 2) : (a (blockOf x.partition i)).isRight = false := by
      have he := ha (blockOf x.partition i)
      have hm : (2 : Fin 3) ∈ (blockOf x.partition i).val :=
        (two_mem_initial_block_iff i).2 hi
      simpa only [U, ite_eq_left hm, Set.mem_ofPred_eq] using he
    have hhi (i : Fin 3) (hi : i ≠ 2) : a (blockOf x.partition i) = highZero j hj₀ := by
      have he := ha (blockOf x.partition i)
      have hm : (2 : Fin 3) ∉ (blockOf x.partition i).val :=
        fun hm => hi ((two_mem_initial_block_iff i).1 hm)
      simpa only [U, ite_eq_right hm, Set.mem_singleton_iff] using he
    change assignmentOutput j x a = assignmentOutput j x (midDraw h3)
    apply assignmentOutput_eq_of_relations
    · intro i k
      rw [midDraw_at, midDraw_at]
      by_cases hi : i = 2
      · by_cases hk : k = 2
        · simp [hi, hk]
        · rw [ite_eq_left hi, ite_eq_right hk, hhi k hk]
          have hn : a (blockOf x.partition i) ≠ highZero j hj₀ := by
            intro h
            have hz := congrArg Sum.isRight h
            rw [hlo i hi] at hz
            exact Bool.false_ne_true hz
          exact ⟨fun h => (hn h).elim, fun h => (Sum.inl_ne_inr h).elim⟩
      · by_cases hk : k = 2
        · rw [ite_eq_right hi, ite_eq_left hk, hhi i hi]
          have hn : highZero j hj₀ ≠ a (blockOf x.partition k) := by
            intro h
            have hz := congrArg Sum.isRight h
            rw [hlo k hk] at hz
            exact Bool.false_ne_true hz.symm
          exact ⟨fun h => (hn h).elim, fun h => (Sum.inr_ne_inl h).elim⟩
        · rw [ite_eq_right hi, ite_eq_right hk, hhi i hi, hhi k hk]
    · intro i
      rw [midDraw_at]
      by_cases hi : i = 2
      · rw [ite_eq_left hi, hlo i hi]
        rfl
      · rw [ite_eq_right hi, hhi i hi]
  have hprob := conditionalRow_real_ge_parentPattern hN w ρ ε hw hρ hε j x (midThree h3) U hforce
  have hx (B : {B // B ∈ x.partition.parts}) : decide (B.val ∈ x.highBlocks) = false := by
    change decide (B.val ∈ (∅ : Finset (Finset (Fin 3)))) = false
    simp
  simp_rw [hx] at hprob
  have hrow (i : Fin 3) :
      (blockParentMeasure hN j w ρ ε hw hρ hε false).real
        (U (discreteBlockEquiv (Fin 3) i)) =
      if i = 2 then 1 - highParentGivenLow N w ρ ε 2 else highParentGivenLow N w ρ ε 2 / 2 := by
    unfold U
    rw [discreteBlockEquiv_apply]
    change (blockParentMeasure hN j w ρ ε hw hρ hε false).real
      (if (2 : Fin 3) ∈ (blockOf (initialThree (N := N)).partition i).val
        then {a | a.isRight = false} else {highZero j hj₀}) = _
    by_cases hi : i = 2
    · have hm := (two_mem_initial_block_iff (N := N) i).2 hi
      rw [ite_eq_left hm, ite_eq_left hi, blockParentMeasure_low_class hN w ρ ε hw hρ hε j hj₀ hjN]
      rfl
    · have hm : (2 : Fin 3) ∉ (blockOf (initialThree (N := N)).partition i).val :=
        fun hm => hi ((two_mem_initial_block_iff i).1 hm)
      rw [ite_eq_right hm, ite_eq_right hi]
      unfold highZero
      rw [blockParentMeasure_high_singleton hN w ρ ε hw hρ hε j hj₀ hjN]
      rfl
  have he := Equiv.prod_comp (discreteBlockEquiv (Fin 3))
    (fun B => (blockParentMeasure hN j w ρ ε hw hρ hε false).real (U B))
  have hprob' := he.le.trans hprob
  simp_rw [hrow] at hprob'
  rw [Fin.prod_univ_three] at hprob'
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  rwa [ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl, ← pow_two] at hprob'

include h3 in
theorem endThree_conditionalRow_lower :
    highParentGivenHigh N w ρ ε 1 * highParentGivenLow N w ρ ε 1 ≤
      (conditionalRow (by omega) w ρ ε hw hρ hε (founderCount h3) (midThree h3)).real
        {endThree h3} := by
  classical
  let j := founderCount h3
  have hj₀ : 0 < j.val := by change 0 < 1; omega
  have hjN : j.val < N := by change 1 < N; omega
  have hN : 0 < N := by omega
  let x := midThree h3
  let U (_ : {B // B ∈ x.partition.parts}) : Set (ParentId j) := {highZero j hj₀}
  have hforce (a : {B // B ∈ x.partition.parts} → ParentId j) (ha : ∀ B, a B ∈ U B) :
      assignmentOutput j x a = endThree h3 := by
    congr 1
    funext B
    exact Set.mem_singleton_iff.1 (ha B)
  have hprob := conditionalRow_real_ge_parentPattern hN w ρ ε hw hρ hε j x (endThree h3) U hforce
  have hrow (i : Fin 2) :
      (blockParentMeasure hN j w ρ ε hw hρ hε
        (decide ((midThreeBlockEquiv h3 i).val ∈ x.highBlocks))).real
        (U (midThreeBlockEquiv h3 i)) =
      if i = 0 then highParentGivenHigh N w ρ ε 1 else highParentGivenLow N w ρ ε 1 := by
    unfold U highZero
    rw [blockParentMeasure_high_singleton hN w ρ ε hw hρ hε j hj₀ hjN]
    have hidx : midThreeBlockEquiv h3 i =
        if i = 0 then blockOf x.partition 0 else blockOf x.partition 2 := rfl
    have hval : (j.val : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
    rw [hidx, hval, div_one]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      have ht := (midThree_high_iff h3 (0 : Fin 3)).2 (by decide)
      rw [decide_eq_true ht]
      rfl
    · simp only [ite_eq_right hi]
      have ht : (blockOf x.partition 2).val ∉ x.highBlocks := by
        intro h
        exact ((midThree_high_iff h3 2).1 h) rfl
      rw [decide_eq_false ht]
      rfl
  rw [← Equiv.prod_comp (midThreeBlockEquiv h3)] at hprob
  simp_rw [hrow] at hprob
  rw [Fin.prod_univ_two] at hprob
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  rwa [ite_eq_left rfl, ite_eq_right h1] at hprob

theorem endThree_quietRow_mass :
    (conditionalRow (by omega) w ρ ε hw hρ hε 0 (endThree h3)).real
      {quiet (endThree h3).partition} = 1 := by
  let x := endThree h3
  let hN : 0 < N := by omega
  unfold conditionalRow
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hb (B C : {B // B ∈ x.partition.parts}) : B = C := by
    obtain ⟨i, _, hi⟩ := exists_blockOf_eq B
    obtain ⟨k, _, hk⟩ := exists_blockOf_eq C
    rw [← hi, ← hk]
    have hm : k ∈ x.partition.part i := by
      change k ∈ (endThree h3).partition.part i
      rw [endThree, assignmentOutput_partition, mem_part_kerPartition]
    exact Subtype.ext ((mem_part_iff_part_eq.1 hm).symm)
  have he : assignmentOutput 0 x ⁻¹' ({quiet x.partition} : Set State3) = Set.univ := by
    ext a
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    change assignmentOutput 0 x a = quiet x.partition
    rw [eq_quiet_of_count_eq_zero (assignmentOutput 0 x a) rfl]
    congr 1
    rw [assignmentOutput_partition]
    exact kerPartition_blockOf_of_injective a (fun B C _ => hb B C)
  rw [he, probReal_univ]

noncomputable def threeLineageMark : ℕ → State3
  | 0 => initialThree
  | 1 => midThree h3
  | 2 => endThree h3
  | _ => quiet (endThree h3).partition

noncomputable def threeLineageMarkFactor (N : ℕ) (w ρ ε : ℝ) : ℝ :=
  (highParentGivenLow N w ρ ε 2 / 2) ^ 2 * (1 - highParentGivenLow N w ρ ε 2) *
    (highParentGivenHigh N w ρ ε 1 * highParentGivenLow N w ρ ε 1)

include h3 hw hρ hε in
theorem threeLineageMarkFactor_nonneg :
    0 ≤ threeLineageMarkFactor N w ρ ε := by
  obtain ⟨hL₀, hL₁⟩ := highParentGivenLow_mem_unitInterval (by omega : 2 ≤ N) hw hρ hε
  obtain ⟨hS₀, _⟩ := highParentGivenLow_mem_unitInterval (by omega : 1 ≤ N) hw hρ hε
  obtain ⟨hH₀, _⟩ := highParentGivenHigh_mem_unitInterval (by omega : 1 ≤ N) hw hρ hε
  unfold threeLineageMarkFactor
  positivity

include h3 in
theorem threeLineageMark_cylinder_lower (C : FinChain (Fin (N + 1))) :
    (C.P 0 (twoHighCount h3) * C.P (twoHighCount h3) (founderCount h3) *
        C.P (founderCount h3) 0) * threeLineageMarkFactor N w ρ ε ≤
      ((chain (α := Fin 3) (by omega) w ρ ε hw hρ hε C).pathLaw
        initialThree).real {ω | ∀ i ≤ 3, ω i = threeLineageMark h3 i} := by
  let hN : 0 < N := by omega
  let A := chain (α := Fin 3) hN w ρ ε hw hρ hε C
  change _ ≤ (A.pathLaw initialThree).real _
  rw [A.pathLaw_real_cylinder]
  have h₀ : (initialThree : State3) = threeLineageMark h3 0 := rfl
  rw [ite_eq_left h₀]
  simp only [prod_range_succ, prod_range_zero, Nat.zero_add, one_mul]
  let x₁ := midThree h3
  let x₂ := endThree h3
  let L := (conditionalRow hN w ρ ε hw hρ hε (twoHighCount h3) initialThree).real {x₁}
  let H := (conditionalRow hN w ρ ε hw hρ hε (founderCount h3) x₁).real {x₂}
  let Q := (conditionalRow hN w ρ ε hw hρ hε 0 x₂).real {quiet x₂.partition}
  let c₁ := C.P 0 (twoHighCount h3)
  let c₂ := C.P (twoHighCount h3) (founderCount h3)
  let c₃ := C.P (founderCount h3) 0
  change c₁ * c₂ * c₃ * threeLineageMarkFactor N w ρ ε ≤
    (c₁ * L) * (c₂ * H) * (c₃ * Q)
  rw [show Q = 1 from endThree_quietRow_mass h3 w ρ ε hw hρ hε]
  have he : (c₁ * L) * (c₂ * H) * (c₃ * 1) = (c₁ * c₂ * c₃) * (L * H) := by ring
  rw [he]
  have hn : 0 ≤ c₁ * c₂ * c₃ :=
    mul_nonneg (mul_nonneg (C.nonneg _ _) (C.nonneg _ _)) (C.nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ hn
  obtain ⟨hS₀, _⟩ := highParentGivenLow_mem_unitInterval (by omega : 1 ≤ N) hw hρ hε
  obtain ⟨hH₀, _⟩ := highParentGivenHigh_mem_unitInterval (by omega : 1 ≤ N) hw hρ hε
  unfold threeLineageMarkFactor
  exact mul_le_mul (midThree_conditionalRow_lower h3 w ρ ε hw hρ hε)
    (endThree_conditionalRow_lower h3 w ρ ε hw hρ hε) (mul_nonneg hH₀ hS₀) measureReal_nonneg

end Three

theorem tendsto_threeLineageMarkFactor_positive (w ρ ε : ℕ → ℝ)
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 < r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    ∃ q > 0, Tendsto (fun N => threeLineageMarkFactor N (w N) (ρ N) (ε N)) atTop (𝓝 q) := by
  let a := (2 : ℝ) * φ / (1 + 2 * φ)
  let b := φ / (1 + φ)
  let q := (a / 2) ^ 2 * (1 - a) * (1 * b)
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have ha₁ : a < 1 := (div_lt_one (by positivity : 0 < 1 + 2 * φ)).2 (by linarith)
  have hq : 0 < q := mul_pos (mul_pos (pow_pos (by positivity) _) (sub_pos.2 ha₁))
    (mul_pos zero_lt_one hb₀)
  refine ⟨q, hq, ?_⟩
  have ha := tendsto_highParentGivenLow hφ hwlim hρlim hc 2
  have hb := tendsto_highParentGivenLow hφ hwlim hρlim hc 1
  have hH := tendsto_highParentGivenHigh hφ hr hwlim hρlim hc (j := 1) (by decide)
  have hc' : Tendsto (fun N => highParentGivenLow N (w N) (ρ N) (ε N) 2) atTop (𝓝 a) := by
    simpa [a] using ha
  have hd : Tendsto (fun N => highParentGivenLow N (w N) (ρ N) (ε N) 1) atTop (𝓝 b) := by
    simpa [b] using hb
  unfold q threeLineageMarkFactor
  exact ((hc'.div_const 2).pow 2 |>.mul (tendsto_const_nhds.sub hc')).mul (hH.mul hd)

end Rhone.MarkovChain.TwoTypeAugmented
