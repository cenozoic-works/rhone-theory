/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.CanningsAncestral
public import Rhone.MarkovChain.TwoTypeAncestry.ConditionalParentAssignment
public import Rhone.MarkovChain.TwoTypeAncestry.FixedWordMerger
public import Rhone.MarkovChain.Lumping

/-! # Finite backward candidate on counts, partitions, and typed lineages -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

def TwoTypeLineageState (N : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :=
  Σ j : Fin (N + 1), Σ π : Finpartition (univ : Finset α),
    {H : Finset (Finset α) // H ⊆ π.parts ∧ (j = 0 → H = ∅)}

namespace TwoTypeLineageState

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

noncomputable instance : Fintype (TwoTypeLineageState N α) := by
  classical
  unfold TwoTypeLineageState
  infer_instance

noncomputable instance : DecidableEq (TwoTypeLineageState N α) := Classical.decEq _
instance : MeasurableSpace (TwoTypeLineageState N α) := ⊤
instance : DiscreteMeasurableSpace (TwoTypeLineageState N α) := ⟨fun _ => trivial⟩

def count (x : TwoTypeLineageState N α) : Fin (N + 1) := x.1
def partition (x : TwoTypeLineageState N α) : Finpartition (univ : Finset α) := x.2.1
def highBlocks (x : TwoTypeLineageState N α) : Finset (Finset α) := x.2.2.val

def quiet (π : Finpartition (univ : Finset α)) : TwoTypeLineageState N α :=
  ⟨0, π, ⟨∅, empty_subset _, fun _ => rfl⟩⟩

@[simp] theorem quiet_count (π : Finpartition (univ : Finset α)) :
    (quiet (N := N) π).count = 0 := rfl

@[simp] theorem quiet_partition (π : Finpartition (univ : Finset α)) :
    (quiet (N := N) π).partition = π := rfl

theorem eq_quiet_of_count_eq_zero (x : TwoTypeLineageState N α) (hx : x.count = 0) :
    x = quiet x.partition := by
  obtain ⟨j, π, H, hH⟩ := x
  change j = 0 at hx
  subst j
  have he : H = ∅ := hH.2 rfl
  subst H
  rfl

def quietEquiv :
    {x : TwoTypeLineageState N α // x.count = 0} ≃ Finpartition (univ : Finset α) where
  toFun x := x.val.partition
  invFun π := ⟨quiet π, rfl⟩
  left_inv x := Subtype.ext (eq_quiet_of_count_eq_zero x.val x.property).symm
  right_inv _ := rfl

end TwoTypeLineageState

namespace TwoTypeAugmented

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

abbrev ParentId (j : Fin (N + 1)) := Fin (N - j.val) ⊕ Fin j.val

instance (j : Fin (N + 1)) : MeasurableSingletonClass (ParentId j) := by
  constructor
  intro a
  rcases a with a | a
  · rw [measurableSet_sum_iff]
    constructor
    · convert measurableSet_singleton a using 1
      ext z
      simp
    · convert MeasurableSet.empty using 1
      ext z
      simp
  · rw [measurableSet_sum_iff]
    constructor
    · convert MeasurableSet.empty using 1
      ext z
      simp
    · convert measurableSet_singleton a using 1
      ext z
      simp

noncomputable def posteriorHigh {w ρ ε : ℝ} (j : Fin (N + 1)) (hw : 0 ≤ w)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    unitInterval :=
  if b then ⟨highParentGivenHigh N w ρ ε j,
    highParentGivenHigh_mem_unitInterval (Nat.lt_succ_iff.mp j.isLt) hw hρ hε⟩
  else ⟨highParentGivenLow N w ρ ε j,
    highParentGivenLow_mem_unitInterval (Nat.lt_succ_iff.mp j.isLt) hw hρ hε⟩

noncomputable def blockParentMeasure (hN : 0 < N) (j : Fin (N + 1)) (w ρ ε : ℝ)
    (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) : Measure (ParentId j) :=
  if h0 : j.val = 0 then lowParentIdentity (h := j.val) (by simpa [h0] using hN)
  else if h1 : j.val = N then highParentIdentity (l := N - j.val) (by simpa only [h1] using hN)
  else
    let p := (posteriorHigh j hw hρ hε b : ℝ)
    ENNReal.ofReal p • highParentIdentity (l := N - j.val) (Nat.pos_of_ne_zero h0) +
      ENNReal.ofReal (1 - p) • lowParentIdentity (h := j.val)
        (Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) h1))

theorem blockParentMeasure_probability (hN : 0 < N) (j : Fin (N + 1)) (w ρ ε : ℝ)
    (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    IsProbabilityMeasure (blockParentMeasure hN j w ρ ε hw hρ hε b) := by
  have hLow (k l : ℕ) (hk : 0 < k) :
      IsProbabilityMeasure (lowParentIdentity (l := k) (h := l) hk) := by
    unfold lowParentIdentity
    infer_instance
  have hHigh (k l : ℕ) (hl : 0 < l) :
      IsProbabilityMeasure (highParentIdentity (l := k) (h := l) hl) := by
    unfold highParentIdentity
    infer_instance
  unfold blockParentMeasure
  split_ifs with h0 h1
  · exact hLow _ _ _
  · exact hHigh _ _ _
  · let p := posteriorHigh j hw hρ hε b
    have p₀ : 0 ≤ (p : ℝ) := p.property.1
    have p₁ : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.property.2
    have hjlt : j.val < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) h1
    have := hLow (N - j.val) j.val (Nat.sub_pos_of_lt hjlt)
    have := hHigh (N - j.val) j.val (Nat.pos_of_ne_zero h0)
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    change ENNReal.ofReal (p : ℝ) + ENNReal.ofReal (1 - (p : ℝ)) = 1
    have he : (p : ℝ) + (1 - (p : ℝ)) = 1 := by ring
    rw [← ENNReal.ofReal_add p₀ p₁, he, ENNReal.ofReal_one]

variable (hN : 0 < N) (w ρ ε : ℝ)
  (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

noncomputable def parentAssignments (j : Fin (N + 1)) (x : TwoTypeLineageState N α) :
    Measure ({B // B ∈ x.partition.parts} → ParentId j) :=
  Measure.pi (fun B => blockParentMeasure hN j w ρ ε hw hρ hε (decide (B.val ∈ x.highBlocks)))

instance (j : Fin (N + 1)) (x : TwoTypeLineageState N α) :
    IsProbabilityMeasure (parentAssignments hN w ρ ε hw hρ hε j x) := by
  let _ (B : {B // B ∈ x.partition.parts}) :=
    blockParentMeasure_probability hN j w ρ ε hw hρ hε (decide (B.val ∈ x.highBlocks))
  unfold parentAssignments
  infer_instance

theorem parentAssignments_eq_conditional_interior (j : Fin (N + 1))
    (hj₀ : 0 < j.val) (hjN : j.val < N) (x : TwoTypeLineageState N α)
    (hobs : ∀ B : {B // B ∈ x.partition.parts},
      0 < if B.val ∈ x.highBlocks then highChildProb N w ρ ε j
        else 1 - highChildProb N w ρ ε j) :
    let a : unitInterval := ⟨highParentFraction N w j,
      highParentFraction_mem_Icc hjN.le hw⟩
    let μ := twoTypeParentChildPair (Nat.sub_pos_of_lt hjN) hj₀ a ⟨ρ, hρ⟩ ⟨ε, hε⟩
    (cond (Measure.pi (fun _ : {B // B ∈ x.partition.parts} => μ))
      {z | ∀ B, (z B).2 = decide (B.val ∈ x.highBlocks)}).map (fun z B => (z B).1) =
      parentAssignments hN w ρ ε hw hρ hε j x := by
  dsimp
  let c (B : {B // B ∈ x.partition.parts}) := decide (B.val ∈ x.highBlocks)
  have hpos : ∀ B, 0 < if c B then highChildProb N w ρ ε j
      else 1 - highChildProb N w ρ ε j := by
    intro B
    simpa [c] using hobs B
  have ht := conditional_twoType_modelParentAssignment hj₀ hjN hw
    (⟨ρ, hρ⟩ : unitInterval) (⟨ε, hε⟩ : unitInterval) c hpos
  dsimp at ht
  rw [ht]
  unfold parentAssignments
  congr 1
  funext B
  simp only [blockParentMeasure, dite_eq_right hj₀.ne', dite_eq_right hjN.ne]
  by_cases hb : B.val ∈ x.highBlocks
  · simp [posteriorHigh, c, hb]
  · simp [posteriorHigh, c, hb]

noncomputable def assignmentOutput (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (a : {B // B ∈ x.partition.parts} → ParentId j) : TwoTypeLineageState N α := by
  classical
  let g (i : α) := a (Rhone.Coalescent.blockOf x.partition i)
  let σ := Rhone.Coalescent.kerPartition g
  let H := if j = 0 then ∅ else σ.parts.filter fun C => ∃ i ∈ C, (g i).isRight = true
  refine ⟨j, σ, ⟨H, ?_, ?_⟩⟩
  · by_cases h0 : j = 0 <;> simp [H, h0, filter_subset]
  · intro h0
    simp [H, h0]

@[simp] theorem assignmentOutput_count (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (a : {B // B ∈ x.partition.parts} → ParentId j) : (assignmentOutput j x a).count = j := rfl

theorem assignmentOutput_partition (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (a : {B // B ∈ x.partition.parts} → ParentId j) :
    (assignmentOutput j x a).partition =
      Rhone.Coalescent.kerPartition (fun i => a (Rhone.Coalescent.blockOf x.partition i)) := rfl

theorem assignmentOutput_highBlock_iff (j : Fin (N + 1)) (x : TwoTypeLineageState N α)
    (a : {B // B ∈ x.partition.parts} → ParentId j) (i : α) :
    (assignmentOutput j x a).partition.part i ∈ (assignmentOutput j x a).highBlocks ↔
      (a (Rhone.Coalescent.blockOf x.partition i)).isRight = true := by
  classical
  let g (i : α) := a (Rhone.Coalescent.blockOf x.partition i)
  let σ := Rhone.Coalescent.kerPartition g
  change σ.part i ∈ (if j = 0 then ∅ else σ.parts.filter fun C => ∃ k ∈ C, (g k).isRight = true) ↔
    (g i).isRight = true
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    constructor
    · simp
    · intro h
      cases he : g i with
      | inl z => simp [he] at h
      | inr z =>
        have hz : j.val = 0 := congrArg Fin.val hj
        exact Fin.elim0 (Fin.cast hz z)
  · rw [ite_eq_right hj, mem_filter]
    constructor
    · rintro ⟨_, k, hk, hkg⟩
      have he : g i = g k := (Rhone.Coalescent.mem_part_kerPartition g).1 hk
      rwa [he]
    · intro hg
      exact ⟨σ.part_mem.2 (mem_univ i), i, σ.mem_part (mem_univ i), hg⟩

noncomputable def conditionalRow (j : Fin (N + 1)) (x : TwoTypeLineageState N α) :
    Measure (TwoTypeLineageState N α) :=
  (parentAssignments hN w ρ ε hw hρ hε j x).map (assignmentOutput j x)

instance (j : Fin (N + 1)) (x : TwoTypeLineageState N α) :
    IsProbabilityMeasure (conditionalRow hN w ρ ε hw hρ hε j x) := by
  unfold conditionalRow
  infer_instance

theorem conditionalRow_count_fibre (j : Fin (N + 1)) (x : TwoTypeLineageState N α) :
    (conditionalRow hN w ρ ε hw hρ hε j x).real {y | y.count = j} = 1 := by
  unfold conditionalRow
  rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have he : (assignmentOutput j x) ⁻¹' {y | TwoTypeLineageState.count y = j} = Set.univ := by
    ext a
    simp
  rw [he, probReal_univ]

noncomputable def chain (C : FinChain (Fin (N + 1))) : FinChain (TwoTypeLineageState N α) where
  P x y := C.P x.count y.count * (conditionalRow hN w ρ ε hw hρ hε y.count x).real {y}
  nonneg x y := mul_nonneg (C.nonneg _ _) measureReal_nonneg
  row_sum x := by
    classical
    rw [← Finset.sum_fiberwise univ TwoTypeLineageState.count]
    calc
      _ = ∑ j : Fin (N + 1), C.P x.count j := by
        apply sum_congr rfl
        intro j _
        have hI : ((univ.filter fun y : TwoTypeLineageState N α => y.count = j) : Set _) =
            Set.ofPred (fun y : TwoTypeLineageState N α => y.count = j) := by ext y; simp
        have hterm (y : TwoTypeLineageState N α) (hy :
            y ∈ univ.filter fun y : TwoTypeLineageState N α => y.count = j) :
            C.P x.count y.count * (conditionalRow hN w ρ ε hw hρ hε y.count x).real {y} =
            C.P x.count j * (conditionalRow hN w ρ ε hw hρ hε j x).real {y} := by
          rw [(mem_filter.1 hy).2]
        rw [sum_congr rfl hterm, ← mul_sum, sum_measureReal_singleton, hI,
          conditionalRow_count_fibre, mul_one]
      _ = 1 := C.row_sum _

theorem chain_lumps_count (C : FinChain (Fin (N + 1))) :
    (chain (α := α) hN w ρ ε hw hρ hε C).Lumps TwoTypeLineageState.count C := by
  intro x j
  have hI : ((univ.filter fun y : TwoTypeLineageState N α => y.count = j) : Set _) =
      Set.ofPred (fun y : TwoTypeLineageState N α => y.count = j) := by ext y; simp
  have hterm (y : TwoTypeLineageState N α) (hy :
      y ∈ univ.filter fun y : TwoTypeLineageState N α => y.count = j) :
      (chain hN w ρ ε hw hρ hε C).P x y =
        C.P x.count j * (conditionalRow hN w ρ ε hw hρ hε j x).real {y} := by
    simp only [chain, (mem_filter.1 hy).2]
  rw [sum_congr rfl hterm, ← mul_sum, sum_measureReal_singleton, hI,
    conditionalRow_count_fibre, mul_one]

end TwoTypeAugmented

namespace TwoTypeAugmented

section AllSizes

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

noncomputable def stayChain : FinChain (TwoTypeLineageState N α) where
  P := 1
  nonneg x y := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  row_sum x := by simp [Matrix.one_apply]

noncomputable def chainForAll (C : FinChain (Fin (N + 1))) :
    FinChain (TwoTypeLineageState N α) :=
  if hN : 0 < N then chain hN w ρ ε hw hρ hε C else stayChain

theorem chainForAll_lumps_count (C : FinChain (Fin (N + 1))) :
    (chainForAll (α := α) w ρ ε hw hρ hε C).Lumps TwoTypeLineageState.count C := by
  by_cases hN : 0 < N
  · rw [chainForAll, dite_eq_left hN]
    exact chain_lumps_count hN w ρ ε hw hρ hε C
  have hz : N = 0 := Nat.eq_zero_of_not_pos hN
  subst N
  intro x j
  have hz' (k : Fin (0 + 1)) : k = 0 := by
    apply Fin.ext
    have hlt := k.isLt
    change k.val = 0
    omega
  have hcounts (y : TwoTypeLineageState 0 α) : y.count = j :=
    (hz' y.count).trans (hz' j).symm
  have hrow : C.P j j = 1 := by
    have ht := C.row_sum j
    rw [Fin.sum_univ_one] at ht
    rw [hz' j]
    simpa only [hz' j] using ht
  simp [chainForAll, stayChain, Matrix.one_apply, hcounts, hrow]

end AllSizes

end TwoTypeAugmented

end Rhone.MarkovChain
