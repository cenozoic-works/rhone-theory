/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Quiet
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordState
public import Rhone.Coalescent.TwoTypeAncestry.QuietKingman

/-! # The final quiet step of an excursion rarely changes the partition -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Rhone.MarkovChain TwoTypeAugmented TwoTypeLineageState
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

variable {N : ℕ} (hN : 0 < N) (w ρ ε : ℝ) (hw : 0 ≤ w)
  (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)

theorem conditionalRow_zero_eq_quiet (x : TwoTypeLineageState N α) :
    conditionalRow hN w ρ ε hw hρ hε 0 x =
      conditionalRow hN w ρ ε hw hρ hε 0 (quiet x.partition) := by
  let I := {B // B ∈ x.partition.parts}
  let F (f : I → Fin N) (b : I) : ParentId (0 : Fin (N + 1)) := Sum.inl (f b)
  let μ := Measure.pi (fun _ : I => TwoTypeCapture.uniformParent N hN)
  let y : TwoTypeLineageState N α := quiet x.partition
  have he : assignmentOutput 0 x ∘ F = assignmentOutput 0 y ∘ F := by
    funext f
    exact assignmentOutput_congr_labels 0 x y (F f) (F f) rfl
  change conditionalRow hN w ρ ε hw hρ hε 0 x = conditionalRow hN w ρ ε hw hρ hε 0 y
  unfold conditionalRow
  rw [parentAssignments_zero, parentAssignments_zero]
  change (μ.map F).map (assignmentOutput 0 x) = (μ.map F).map (assignmentOutput 0 y)
  have hm₁ : (μ.map F).map (assignmentOutput 0 x) = μ.map (assignmentOutput 0 x ∘ F) :=
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)
  let G : (I → ParentId (0 : Fin (N + 1))) → TwoTypeLineageState N α := assignmentOutput 0 y
  have hm₂ : (μ.map F).map (assignmentOutput 0 y) = μ.map (assignmentOutput 0 y ∘ F) :=
    Measure.map_map (measurable_of_countable G) (measurable_of_countable F)
  rw [hm₁, hm₂, he]

noncomputable def neutralReturnBound (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) : ℝ :=
  ∑ π : Finpartition (univ : Finset α), ∑ σ ∈ univ.erase π, wfIndependentParentEntry N π σ

private theorem wfIndependentParentEntry_nonneg (N : ℕ) (π σ : Parts) :
    0 ≤ wfIndependentParentEntry N π σ := by
  unfold wfIndependentParentEntry
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem neutralReturnBound_nonneg (N : ℕ) : 0 ≤ neutralReturnBound α N :=
  sum_nonneg fun π _ => sum_nonneg fun σ _ => wfIndependentParentEntry_nonneg N π σ

theorem tendsto_neutralReturnBound_zero : Tendsto (neutralReturnBound α) atTop (𝓝 0) := by
  have h (π σ : Parts) (hπσ : π ≠ σ) :
      Tendsto (fun N => wfIndependentParentEntry N π σ) atTop (𝓝 0) := by
    have ht := (tendsto_wfModel_ancestralMatrix_mul_pop hπσ).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 π.parts.card)] with N h
    have hN : 0 < N := (le_max_left _ _).trans h
    rw [wfIndependentParentEntry_eq_ancestralMatrix hN π σ ((le_max_right _ _).trans h)]
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have hh := tendsto_finsetSum (univ : Finset Parts) fun π _ =>
    tendsto_finsetSum (univ.erase π) fun σ hσ => h π σ (ne_of_mem_erase hσ).symm
  change Tendsto
    (fun N => ∑ π : Parts, ∑ σ ∈ univ.erase π, wfIndependentParentEntry N π σ)
    atTop (𝓝 0)
  simpa only [sum_const_zero] using hh

theorem chain_quietReturn_change_le (R : FinChain (Fin (N + 1))) (x : TwoTypeLineageState N α) :
    ((chain hN w ρ ε hw hρ hε R).kernel x).real
      {y | y.count = 0 ∧ x.partition ≠ y.partition} ≤ neutralReturnBound α N := by
  classical
  let A : FinChain (TwoTypeLineageState N α) := chain hN w ρ ε hw hρ hε R
  let U := (univ : Finset Parts).erase x.partition
  have hE : {y : TwoTypeLineageState N α | y.count = 0 ∧ x.partition ≠ y.partition} =
      ⋃ σ : Parts, ⋃ (_ : σ ∈ U), ({quiet (N := N) σ} : Set (TwoTypeLineageState N α)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h₀, hp⟩
      exact ⟨y.partition, mem_erase.2 ⟨hp.symm, mem_univ _⟩, eq_quiet_of_count_eq_zero y h₀⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨rfl, (ne_of_mem_erase hσ).symm⟩
  have hD : (↑U : Set Parts).PairwiseDisjoint
      (fun σ => ({quiet σ} : Set (TwoTypeLineageState N α))) := by
    intro π _ σ _ hne
    exact Set.disjoint_left.2 fun y h₁ h₂ => hne <|
      congrArg TwoTypeLineageState.partition (h₁.symm.trans h₂)
  rw [hE, measureReal_biUnion_finset hD (fun _ _ => measurableSet_singleton _)]
  change (∑ σ ∈ U, (A.kernel x).real {quiet σ}) ≤ _
  simp_rw [A.kernel_real_singleton]
  have hrow (σ : Parts) :
      A.P x (quiet σ) = R.P x.count 0 * wfIndependentParentEntry N x.partition σ := by
    change R.P x.count 0 * (conditionalRow hN w ρ ε hw hρ hε 0 x).real {quiet σ} = _
    rw [conditionalRow_zero_eq_quiet hN w ρ ε hw hρ hε,
      conditionalRow_quiet_quiet hN w ρ ε hw hρ hε]
  calc
    _ = ∑ σ ∈ U, R.P x.count 0 * wfIndependentParentEntry N x.partition σ := by
      exact sum_congr rfl fun σ _ => hrow σ
    _ ≤ ∑ σ ∈ U, wfIndependentParentEntry N x.partition σ := by
      apply sum_le_sum
      intro σ _
      have hR := (single_le_sum (fun y _ => R.nonneg x.count y) (mem_univ 0)).trans_eq
        (R.row_sum x.count)
      exact mul_le_of_le_one_left (wfIndependentParentEntry_nonneg N x.partition σ) hR
    _ ≤ _ := single_le_sum
      (f := fun π : Parts => ∑ σ ∈ univ.erase π, wfIndependentParentEntry N π σ)
      (fun π _ => sum_nonneg fun σ _ => wfIndependentParentEntry_nonneg N π σ)
      (mem_univ x.partition)

end Rhone.Coalescent
