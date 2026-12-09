/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Nonbinary/FiveTaxa/TwoSplits.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.ac2_flip <- ADR11.ac2_flip, Rhone.ADR11.ac2_idxFlip <-
    ADR11.ac2_idxFlip, Rhone.ADR11.ac2_flip_idx <- ADR11.ac2_flip_idx, Rhone.ADR11.ac2_flip_surj
    <- ADR11.ac2_flip_surj, Rhone.ADR11.ac2_P6_leastClass <- ADR11.ac2_P6_leastClass,
    Rhone.ADR11.ac2_balancedP6 <- ADR11.ac2_balancedP6, Rhone.ADR11.ac2_polytomies <-
    ADR11.ac2_polytomies, Rhone.ADR11.ac2_group_p5 <- ADR11.ac2_group_p5,
    Rhone.ADR11.ac2_group_balP6 <- ADR11.ac2_group_balP6, Rhone.ADR11.ac2_T7_rule <-
    ADR11.ac2_T7_rule, Rhone.ADR11.ac2_solveZ <- ADR11.ac2_solveZ, Rhone.ADR11.ac2_solveZ_eq <-
    ADR11.ac2_solveZ_eq, Rhone.ADR11.ac2_balanced_P6_rule <- ADR11.ac2_balanced_P6_rule,
    Rhone.ADR11.ac2_P5_lengths <- ADR11.ac2_P5_lengths, Rhone.ADR11.ac2_P6_lengths <-
    ADR11.ac2_P6_lengths, Rhone.ADR11.ac2_P5_same <- ADR11.ac2_P5_same, Rhone.ADR11.ac2_P6_same <-
    ADR11.ac2_P6_same, Rhone.ADR11.ac2_binaryRootings_isBinary <-
    ADR11.ac2_binaryRootings_isBinary, Rhone.ADR11.ac2_rootings5_two_cases <-
    ADR11.ac2_rootings5_two_cases, Rhone.ADR11.ac2_isBinary <- ADR11.ac2_isBinary,
    Rhone.ADR11.ac2_rootings_two_polytomy <- ADR11.ac2_rootings_two_polytomy,
    Rhone.ADR11.ac2_rootings_two <- ADR11.ac2_rootings_two
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Identifiability.Proposition8
public import Rhone.External.ADR11.Nonbinary.FiveTaxa.Shapes

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:54 ADR11.ac2_flip”. -/
def ac2_flip : Equiv.Perm (Fin 5) := ⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:58 ADR11.ac2_idxFlip”. -/
def ac2_idxFlip (i : ℕ) : ℕ := [0, 1, 13, 4, 3, 15, 10, 9, 8, 7, 6, 11, 14, 2, 12, 5].getD i 0

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:60 ADR11.ac2_flip_idx”. -/
theorem ac2_flip_idx : ∀ i ∈ Icc 1 15, ac2_idxFlip i ∈ Icc 1 15 ∧
    relabelFamily ac2_flip (T5 i) = T5 (ac2_idxFlip i) := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:64 ADR11.ac2_flip_surj”. -/
theorem ac2_flip_surj : ∀ j ∈ Icc 1 15, ∃ i ∈ Icc 1 15, ac2_idxFlip i = j := by
  decide

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:71 ADR11.ac2_P6_leastClass”.
-/
theorem ac2_P6_leastClass (τ : SpeciesTree (Fin 5)) (h : τ.clusters = polytomy5 6) :
    cls_leastClass τ = {7, 8, 10, 11, 14, 15} := by
  obtain ⟨h12, h14, h25, h45, h57⟩ := (table6 τ).2.2.2.2.1 h
  obtain ⟨-, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
    rootingDist5_2_8 τ h
  have q3 : u τ 3 = u τ 2 := by rw [e3, e2]
  have q13 : u τ 13 = u τ 4 := by rw [e13, e4]
  have q6 : u τ 6 = u τ 5 := by rw [e6, e5]
  have q9 : u τ 9 = u τ 5 := by rw [e9, e5]
  have q12 : u τ 12 = u τ 5 := by rw [e12, e5]
  refine sh_leastClass_eq (m := 7) (by decide) (by decide) ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [e7, e8, e10, e11, e14, e15]
  · intro i hi hiC
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    interval_cases i <;> first | exact (hiC (by decide)).elim | linarith

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:94 ADR11.ac2_balancedP6”. -/
abbrev ac2_balancedP6 : Finset (Finset (Finset (Fin 5))) :=
  {hierarchyOf {{0, 1}, {0, 1, 2}, {3, 4}}, hierarchyOf {{0, 1}, {3, 4}, {2, 3, 4}},
    hierarchyOf {{0, 1}, {0, 1, 2}}, hierarchyOf {{3, 4}, {2, 3, 4}}}

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:100 ADR11.ac2_polytomies”. -/
abbrev ac2_polytomies : Finset (Finset (Finset (Fin 5))) :=
  {hierarchyOf {{0, 1}, {3, 4}}, hierarchyOf {{0, 1}, {0, 1, 2}}, hierarchyOf {{3, 4}, {2, 3, 4}}}

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:106 ADR11.ac2_group_p5”. -/
theorem ac2_group_p5 {τ : SpeciesTree (Fin 5)} (hR : τ.clusters ∈ rootings5 2)
    (hg : sh_groupOf τ.clusters = .p5) : τ.clusters = hierarchyOf {{0, 1}, {3, 4}} := by
  simp only [rootings5, mem_insert, mem_singleton] at hR
  rcases hR with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hg ⊢ <;>
    first | rfl | exact absurd hg (by decide +kernel)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:114 ADR11.ac2_group_balP6”. -/
theorem ac2_group_balP6 {τ : SpeciesTree (Fin 5)} (hR : τ.clusters ∈ rootings5 2)
    (hg : sh_groupOf τ.clusters = .balP6) : τ.clusters ∈ ac2_balancedP6 := by
  simp only [rootings5, mem_insert, mem_singleton] at hR
  rcases hR with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hg ⊢ <;>
    first | decide +kernel | exact absurd hg (by decide +kernel)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:127 ADR11.ac2_T7_rule”. -/
theorem ac2_T7_rule (τ : SpeciesTree (Fin 5)) :
    (τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}, {3, 4}} → 7 ∈ cls_leastClass τ) ∧
    (τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}} → 7 ∈ cls_leastClass τ) ∧
    (τ.clusters = hierarchyOf {{0, 1}, {3, 4}, {2, 3, 4}} → 7 ∉ cls_leastClass τ) ∧
    (τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}} → 7 ∉ cls_leastClass τ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h h7 => ?_, fun h h7 => ?_⟩
  · have hc : cls_leastClass τ = {7, 8, 10, 11, 14, 15} := (balanced_extremeClasses τ h).1
    rw [hc]
    decide
  · rw [ac2_P6_leastClass τ h]
    decide
  · obtain ⟨hL, -, -⟩ := sh_classes_idx ac2_flip_idx ac2_flip_surj τ
    have h0 : (τ.relabel ac2_flip).clusters = balanced5 := by
      rw [SpeciesTree.relabel_clusters, h]
      decide +kernel
    have hc : cls_leastClass (τ.relabel ac2_flip) = {7, 8, 10, 11, 14, 15} :=
      (balanced_extremeClasses _ h0).1
    have h9 : ac2_idxFlip 7 ∈ cls_leastClass (τ.relabel ac2_flip) := by
      rw [hL]
      exact mem_image_of_mem _ h7
    rw [hc] at h9
    exact absurd h9 (by decide)
  · obtain ⟨hL, -, -⟩ := sh_classes_idx ac2_flip_idx ac2_flip_surj τ
    have h0 : (τ.relabel ac2_flip).clusters = polytomy5 6 := by
      rw [SpeciesTree.relabel_clusters, h]
      decide +kernel
    have h9 : ac2_idxFlip 7 ∈ cls_leastClass (τ.relabel ac2_flip) := by
      rw [hL]
      exact mem_image_of_mem _ h7
    rw [ac2_P6_leastClass _ h0] at h9
    exact absurd h9 (by decide)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:166 ADR11.ac2_solveZ”. -/
noncomputable def ac2_solveZ (u₂ u₅ u₇ : ℝ) : ℝ :=
  (3 * u₂ + 3 * u₅ + 9 * u₇) * √((2 * u₅ + 3 * u₇) / (5 * u₇))

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:170 ADR11.ac2_solveZ_eq”. -/
theorem ac2_solveZ_eq {u₂ u₅ u₇ X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (h₂ : u₂ = 1 / 3 * Y * Z - 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z)
    (h₅ : u₅ = 1 / 6 * X * Y * Z - 1 / 10 * X * Y ^ 3 * Z) (h₇ : u₇ = 1 / 15 * X * Y ^ 3 * Z) :
    ac2_solveZ u₂ u₅ u₇ = Z := by
  have hX' := hX.ne'
  have hY' := hY.ne'
  have hZ' := hZ.ne'
  have e1 : 3 * u₂ + 3 * u₅ + 9 * u₇ = Y * Z := by
    rw [h₂, h₅, h₇]
    ring
  have e2 : (2 * u₅ + 3 * u₇) / (5 * u₇) = Y⁻¹ ^ 2 := by
    rw [h₅, h₇]
    field_simp
    ring
  rw [ac2_solveZ, e1, e2, Real.sqrt_sq (inv_nonneg.2 hY.le)]
  field_simp

/--
Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:193 ADR11.ac2_balanced_P6_rule”.
-/
theorem ac2_balanced_P6_rule (τ : SpeciesTree (Fin 5)) :
    (τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}, {3, 4}} →
      ac2_solveZ (u τ 2) (u τ 5) (u τ 7) = exp (-τ.length {3, 4}) ∧ exp (-τ.length {3, 4}) < 1) ∧
    (τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}} → ac2_solveZ (u τ 2) (u τ 5) (u τ 7) = 1) ∧
    (τ.clusters = hierarchyOf {{0, 1}, {3, 4}, {2, 3, 4}} →
      ac2_solveZ (u τ 13) (u τ 15) (u τ 9) = exp (-τ.length {0, 1}) ∧
        exp (-τ.length {0, 1}) < 1) ∧
    (τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}} → ac2_solveZ (u τ 13) (u τ 15) (u τ 9) = 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, e2, -, -, e5, -, e7, -⟩ := rootingDist5_2_5 τ h
    obtain ⟨x0, -⟩ := five_exp_bounds τ (A := {0, 1}) (by rw [h]; decide) (by decide)
    obtain ⟨y0, -⟩ := five_exp_bounds τ (A := {0, 1, 2}) (by rw [h]; decide) (by decide)
    obtain ⟨z0, z1⟩ := five_exp_bounds τ (A := {3, 4}) (by rw [h]; decide) (by decide)
    exact ⟨ac2_solveZ_eq x0 y0 z0 (by rw [e2]; ring) (by rw [e5]; ring) (by rw [e7]; ring), z1⟩
  · obtain ⟨-, e2, -, -, e5, -, e7, -⟩ := rootingDist5_2_8 τ h
    obtain ⟨x0, -⟩ := five_exp_bounds τ (A := {0, 1}) (by rw [h]; decide) (by decide)
    obtain ⟨y0, -⟩ := five_exp_bounds τ (A := {0, 1, 2}) (by rw [h]; decide) (by decide)
    exact ac2_solveZ_eq x0 y0 one_pos (by rw [e2]; ring) (by rw [e5]; ring) (by rw [e7]; ring)
  · obtain ⟨-, -, -, -, -, -, -, -, e9, -, -, -, e13, -, e15⟩ := rootingDist5_2_6 τ h
    obtain ⟨z0, z1⟩ := five_exp_bounds τ (A := {0, 1}) (by rw [h]; decide) (by decide)
    obtain ⟨x0, -⟩ := five_exp_bounds τ (A := {3, 4}) (by rw [h]; decide) (by decide)
    obtain ⟨y0, -⟩ := five_exp_bounds τ (A := {2, 3, 4}) (by rw [h]; decide) (by decide)
    exact ⟨ac2_solveZ_eq x0 y0 z0 (by rw [e13]; ring) (by rw [e15]; ring) (by rw [e9]; ring), z1⟩
  · obtain ⟨-, -, -, -, -, -, -, -, e9, -, -, -, e13, -, e15⟩ := rootingDist5_2_9 τ h
    obtain ⟨x0, -⟩ := five_exp_bounds τ (A := {3, 4}) (by rw [h]; decide) (by decide)
    obtain ⟨y0, -⟩ := five_exp_bounds τ (A := {2, 3, 4}) (by rw [h]; decide) (by decide)
    exact ac2_solveZ_eq x0 y0 one_pos (by rw [e13]; ring) (by rw [e15]; ring) (by rw [e9]; ring)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:225 ADR11.ac2_P5_lengths”. -/
theorem ac2_P5_lengths (τ : SpeciesTree (Fin 5)) (h : τ.clusters = hierarchyOf {{0, 1}, {3, 4}}) :
    τ.length {0, 1} = -log (3 * u τ 4 + 12 * u τ 5) ∧
      τ.length {3, 4} = -log (3 * u τ 2 + 12 * u τ 5) := by
  obtain ⟨-, e2, -, e4, e5, -⟩ := rootingDist5_2_7 τ h
  constructor
  · rw [show 3 * u τ 4 + 12 * u τ 5 = exp (-τ.length {0, 1}) by rw [e4, e5]; ring, log_exp,
      neg_neg]
  · rw [show 3 * u τ 2 + 12 * u τ 5 = exp (-τ.length {3, 4}) by rw [e2, e5]; ring, log_exp,
      neg_neg]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:238 ADR11.ac2_P6_lengths”. -/
theorem ac2_P6_lengths (τ : SpeciesTree (Fin 5)) :
    (τ.clusters = hierarchyOf {{0, 1}, {0, 1, 2}} →
      τ.length {0, 1} = -log (3 * u τ 4 + 6 * u τ 5 + 6 * u τ 7) ∧
        τ.length {0, 1, 2} = -log (3 * u τ 2 + 3 * u τ 5 + 9 * u τ 7)) ∧
    (τ.clusters = hierarchyOf {{3, 4}, {2, 3, 4}} →
      τ.length {3, 4} = -log (3 * u τ 3 + 6 * u τ 15 + 6 * u τ 9) ∧
        τ.length {2, 3, 4} = -log (3 * u τ 13 + 3 * u τ 15 + 9 * u τ 9)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, e2, -, e4, e5, -, e7, -⟩ := rootingDist5_2_8 τ h
    constructor
    · rw [show 3 * u τ 4 + 6 * u τ 5 + 6 * u τ 7 = exp (-τ.length {0, 1}) by
        rw [e4, e5, e7]; ring, log_exp, neg_neg]
    · rw [show 3 * u τ 2 + 3 * u τ 5 + 9 * u τ 7 = exp (-τ.length {0, 1, 2}) by
        rw [e2, e5, e7]; ring, log_exp, neg_neg]
  · obtain ⟨-, -, e3, -, -, -, -, -, e9, -, -, -, e13, -, e15⟩ := rootingDist5_2_9 τ h
    constructor
    · rw [show 3 * u τ 3 + 6 * u τ 15 + 6 * u τ 9 = exp (-τ.length {3, 4}) by
        rw [e3, e15, e9]; ring, log_exp, neg_neg]
    · rw [show 3 * u τ 13 + 3 * u τ 15 + 9 * u τ 9 = exp (-τ.length {2, 3, 4}) by
        rw [e13, e15, e9]; ring, log_exp, neg_neg]

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:261 ADR11.ac2_P5_same”. -/
theorem ac2_P5_same {τ τ' : SpeciesTree (Fin 5)} (h : τ.unrootedDist id = τ'.unrootedDist id)
    (hτ : τ.clusters = hierarchyOf {{0, 1}, {3, 4}})
    (hτ' : τ'.clusters = hierarchyOf {{0, 1}, {3, 4}}) : τ.SameRootedMetricTree τ' := by
  obtain ⟨l1, l2⟩ := ac2_P5_lengths τ hτ
  obtain ⟨l1', l2'⟩ := ac2_P5_lengths τ' hτ'
  simp only [cls_u_congr h] at l1 l2
  refine five_sameRootedMetricTree_of_lengths hτ hτ' ?_
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨l1.trans l1'.symm, l2.trans l2'.symm⟩

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:273 ADR11.ac2_P6_same”. -/
theorem ac2_P6_same {τ τ' : SpeciesTree (Fin 5)} (h : τ.unrootedDist id = τ'.unrootedDist id)
    {H : Finset (Finset (Fin 5))}
    (hH : H = hierarchyOf {{0, 1}, {0, 1, 2}} ∨ H = hierarchyOf {{3, 4}, {2, 3, 4}})
    (hτ : τ.clusters = H) (hτ' : τ'.clusters = H) : τ.SameRootedMetricTree τ' := by
  rcases hH with rfl | rfl
  · obtain ⟨l1, l2⟩ := (ac2_P6_lengths τ).1 hτ
    obtain ⟨l1', l2'⟩ := (ac2_P6_lengths τ').1 hτ'
    simp only [cls_u_congr h] at l1 l2
    refine five_sameRootedMetricTree_of_lengths hτ hτ' ?_
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨l1.trans l1'.symm, l2.trans l2'.symm⟩
  · obtain ⟨l1, l2⟩ := (ac2_P6_lengths τ).2 hτ
    obtain ⟨l1', l2'⟩ := (ac2_P6_lengths τ').2 hτ'
    simp only [cls_u_congr h] at l1 l2
    refine five_sameRootedMetricTree_of_lengths hτ hτ' ?_
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨l1.trans l1'.symm, l2.trans l2'.symm⟩

section Binary

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

set_option synthInstance.maxSize 1000 in
/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:299
ADR11.ac2_binaryRootings_isBinary”. -/
theorem ac2_binaryRootings_isBinary : ∀ H ∈ binaryRootings5, ∀ A ∈ H, 2 ≤ #A →
    ∃ B ∈ H, ∃ C ∈ H, Disjoint B C ∧ B ∪ C = A := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:305
ADR11.ac2_rootings5_two_cases”. -/
theorem ac2_rootings5_two_cases :
    ∀ H ∈ rootings5 2, H ∉ ac2_polytomies → H ∈ binaryRootings5 := by
  decide +kernel

end Binary

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:312 ADR11.ac2_isBinary”. -/
theorem ac2_isBinary {τ : SpeciesTree (Fin 5)} (hR : τ.clusters ∈ rootings5 2)
    (hn : τ.clusters ∉ ac2_polytomies) : τ.IsBinary :=
  ac2_binaryRootings_isBinary _ (ac2_rootings5_two_cases _ hR hn)

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:321
ADR11.ac2_rootings_two_polytomy”. -/
theorem ac2_rootings_two_polytomy (τ τ' : SpeciesTree (Fin 5)) (hn : τ.clusters ∈ ac2_polytomies)
    (hR' : τ'.clusters ∈ rootings5 2) (hg : sh_groupOf τ.clusters = sh_groupOf τ'.clusters)
    (h : τ.unrootedDist id = τ'.unrootedDist id) : τ.SameRootedMetricTree τ' := by
  have hC := cls_leastClass_congr h
  have hu := cls_u_congr h
  simp only [ac2_polytomies, mem_insert, mem_singleton] at hn
  rcases hn with hτ | hτ | hτ
  · have g5 : sh_groupOf τ'.clusters = .p5 := by
      rw [← hg, hτ]
      decide +kernel
    exact ac2_P5_same h hτ (ac2_group_p5 hR' g5)
  · have hs : τ'.clusters ∈ ac2_balancedP6 := ac2_group_balP6 hR' (by
      rw [← hg, hτ]
      decide +kernel)
    have h7 : 7 ∈ cls_leastClass τ' := by rw [← hC]; exact (ac2_T7_rule τ).2.1 hτ
    simp only [ac2_balancedP6, mem_insert, mem_singleton] at hs
    rcases hs with hτ' | hτ' | hτ' | hτ'
    · exfalso
      have z := (ac2_balanced_P6_rule τ).2.1 hτ
      obtain ⟨z', z1⟩ := (ac2_balanced_P6_rule τ').1 hτ'
      simp only [hu] at z
      rw [z] at z'
      linarith
    · exact absurd h7 ((ac2_T7_rule τ').2.2.1 hτ')
    · exact ac2_P6_same h (Or.inl rfl) hτ hτ'
    · exact absurd h7 ((ac2_T7_rule τ').2.2.2 hτ')
  · have hs : τ'.clusters ∈ ac2_balancedP6 := ac2_group_balP6 hR' (by
      rw [← hg, hτ]
      decide +kernel)
    have h7 : 7 ∉ cls_leastClass τ' := by rw [← hC]; exact (ac2_T7_rule τ).2.2.2 hτ
    simp only [ac2_balancedP6, mem_insert, mem_singleton] at hs
    rcases hs with hτ' | hτ' | hτ' | hτ'
    · exact absurd ((ac2_T7_rule τ').1 hτ') h7
    · exfalso
      have z := (ac2_balanced_P6_rule τ).2.2.2 hτ
      obtain ⟨z', z1⟩ := (ac2_balanced_P6_rule τ').2.2.1 hτ'
      simp only [hu] at z
      rw [z] at z'
      linarith
    · exact absurd ((ac2_T7_rule τ').2.1 hτ') h7
    · exact ac2_P6_same h (Or.inr rfl) hτ hτ'

/-- Source: vu_le2026_adr11, “ADR11/Nonbinary/FiveTaxa/TwoSplits.lean:375 ADR11.ac2_rootings_two”.
-/
theorem ac2_rootings_two (τ τ' : SpeciesTree (Fin 5)) (hk : unroot τ.clusters = U5 2)
    (hk' : unroot τ'.clusters = U5 2) (hg : sh_groupOf τ.clusters = sh_groupOf τ'.clusters)
    (h : τ.unrootedDist id = τ'.unrootedDist id) : τ.SameRootedMetricTree τ' := by
  have hR := classify_mem_rootings5 τ 2 (by simp) hk
  have hR' := classify_mem_rootings5 τ' 2 (by simp) hk'
  by_cases hn : τ.clusters ∈ ac2_polytomies
  · exact ac2_rootings_two_polytomy τ τ' hn hR' hg h
  by_cases hn' : τ'.clusters ∈ ac2_polytomies
  · exact (ac2_rootings_two_polytomy τ' τ hn' hR hg.symm h.symm).symm
  exact proposition8 (Fintype.card_fin 5) τ τ' (ac2_isBinary hR hn) (ac2_isBinary hR' hn') h

end Rhone.ADR11
