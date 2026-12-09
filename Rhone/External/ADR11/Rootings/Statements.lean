/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Rootings/Statements.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.unrootedDist_eq_zero_four <- ADR11.unrootedDist_eq_zero_four,
    Rhone.ADR11.unrootedDist_eq_zero_five <- ADR11.unrootedDist_eq_zero_five,
    Rhone.ADR11.rootingDist4_1_0 <- ADR11.rootingDist4_1_0, Rhone.ADR11.rootingDist4_1_1 <-
    ADR11.rootingDist4_1_1, Rhone.ADR11.rootingDist4_1_2 <- ADR11.rootingDist4_1_2,
    Rhone.ADR11.rootingDist4_1_3 <- ADR11.rootingDist4_1_3, Rhone.ADR11.rootingDist4_1_4 <-
    ADR11.rootingDist4_1_4, Rhone.ADR11.rootingDist4_1_5 <- ADR11.rootingDist4_1_5,
    Rhone.ADR11.rootingDist4_1_6 <- ADR11.rootingDist4_1_6, Rhone.ADR11.rootingDist4_0_0 <-
    ADR11.rootingDist4_0_0, Rhone.ADR11.rootingDist4_0_1 <- ADR11.rootingDist4_0_1,
    Rhone.ADR11.rootingDist4_0_2 <- ADR11.rootingDist4_0_2, Rhone.ADR11.rootingDist4_0_3 <-
    ADR11.rootingDist4_0_3, Rhone.ADR11.rootingDist4_0_4 <- ADR11.rootingDist4_0_4,
    Rhone.ADR11.rootingDist5_2_0 <- ADR11.rootingDist5_2_0, Rhone.ADR11.rootingDist5_2_1 <-
    ADR11.rootingDist5_2_1, Rhone.ADR11.rootingDist5_2_2 <- ADR11.rootingDist5_2_2,
    Rhone.ADR11.rootingDist5_2_3 <- ADR11.rootingDist5_2_3, Rhone.ADR11.rootingDist5_2_4 <-
    ADR11.rootingDist5_2_4, Rhone.ADR11.rootingDist5_2_5 <- ADR11.rootingDist5_2_5,
    Rhone.ADR11.rootingDist5_2_6 <- ADR11.rootingDist5_2_6, Rhone.ADR11.rootingDist5_2_7 <-
    ADR11.rootingDist5_2_7, Rhone.ADR11.rootingDist5_2_8 <- ADR11.rootingDist5_2_8,
    Rhone.ADR11.rootingDist5_2_9 <- ADR11.rootingDist5_2_9, Rhone.ADR11.rootingDist5_1_0 <-
    ADR11.rootingDist5_1_0, Rhone.ADR11.rootingDist5_1_1 <- ADR11.rootingDist5_1_1,
    Rhone.ADR11.rootingDist5_1_2 <- ADR11.rootingDist5_1_2, Rhone.ADR11.rootingDist5_1_3 <-
    ADR11.rootingDist5_1_3, Rhone.ADR11.rootingDist5_1_4 <- ADR11.rootingDist5_1_4,
    Rhone.ADR11.rootingDist5_1_5 <- ADR11.rootingDist5_1_5, Rhone.ADR11.rootingDist5_1_6 <-
    ADR11.rootingDist5_1_6, Rhone.ADR11.rootingDist5_1_7 <- ADR11.rootingDist5_1_7,
    Rhone.ADR11.rootingDist5_0_0 <- ADR11.rootingDist5_0_0, Rhone.ADR11.rootingDist5_0_1 <-
    ADR11.rootingDist5_0_1, Rhone.ADR11.rootingDist5_0_2 <- ADR11.rootingDist5_0_2,
    Rhone.ADR11.rootingDist5_0_3 <- ADR11.rootingDist5_0_3, Rhone.ADR11.rootingDist5_0_4 <-
    ADR11.rootingDist5_0_4, Rhone.ADR11.rootingDist5_0_5 <- ADR11.rootingDist5_0_5
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.SmallTrees
public import Rhone.External.ADR11.Rootings.Proofs

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:31 ADR11.unrootedDist_eq_zero_four”. -/
theorem unrootedDist_eq_zero_four (τ : SpeciesTree (Fin 4)) (T : Finset (Finset (Fin 4)))
    (hT : T ≠ treeOfClusters {{0, 1}} ∧ T ≠ treeOfClusters {{0, 2}} ∧ T ≠ treeOfClusters {{0, 3}}) :
    τ.unrootedDist id T = 0 := by
  exact root_unrootedDist_eq_zero_four τ T hT

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:37 ADR11.unrootedDist_eq_zero_five”. -/
theorem unrootedDist_eq_zero_five (τ : SpeciesTree (Fin 5)) (T : Finset (Finset (Fin 5)))
    (hT : ∀ i ∈ Icc 1 15, T ≠ T5 i) : τ.unrootedDist id T = 0 := by
  exact root_unrootedDist_eq_zero_five τ T hT

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:42 ADR11.rootingDist4_1_0”. -/
theorem rootingDist4_1_0 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2}}) :
    let X01 := exp (-τ.length {0, 1})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X01 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X01 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X01 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(3, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(3, 1)])])
      (P₃ := [(1 / 3, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:56 ADR11.rootingDist4_1_1”. -/
theorem rootingDist4_1_1 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    3}}) :
    let X01 := exp (-τ.length {0, 1})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X01 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X01 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X01 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 11 [.node 3 [.leaf 0, .leaf 1], .leaf 3], .leaf 2])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(3, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(3, 1)])])
      (P₃ := [(1 / 3, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:70 ADR11.rootingDist4_1_2”. -/
theorem rootingDist4_1_2 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{2, 3}, {0, 2,
    3}}) :
    let X23 := exp (-τ.length {2, 3})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X23 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X23 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X23 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 13 [.node 12 [.leaf 2, .leaf 3], .leaf 0], .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(12, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(12, 1)])])
      (P₃ := [(1 / 3, [(12, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:84 ADR11.rootingDist4_1_3”. -/
theorem rootingDist4_1_3 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{2, 3}, {1, 2,
    3}}) :
    let X23 := exp (-τ.length {2, 3})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X23 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X23 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X23 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 14 [.node 12 [.leaf 2, .leaf 3], .leaf 1], .leaf 0])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(12, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(12, 1)])])
      (P₃ := [(1 / 3, [(12, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:98 ADR11.rootingDist4_1_4”. -/
theorem rootingDist4_1_4 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {2,
    3}}) :
    let X01 := exp (-τ.length {0, 1})
    let X23 := exp (-τ.length {2, 3})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X01 * X23 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X01 * X23 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X01 * X23 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 3 [.leaf 0, .leaf 1], .node 12 [.leaf 2, .leaf 3]])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(3, 1), (12, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(3, 1), (12, 1)])])
      (P₃ := [(1 / 3, [(3, 1), (12, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:113 ADR11.rootingDist4_1_5”. -/
theorem rootingDist4_1_5 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 1}}) :
    let X01 := exp (-τ.length {0, 1})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X01 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X01 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X01 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 3 [.leaf 0, .leaf 1], .leaf 2, .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(3, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(3, 1)])])
      (P₃ := [(1 / 3, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:127 ADR11.rootingDist4_1_6”. -/
theorem rootingDist4_1_6 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{2, 3}}) :
    let X23 := exp (-τ.length {2, 3})
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = -2 / 3 * X23 + 1 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 * X23 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 * X23 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 12 [.leaf 2, .leaf 3], .leaf 0, .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 3, [(12, 1)]), (1, [])])
      (P₂ := [(1 / 3, [(12, 1)])])
      (P₃ := [(1 / 3, [(12, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:141 ADR11.rootingDist4_0_0”. -/
theorem rootingDist4_0_0 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf ∅) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.leaf 0, .leaf 1, .leaf 2, .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 3, [])])
      (P₂ := [(1 / 3, [])])
      (P₃ := [(1 / 3, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:154 ADR11.rootingDist4_0_1”. -/
theorem rootingDist4_0_1 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 1, 2}}) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 7 [.leaf 0, .leaf 1, .leaf 2], .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 3, [])])
      (P₂ := [(1 / 3, [])])
      (P₃ := [(1 / 3, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:167 ADR11.rootingDist4_0_2”. -/
theorem rootingDist4_0_2 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 1, 3}}) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 11 [.leaf 0, .leaf 1, .leaf 3], .leaf 2])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 3, [])])
      (P₂ := [(1 / 3, [])])
      (P₃ := [(1 / 3, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:180 ADR11.rootingDist4_0_3”. -/
theorem rootingDist4_0_3 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{0, 2, 3}}) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 13 [.leaf 0, .leaf 2, .leaf 3], .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 3, [])])
      (P₂ := [(1 / 3, [])])
      (P₃ := [(1 / 3, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:193 ADR11.rootingDist4_0_4”. -/
theorem rootingDist4_0_4 (τ : SpeciesTree (Fin 4)) (hτ : τ.clusters = hierarchyOf {{1, 2, 3}}) :
    τ.unrootedDist id (treeOfClusters {{0, 1}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 2}}) = 1 / 3 ∧
    τ.unrootedDist id (treeOfClusters {{0, 3}}) = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ :=
    root_q4 τ hτ (.node 15 [.node 14 [.leaf 1, .leaf 2, .leaf 3], .leaf 0])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 3, [])])
      (P₂ := [(1 / 3, [])])
      (P₃ := [(1 / 3, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:206 ADR11.rootingDist5_2_0”. -/
theorem rootingDist5_2_0 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2}, {0, 1, 2, 3}}) :
    let X01 := exp (-τ.length {0, 1})
    let X012 := exp (-τ.length {0, 1, 2})
    let X0123 := exp (-τ.length {0, 1, 2, 3})
    u τ 1 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 + 1 / 3 * X01 * X012 - 2
      / 3 * X01 - 2 / 3 * X012 + 1 ∧
    u τ 2 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 - 1 / 9 * X01 * X012 ^ 3 - 1 / 6 * X01 * X012 + 1
      / 3 * X012 ∧
    u τ 3 = -2 / 45 * X01 * X012 ^ 3 * X0123 ^ 6 - 1 / 18 * X01 * X012 ^ 3 - 1 / 6 * X01 * X012 +
      1 / 3 * X012 ∧
    u τ 4 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 - 1 / 3 * X01 * X012 + 1
      / 3 * X01 ∧
    u τ 5 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 - 1 / 9 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 6 = -2 / 45 * X01 * X012 ^ 3 * X0123 ^ 6 - 1 / 18 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 7 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 8 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 9 = -2 / 45 * X01 * X012 ^ 3 * X0123 ^ 6 - 1 / 18 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 10 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 11 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 12 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 - 1 / 9 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 13 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 - 1 / 3 * X01 * X012 +
      1 / 3 * X01 ∧
    u τ 14 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 15 = 1 / 90 * X01 * X012 ^ 3 * X0123 ^ 6 + 1 / 18 * X01 * X012 ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 15 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .leaf 3],
      .leaf 4])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)]),
        (1 / 3, [(3, 1), (7, 1)]), (-2 / 3, [(3, 1)]), (-2 / 3, [(7, 1)]), (1, [])])
      (P₂ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (-1 / 9, [(3, 1), (7, 3)]),
        (-1 / 6, [(3, 1), (7, 1)]), (1 / 3, [(7, 1)])])
      (P₃ := [(-2 / 45, [(3, 1), (7, 3), (15, 6)]), (-1 / 18, [(3, 1), (7, 3)]),
        (-1 / 6, [(3, 1), (7, 1)]), (1 / 3, [(7, 1)])])
      (P₄ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)]),
        (-1 / 3, [(3, 1), (7, 1)]), (1 / 3, [(3, 1)])])
      (P₅ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (-1 / 9, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₆ := [(-2 / 45, [(3, 1), (7, 3), (15, 6)]), (-1 / 18, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₇ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₈ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₉ := [(-2 / 45, [(3, 1), (7, 3), (15, 6)]), (-1 / 18, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₁₀ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₁₁ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₁₂ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (-1 / 9, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₁₃ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)]),
        (-1 / 3, [(3, 1), (7, 1)]), (1 / 3, [(3, 1)])])
      (P₁₄ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₁₅ := [(1 / 90, [(3, 1), (7, 3), (15, 6)]), (1 / 18, [(3, 1), (7, 3)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:255 ADR11.rootingDist5_2_1”. -/
theorem rootingDist5_2_1 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2}, {0, 1, 2, 4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X012 := exp (-τ.length {0, 1, 2})
    let X0124 := exp (-τ.length {0, 1, 2, 4})
    u τ 1 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 + 1 / 3 * X01 * X012 - 2
      / 3 * X01 - 2 / 3 * X012 + 1 ∧
    u τ 2 = -2 / 45 * X01 * X012 ^ 3 * X0124 ^ 6 - 1 / 18 * X01 * X012 ^ 3 - 1 / 6 * X01 * X012 +
      1 / 3 * X012 ∧
    u τ 3 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 - 1 / 9 * X01 * X012 ^ 3 - 1 / 6 * X01 * X012 + 1
      / 3 * X012 ∧
    u τ 4 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 - 1 / 3 * X01 * X012 + 1
      / 3 * X01 ∧
    u τ 5 = -2 / 45 * X01 * X012 ^ 3 * X0124 ^ 6 - 1 / 18 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 6 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 - 1 / 9 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 7 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 8 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 9 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 - 1 / 9 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 10 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 11 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 12 = -2 / 45 * X01 * X012 ^ 3 * X0124 ^ 6 - 1 / 18 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 13 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 - 1 / 3 * X01 * X012 +
      1 / 3 * X01 ∧
    u τ 14 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 ∧
    u τ 15 = 1 / 90 * X01 * X012 ^ 3 * X0124 ^ 6 + 1 / 18 * X01 * X012 ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 23 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .leaf 4],
      .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)]),
        (1 / 3, [(3, 1), (7, 1)]), (-2 / 3, [(3, 1)]), (-2 / 3, [(7, 1)]), (1, [])])
      (P₂ := [(-2 / 45, [(3, 1), (7, 3), (23, 6)]), (-1 / 18, [(3, 1), (7, 3)]),
        (-1 / 6, [(3, 1), (7, 1)]), (1 / 3, [(7, 1)])])
      (P₃ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (-1 / 9, [(3, 1), (7, 3)]),
        (-1 / 6, [(3, 1), (7, 1)]), (1 / 3, [(7, 1)])])
      (P₄ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)]),
        (-1 / 3, [(3, 1), (7, 1)]), (1 / 3, [(3, 1)])])
      (P₅ := [(-2 / 45, [(3, 1), (7, 3), (23, 6)]), (-1 / 18, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₆ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (-1 / 9, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₇ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₈ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₉ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (-1 / 9, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₁₀ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₁₁ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₁₂ := [(-2 / 45, [(3, 1), (7, 3), (23, 6)]), (-1 / 18, [(3, 1), (7, 3)]),
        (1 / 6, [(3, 1), (7, 1)])])
      (P₁₃ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)]),
        (-1 / 3, [(3, 1), (7, 1)]), (1 / 3, [(3, 1)])])
      (P₁₄ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)])])
      (P₁₅ := [(1 / 90, [(3, 1), (7, 3), (23, 6)]), (1 / 18, [(3, 1), (7, 3)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:304 ADR11.rootingDist5_2_2”. -/
theorem rootingDist5_2_2 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3,
    4}, {1, 2, 3, 4}}) :
    let X34 := exp (-τ.length {3, 4})
    let X234 := exp (-τ.length {2, 3, 4})
    let X1234 := exp (-τ.length {1, 2, 3, 4})
    u τ 1 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 + 1 / 3 * X34 * X234 - 2
      / 3 * X34 - 2 / 3 * X234 + 1 ∧
    u τ 2 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 - 1 / 3 * X34 * X234 + 1
      / 3 * X34 ∧
    u τ 3 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 - 1 / 3 * X34 * X234 + 1
      / 3 * X34 ∧
    u τ 4 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 - 1 / 9 * X34 * X234 ^ 3 - 1 / 6 * X34 * X234 + 1
      / 3 * X234 ∧
    u τ 5 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 6 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 7 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 - 1 / 9 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 8 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 9 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 10 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 - 1 / 9 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 11 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 12 = 1 / 90 * X34 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 13 = -2 / 45 * X34 * X234 ^ 3 * X1234 ^ 6 - 1 / 18 * X34 * X234 ^ 3 - 1 / 6 * X34 * X234 +
      1 / 3 * X234 ∧
    u τ 14 = -2 / 45 * X34 * X234 ^ 3 * X1234 ^ 6 - 1 / 18 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 15 = -2 / 45 * X34 * X234 ^ 3 * X1234 ^ 6 - 1 / 18 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234
      := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 30 [.node 28 [.node 24 [.leaf 3, .leaf 4], .leaf 2], .leaf 1],
      .leaf 0])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)]),
        (1 / 3, [(24, 1), (28, 1)]), (-2 / 3, [(24, 1)]), (-2 / 3, [(28, 1)]), (1, [])])
      (P₂ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)]),
        (-1 / 3, [(24, 1), (28, 1)]), (1 / 3, [(24, 1)])])
      (P₃ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)]),
        (-1 / 3, [(24, 1), (28, 1)]), (1 / 3, [(24, 1)])])
      (P₄ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (-1 / 9, [(24, 1), (28, 3)]),
        (-1 / 6, [(24, 1), (28, 1)]), (1 / 3, [(28, 1)])])
      (P₅ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₆ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₇ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (-1 / 9, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
      (P₈ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₉ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₁₀ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (-1 / 9, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
      (P₁₁ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₁₂ := [(1 / 90, [(24, 1), (28, 3), (30, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₁₃ := [(-2 / 45, [(24, 1), (28, 3), (30, 6)]), (-1 / 18, [(24, 1), (28, 3)]),
        (-1 / 6, [(24, 1), (28, 1)]), (1 / 3, [(28, 1)])])
      (P₁₄ := [(-2 / 45, [(24, 1), (28, 3), (30, 6)]), (-1 / 18, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
      (P₁₅ := [(-2 / 45, [(24, 1), (28, 3), (30, 6)]), (-1 / 18, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:353 ADR11.rootingDist5_2_3”. -/
theorem rootingDist5_2_3 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3,
    4}, {0, 2, 3, 4}}) :
    let X34 := exp (-τ.length {3, 4})
    let X234 := exp (-τ.length {2, 3, 4})
    let X0234 := exp (-τ.length {0, 2, 3, 4})
    u τ 1 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 + 1 / 3 * X34 * X234 - 2
      / 3 * X34 - 2 / 3 * X234 + 1 ∧
    u τ 2 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 - 1 / 3 * X34 * X234 + 1
      / 3 * X34 ∧
    u τ 3 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 - 1 / 3 * X34 * X234 + 1
      / 3 * X34 ∧
    u τ 4 = -2 / 45 * X34 * X234 ^ 3 * X0234 ^ 6 - 1 / 18 * X34 * X234 ^ 3 - 1 / 6 * X34 * X234 +
      1 / 3 * X234 ∧
    u τ 5 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 6 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 7 = -2 / 45 * X34 * X234 ^ 3 * X0234 ^ 6 - 1 / 18 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 8 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 9 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 10 = -2 / 45 * X34 * X234 ^ 3 * X0234 ^ 6 - 1 / 18 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 11 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 12 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X34 * X234 ^ 3 ∧
    u τ 13 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 - 1 / 9 * X34 * X234 ^ 3 - 1 / 6 * X34 * X234 + 1
      / 3 * X234 ∧
    u τ 14 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 - 1 / 9 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 15 = 1 / 90 * X34 * X234 ^ 3 * X0234 ^ 6 - 1 / 9 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 29 [.node 28 [.node 24 [.leaf 3, .leaf 4], .leaf 2], .leaf 0],
      .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)]),
        (1 / 3, [(24, 1), (28, 1)]), (-2 / 3, [(24, 1)]), (-2 / 3, [(28, 1)]), (1, [])])
      (P₂ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)]),
        (-1 / 3, [(24, 1), (28, 1)]), (1 / 3, [(24, 1)])])
      (P₃ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)]),
        (-1 / 3, [(24, 1), (28, 1)]), (1 / 3, [(24, 1)])])
      (P₄ := [(-2 / 45, [(24, 1), (28, 3), (29, 6)]), (-1 / 18, [(24, 1), (28, 3)]),
        (-1 / 6, [(24, 1), (28, 1)]), (1 / 3, [(28, 1)])])
      (P₅ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₆ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₇ := [(-2 / 45, [(24, 1), (28, 3), (29, 6)]), (-1 / 18, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
      (P₈ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₉ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₁₀ := [(-2 / 45, [(24, 1), (28, 3), (29, 6)]), (-1 / 18, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
      (P₁₁ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₁₂ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (1 / 18, [(24, 1), (28, 3)])])
      (P₁₃ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (-1 / 9, [(24, 1), (28, 3)]),
        (-1 / 6, [(24, 1), (28, 1)]), (1 / 3, [(28, 1)])])
      (P₁₄ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (-1 / 9, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
      (P₁₅ := [(1 / 90, [(24, 1), (28, 3), (29, 6)]), (-1 / 9, [(24, 1), (28, 3)]),
        (1 / 6, [(24, 1), (28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:402 ADR11.rootingDist5_2_4”. -/
theorem rootingDist5_2_4 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {3, 4},
    {0, 1, 3, 4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X34 := exp (-τ.length {3, 4})
    let X0134 := exp (-τ.length {0, 1, 3, 4})
    u τ 1 = -2 / 45 * X01 * X34 * X0134 ^ 6 + 4 / 9 * X01 * X34 - 2 / 3 * X01 - 2 / 3 * X34 + 1 ∧
    u τ 2 = 1 / 90 * X01 * X34 * X0134 ^ 6 - 5 / 18 * X01 * X34 + 1 / 3 * X34 ∧
    u τ 3 = 1 / 90 * X01 * X34 * X0134 ^ 6 - 5 / 18 * X01 * X34 + 1 / 3 * X34 ∧
    u τ 4 = 1 / 90 * X01 * X34 * X0134 ^ 6 - 5 / 18 * X01 * X34 + 1 / 3 * X01 ∧
    u τ 5 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 6 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 7 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 8 = -2 / 45 * X01 * X34 * X0134 ^ 6 + 1 / 9 * X01 * X34 ∧
    u τ 9 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 10 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 11 = -2 / 45 * X01 * X34 * X0134 ^ 6 + 1 / 9 * X01 * X34 ∧
    u τ 12 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 13 = 1 / 90 * X01 * X34 * X0134 ^ 6 - 5 / 18 * X01 * X34 + 1 / 3 * X01 ∧
    u τ 14 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 ∧
    u τ 15 = 1 / 90 * X01 * X34 * X0134 ^ 6 + 1 / 18 * X01 * X34 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 27 [.node 3 [.leaf 0, .leaf 1], .node 24 [.leaf 3, .leaf 4]],
      .leaf 2])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 45, [(3, 1), (24, 1), (27, 6)]), (4 / 9, [(3, 1), (24, 1)]), (-2 / 3, [(3, 1)]),
        (-2 / 3, [(24, 1)]), (1, [])])
      (P₂ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (-5 / 18, [(3, 1), (24, 1)]), (1 / 3, [(24,
        1)])])
      (P₃ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (-5 / 18, [(3, 1), (24, 1)]), (1 / 3, [(24,
        1)])])
      (P₄ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (-5 / 18, [(3, 1), (24, 1)]), (1 / 3, [(3,
        1)])])
      (P₅ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₆ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₇ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₈ := [(-2 / 45, [(3, 1), (24, 1), (27, 6)]), (1 / 9, [(3, 1), (24, 1)])])
      (P₉ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₁₀ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₁₁ := [(-2 / 45, [(3, 1), (24, 1), (27, 6)]), (1 / 9, [(3, 1), (24, 1)])])
      (P₁₂ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₁₃ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (-5 / 18, [(3, 1), (24, 1)]), (1 / 3, [(3,
        1)])])
      (P₁₄ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
      (P₁₅ := [(1 / 90, [(3, 1), (24, 1), (27, 6)]), (1 / 18, [(3, 1), (24, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:443 ADR11.rootingDist5_2_5”. -/
theorem rootingDist5_2_5 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2}, {3, 4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X34 := exp (-τ.length {3, 4})
    let X012 := exp (-τ.length {0, 1, 2})
    u τ 1 = 1 / 15 * X01 * X34 * X012 ^ 3 + 1 / 3 * X01 * X34 * X012 - 2 / 3 * X01 - 2 / 3 * X34 *
      X012 + 1 ∧
    u τ 2 = -1 / 10 * X01 * X34 * X012 ^ 3 - 1 / 6 * X01 * X34 * X012 + 1 / 3 * X34 * X012 ∧
    u τ 3 = -1 / 10 * X01 * X34 * X012 ^ 3 - 1 / 6 * X01 * X34 * X012 + 1 / 3 * X34 * X012 ∧
    u τ 4 = 1 / 15 * X01 * X34 * X012 ^ 3 - 1 / 3 * X01 * X34 * X012 + 1 / 3 * X01 ∧
    u τ 5 = -1 / 10 * X01 * X34 * X012 ^ 3 + 1 / 6 * X01 * X34 * X012 ∧
    u τ 6 = -1 / 10 * X01 * X34 * X012 ^ 3 + 1 / 6 * X01 * X34 * X012 ∧
    u τ 7 = 1 / 15 * X01 * X34 * X012 ^ 3 ∧
    u τ 8 = 1 / 15 * X01 * X34 * X012 ^ 3 ∧
    u τ 9 = -1 / 10 * X01 * X34 * X012 ^ 3 + 1 / 6 * X01 * X34 * X012 ∧
    u τ 10 = 1 / 15 * X01 * X34 * X012 ^ 3 ∧
    u τ 11 = 1 / 15 * X01 * X34 * X012 ^ 3 ∧
    u τ 12 = -1 / 10 * X01 * X34 * X012 ^ 3 + 1 / 6 * X01 * X34 * X012 ∧
    u τ 13 = 1 / 15 * X01 * X34 * X012 ^ 3 - 1 / 3 * X01 * X34 * X012 + 1 / 3 * X01 ∧
    u τ 14 = 1 / 15 * X01 * X34 * X012 ^ 3 ∧
    u τ 15 = 1 / 15 * X01 * X34 * X012 ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 24 [.leaf 3, .leaf 4], .node 7 [.node 3 [.leaf 0, .leaf 1],
      .leaf 2]])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [(24, 1), (3, 1), (7, 3)]), (1 / 3, [(24, 1), (3, 1), (7, 1)]),
        (-2 / 3, [(3, 1)]), (-2 / 3, [(24, 1), (7, 1)]), (1, [])])
      (P₂ := [(-1 / 10, [(24, 1), (3, 1), (7, 3)]), (-1 / 6, [(24, 1), (3, 1), (7, 1)]),
        (1 / 3, [(24, 1), (7, 1)])])
      (P₃ := [(-1 / 10, [(24, 1), (3, 1), (7, 3)]), (-1 / 6, [(24, 1), (3, 1), (7, 1)]),
        (1 / 3, [(24, 1), (7, 1)])])
      (P₄ := [(1 / 15, [(24, 1), (3, 1), (7, 3)]), (-1 / 3, [(24, 1), (3, 1), (7, 1)]),
        (1 / 3, [(3, 1)])])
      (P₅ := [(-1 / 10, [(24, 1), (3, 1), (7, 3)]), (1 / 6, [(24, 1), (3, 1), (7, 1)])])
      (P₆ := [(-1 / 10, [(24, 1), (3, 1), (7, 3)]), (1 / 6, [(24, 1), (3, 1), (7, 1)])])
      (P₇ := [(1 / 15, [(24, 1), (3, 1), (7, 3)])])
      (P₈ := [(1 / 15, [(24, 1), (3, 1), (7, 3)])])
      (P₉ := [(-1 / 10, [(24, 1), (3, 1), (7, 3)]), (1 / 6, [(24, 1), (3, 1), (7, 1)])])
      (P₁₀ := [(1 / 15, [(24, 1), (3, 1), (7, 3)])])
      (P₁₁ := [(1 / 15, [(24, 1), (3, 1), (7, 3)])])
      (P₁₂ := [(-1 / 10, [(24, 1), (3, 1), (7, 3)]), (1 / 6, [(24, 1), (3, 1), (7, 1)])])
      (P₁₃ := [(1 / 15, [(24, 1), (3, 1), (7, 3)]), (-1 / 3, [(24, 1), (3, 1), (7, 1)]),
        (1 / 3, [(3, 1)])])
      (P₁₄ := [(1 / 15, [(24, 1), (3, 1), (7, 3)])])
      (P₁₅ := [(1 / 15, [(24, 1), (3, 1), (7, 3)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:488 ADR11.rootingDist5_2_6”. -/
theorem rootingDist5_2_6 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {3, 4},
    {2, 3, 4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X34 := exp (-τ.length {3, 4})
    let X234 := exp (-τ.length {2, 3, 4})
    u τ 1 = 1 / 15 * X01 * X34 * X234 ^ 3 + 1 / 3 * X01 * X34 * X234 - 2 / 3 * X01 * X234 - 2 / 3
      * X34 + 1 ∧
    u τ 2 = 1 / 15 * X01 * X34 * X234 ^ 3 - 1 / 3 * X01 * X34 * X234 + 1 / 3 * X34 ∧
    u τ 3 = 1 / 15 * X01 * X34 * X234 ^ 3 - 1 / 3 * X01 * X34 * X234 + 1 / 3 * X34 ∧
    u τ 4 = -1 / 10 * X01 * X34 * X234 ^ 3 - 1 / 6 * X01 * X34 * X234 + 1 / 3 * X01 * X234 ∧
    u τ 5 = 1 / 15 * X01 * X34 * X234 ^ 3 ∧
    u τ 6 = 1 / 15 * X01 * X34 * X234 ^ 3 ∧
    u τ 7 = -1 / 10 * X01 * X34 * X234 ^ 3 + 1 / 6 * X01 * X34 * X234 ∧
    u τ 8 = 1 / 15 * X01 * X34 * X234 ^ 3 ∧
    u τ 9 = 1 / 15 * X01 * X34 * X234 ^ 3 ∧
    u τ 10 = -1 / 10 * X01 * X34 * X234 ^ 3 + 1 / 6 * X01 * X34 * X234 ∧
    u τ 11 = 1 / 15 * X01 * X34 * X234 ^ 3 ∧
    u τ 12 = 1 / 15 * X01 * X34 * X234 ^ 3 ∧
    u τ 13 = -1 / 10 * X01 * X34 * X234 ^ 3 - 1 / 6 * X01 * X34 * X234 + 1 / 3 * X01 * X234 ∧
    u τ 14 = -1 / 10 * X01 * X34 * X234 ^ 3 + 1 / 6 * X01 * X34 * X234 ∧
    u τ 15 = -1 / 10 * X01 * X34 * X234 ^ 3 + 1 / 6 * X01 * X34 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 3 [.leaf 0, .leaf 1], .node 28 [.node 24 [.leaf 3, .leaf 4],
      .leaf 2]])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [(3, 1), (24, 1), (28, 3)]), (1 / 3, [(3, 1), (24, 1), (28, 1)]),
        (-2 / 3, [(3, 1), (28, 1)]), (-2 / 3, [(24, 1)]), (1, [])])
      (P₂ := [(1 / 15, [(3, 1), (24, 1), (28, 3)]), (-1 / 3, [(3, 1), (24, 1), (28, 1)]),
        (1 / 3, [(24, 1)])])
      (P₃ := [(1 / 15, [(3, 1), (24, 1), (28, 3)]), (-1 / 3, [(3, 1), (24, 1), (28, 1)]),
        (1 / 3, [(24, 1)])])
      (P₄ := [(-1 / 10, [(3, 1), (24, 1), (28, 3)]), (-1 / 6, [(3, 1), (24, 1), (28, 1)]),
        (1 / 3, [(3, 1), (28, 1)])])
      (P₅ := [(1 / 15, [(3, 1), (24, 1), (28, 3)])])
      (P₆ := [(1 / 15, [(3, 1), (24, 1), (28, 3)])])
      (P₇ := [(-1 / 10, [(3, 1), (24, 1), (28, 3)]), (1 / 6, [(3, 1), (24, 1), (28, 1)])])
      (P₈ := [(1 / 15, [(3, 1), (24, 1), (28, 3)])])
      (P₉ := [(1 / 15, [(3, 1), (24, 1), (28, 3)])])
      (P₁₀ := [(-1 / 10, [(3, 1), (24, 1), (28, 3)]), (1 / 6, [(3, 1), (24, 1), (28, 1)])])
      (P₁₁ := [(1 / 15, [(3, 1), (24, 1), (28, 3)])])
      (P₁₂ := [(1 / 15, [(3, 1), (24, 1), (28, 3)])])
      (P₁₃ := [(-1 / 10, [(3, 1), (24, 1), (28, 3)]), (-1 / 6, [(3, 1), (24, 1), (28, 1)]),
        (1 / 3, [(3, 1), (28, 1)])])
      (P₁₄ := [(-1 / 10, [(3, 1), (24, 1), (28, 3)]), (1 / 6, [(3, 1), (24, 1), (28, 1)])])
      (P₁₅ := [(-1 / 10, [(3, 1), (24, 1), (28, 3)]), (1 / 6, [(3, 1), (24, 1), (28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:533 ADR11.rootingDist5_2_7”. -/
theorem rootingDist5_2_7 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {3,
    4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X34 := exp (-τ.length {3, 4})
    u τ 1 = 2 / 5 * X01 * X34 - 2 / 3 * X01 - 2 / 3 * X34 + 1 ∧
    u τ 2 = -4 / 15 * X01 * X34 + 1 / 3 * X34 ∧
    u τ 3 = -4 / 15 * X01 * X34 + 1 / 3 * X34 ∧
    u τ 4 = -4 / 15 * X01 * X34 + 1 / 3 * X01 ∧
    u τ 5 = 1 / 15 * X01 * X34 ∧
    u τ 6 = 1 / 15 * X01 * X34 ∧
    u τ 7 = 1 / 15 * X01 * X34 ∧
    u τ 8 = 1 / 15 * X01 * X34 ∧
    u τ 9 = 1 / 15 * X01 * X34 ∧
    u τ 10 = 1 / 15 * X01 * X34 ∧
    u τ 11 = 1 / 15 * X01 * X34 ∧
    u τ 12 = 1 / 15 * X01 * X34 ∧
    u τ 13 = -4 / 15 * X01 * X34 + 1 / 3 * X01 ∧
    u τ 14 = 1 / 15 * X01 * X34 ∧
    u τ 15 = 1 / 15 * X01 * X34 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 3 [.leaf 0, .leaf 1], .node 24 [.leaf 3, .leaf 4], .leaf 2])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(2 / 5, [(3, 1), (24, 1)]), (-2 / 3, [(3, 1)]), (-2 / 3, [(24, 1)]), (1, [])])
      (P₂ := [(-4 / 15, [(3, 1), (24, 1)]), (1 / 3, [(24, 1)])])
      (P₃ := [(-4 / 15, [(3, 1), (24, 1)]), (1 / 3, [(24, 1)])])
      (P₄ := [(-4 / 15, [(3, 1), (24, 1)]), (1 / 3, [(3, 1)])])
      (P₅ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₆ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₇ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₈ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₉ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₁₀ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₁₁ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₁₂ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₁₃ := [(-4 / 15, [(3, 1), (24, 1)]), (1 / 3, [(3, 1)])])
      (P₁₄ := [(1 / 15, [(3, 1), (24, 1)])])
      (P₁₅ := [(1 / 15, [(3, 1), (24, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:572 ADR11.rootingDist5_2_8”. -/
theorem rootingDist5_2_8 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2}}) :
    let X01 := exp (-τ.length {0, 1})
    let X012 := exp (-τ.length {0, 1, 2})
    u τ 1 = 1 / 15 * X01 * X012 ^ 3 + 1 / 3 * X01 * X012 - 2 / 3 * X01 - 2 / 3 * X012 + 1 ∧
    u τ 2 = -1 / 10 * X01 * X012 ^ 3 - 1 / 6 * X01 * X012 + 1 / 3 * X012 ∧
    u τ 3 = -1 / 10 * X01 * X012 ^ 3 - 1 / 6 * X01 * X012 + 1 / 3 * X012 ∧
    u τ 4 = 1 / 15 * X01 * X012 ^ 3 - 1 / 3 * X01 * X012 + 1 / 3 * X01 ∧
    u τ 5 = -1 / 10 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 6 = -1 / 10 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 7 = 1 / 15 * X01 * X012 ^ 3 ∧
    u τ 8 = 1 / 15 * X01 * X012 ^ 3 ∧
    u τ 9 = -1 / 10 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 10 = 1 / 15 * X01 * X012 ^ 3 ∧
    u τ 11 = 1 / 15 * X01 * X012 ^ 3 ∧
    u τ 12 = -1 / 10 * X01 * X012 ^ 3 + 1 / 6 * X01 * X012 ∧
    u τ 13 = 1 / 15 * X01 * X012 ^ 3 - 1 / 3 * X01 * X012 + 1 / 3 * X01 ∧
    u τ 14 = 1 / 15 * X01 * X012 ^ 3 ∧
    u τ 15 = 1 / 15 * X01 * X012 ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 7 [.node 3 [.leaf 0, .leaf 1], .leaf 2], .leaf 3, .leaf 4])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [(3, 1), (7, 3)]), (1 / 3, [(3, 1), (7, 1)]), (-2 / 3, [(3, 1)]),
        (-2 / 3, [(7, 1)]), (1, [])])
      (P₂ := [(-1 / 10, [(3, 1), (7, 3)]), (-1 / 6, [(3, 1), (7, 1)]), (1 / 3, [(7, 1)])])
      (P₃ := [(-1 / 10, [(3, 1), (7, 3)]), (-1 / 6, [(3, 1), (7, 1)]), (1 / 3, [(7, 1)])])
      (P₄ := [(1 / 15, [(3, 1), (7, 3)]), (-1 / 3, [(3, 1), (7, 1)]), (1 / 3, [(3, 1)])])
      (P₅ := [(-1 / 10, [(3, 1), (7, 3)]), (1 / 6, [(3, 1), (7, 1)])])
      (P₆ := [(-1 / 10, [(3, 1), (7, 3)]), (1 / 6, [(3, 1), (7, 1)])])
      (P₇ := [(1 / 15, [(3, 1), (7, 3)])])
      (P₈ := [(1 / 15, [(3, 1), (7, 3)])])
      (P₉ := [(-1 / 10, [(3, 1), (7, 3)]), (1 / 6, [(3, 1), (7, 1)])])
      (P₁₀ := [(1 / 15, [(3, 1), (7, 3)])])
      (P₁₁ := [(1 / 15, [(3, 1), (7, 3)])])
      (P₁₂ := [(-1 / 10, [(3, 1), (7, 3)]), (1 / 6, [(3, 1), (7, 1)])])
      (P₁₃ := [(1 / 15, [(3, 1), (7, 3)]), (-1 / 3, [(3, 1), (7, 1)]), (1 / 3, [(3, 1)])])
      (P₁₄ := [(1 / 15, [(3, 1), (7, 3)])])
      (P₁₅ := [(1 / 15, [(3, 1), (7, 3)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:612 ADR11.rootingDist5_2_9”. -/
theorem rootingDist5_2_9 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{3, 4}, {2, 3,
    4}}) :
    let X34 := exp (-τ.length {3, 4})
    let X234 := exp (-τ.length {2, 3, 4})
    u τ 1 = 1 / 15 * X34 * X234 ^ 3 + 1 / 3 * X34 * X234 - 2 / 3 * X34 - 2 / 3 * X234 + 1 ∧
    u τ 2 = 1 / 15 * X34 * X234 ^ 3 - 1 / 3 * X34 * X234 + 1 / 3 * X34 ∧
    u τ 3 = 1 / 15 * X34 * X234 ^ 3 - 1 / 3 * X34 * X234 + 1 / 3 * X34 ∧
    u τ 4 = -1 / 10 * X34 * X234 ^ 3 - 1 / 6 * X34 * X234 + 1 / 3 * X234 ∧
    u τ 5 = 1 / 15 * X34 * X234 ^ 3 ∧
    u τ 6 = 1 / 15 * X34 * X234 ^ 3 ∧
    u τ 7 = -1 / 10 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 8 = 1 / 15 * X34 * X234 ^ 3 ∧
    u τ 9 = 1 / 15 * X34 * X234 ^ 3 ∧
    u τ 10 = -1 / 10 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 11 = 1 / 15 * X34 * X234 ^ 3 ∧
    u τ 12 = 1 / 15 * X34 * X234 ^ 3 ∧
    u τ 13 = -1 / 10 * X34 * X234 ^ 3 - 1 / 6 * X34 * X234 + 1 / 3 * X234 ∧
    u τ 14 = -1 / 10 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 ∧
    u τ 15 = -1 / 10 * X34 * X234 ^ 3 + 1 / 6 * X34 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 28 [.node 24 [.leaf 3, .leaf 4], .leaf 2], .leaf 0, .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [(24, 1), (28, 3)]), (1 / 3, [(24, 1), (28, 1)]), (-2 / 3, [(24, 1)]),
        (-2 / 3, [(28, 1)]), (1, [])])
      (P₂ := [(1 / 15, [(24, 1), (28, 3)]), (-1 / 3, [(24, 1), (28, 1)]), (1 / 3, [(24, 1)])])
      (P₃ := [(1 / 15, [(24, 1), (28, 3)]), (-1 / 3, [(24, 1), (28, 1)]), (1 / 3, [(24, 1)])])
      (P₄ := [(-1 / 10, [(24, 1), (28, 3)]), (-1 / 6, [(24, 1), (28, 1)]), (1 / 3, [(28, 1)])])
      (P₅ := [(1 / 15, [(24, 1), (28, 3)])])
      (P₆ := [(1 / 15, [(24, 1), (28, 3)])])
      (P₇ := [(-1 / 10, [(24, 1), (28, 3)]), (1 / 6, [(24, 1), (28, 1)])])
      (P₈ := [(1 / 15, [(24, 1), (28, 3)])])
      (P₉ := [(1 / 15, [(24, 1), (28, 3)])])
      (P₁₀ := [(-1 / 10, [(24, 1), (28, 3)]), (1 / 6, [(24, 1), (28, 1)])])
      (P₁₁ := [(1 / 15, [(24, 1), (28, 3)])])
      (P₁₂ := [(1 / 15, [(24, 1), (28, 3)])])
      (P₁₃ := [(-1 / 10, [(24, 1), (28, 3)]), (-1 / 6, [(24, 1), (28, 1)]), (1 / 3, [(28, 1)])])
      (P₁₄ := [(-1 / 10, [(24, 1), (28, 3)]), (1 / 6, [(24, 1), (28, 1)])])
      (P₁₅ := [(-1 / 10, [(24, 1), (28, 3)]), (1 / 6, [(24, 1), (28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:652 ADR11.rootingDist5_1_0”. -/
theorem rootingDist5_1_0 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}}) :
    let X01 := exp (-τ.length {0, 1})
    u τ 1 = -4 / 15 * X01 + 1 / 3 ∧
    u τ 2 = -4 / 15 * X01 + 1 / 3 ∧
    u τ 3 = -4 / 15 * X01 + 1 / 3 ∧
    u τ 4 = 1 / 15 * X01 ∧
    u τ 5 = 1 / 15 * X01 ∧
    u τ 6 = 1 / 15 * X01 ∧
    u τ 7 = 1 / 15 * X01 ∧
    u τ 8 = 1 / 15 * X01 ∧
    u τ 9 = 1 / 15 * X01 ∧
    u τ 10 = 1 / 15 * X01 ∧
    u τ 11 = 1 / 15 * X01 ∧
    u τ 12 = 1 / 15 * X01 ∧
    u τ 13 = 1 / 15 * X01 ∧
    u τ 14 = 1 / 15 * X01 ∧
    u τ 15 = 1 / 15 * X01 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 3 [.leaf 0, .leaf 1], .leaf 2, .leaf 3, .leaf 4])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-4 / 15, [(3, 1)]), (1 / 3, [])])
      (P₂ := [(-4 / 15, [(3, 1)]), (1 / 3, [])])
      (P₃ := [(-4 / 15, [(3, 1)]), (1 / 3, [])])
      (P₄ := [(1 / 15, [(3, 1)])])
      (P₅ := [(1 / 15, [(3, 1)])])
      (P₆ := [(1 / 15, [(3, 1)])])
      (P₇ := [(1 / 15, [(3, 1)])])
      (P₈ := [(1 / 15, [(3, 1)])])
      (P₉ := [(1 / 15, [(3, 1)])])
      (P₁₀ := [(1 / 15, [(3, 1)])])
      (P₁₁ := [(1 / 15, [(3, 1)])])
      (P₁₂ := [(1 / 15, [(3, 1)])])
      (P₁₃ := [(1 / 15, [(3, 1)])])
      (P₁₄ := [(1 / 15, [(3, 1)])])
      (P₁₅ := [(1 / 15, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:690 ADR11.rootingDist5_1_1”. -/
theorem rootingDist5_1_1 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{2, 3, 4}}) :
    let X234 := exp (-τ.length {2, 3, 4})
    u τ 1 = 1 / 15 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 2 = 1 / 15 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 3 = 1 / 15 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 4 = -1 / 10 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 5 = 1 / 15 * X234 ^ 3 ∧
    u τ 6 = 1 / 15 * X234 ^ 3 ∧
    u τ 7 = -1 / 10 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 8 = 1 / 15 * X234 ^ 3 ∧
    u τ 9 = 1 / 15 * X234 ^ 3 ∧
    u τ 10 = -1 / 10 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 11 = 1 / 15 * X234 ^ 3 ∧
    u τ 12 = 1 / 15 * X234 ^ 3 ∧
    u τ 13 = -1 / 10 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 14 = -1 / 10 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 15 = -1 / 10 * X234 ^ 3 + 1 / 6 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 28 [.leaf 2, .leaf 3, .leaf 4], .leaf 0, .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₂ := [(1 / 15, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₃ := [(1 / 15, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₄ := [(-1 / 10, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₅ := [(1 / 15, [(28, 3)])])
      (P₆ := [(1 / 15, [(28, 3)])])
      (P₇ := [(-1 / 10, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₈ := [(1 / 15, [(28, 3)])])
      (P₉ := [(1 / 15, [(28, 3)])])
      (P₁₀ := [(-1 / 10, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₁ := [(1 / 15, [(28, 3)])])
      (P₁₂ := [(1 / 15, [(28, 3)])])
      (P₁₃ := [(-1 / 10, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₄ := [(-1 / 10, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₅ := [(-1 / 10, [(28, 3)]), (1 / 6, [(28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:728 ADR11.rootingDist5_1_2”. -/
theorem rootingDist5_1_2 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {2, 3,
    4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X234 := exp (-τ.length {2, 3, 4})
    u τ 1 = 1 / 15 * X01 * X234 ^ 3 - 1 / 3 * X01 * X234 + 1 / 3 ∧
    u τ 2 = 1 / 15 * X01 * X234 ^ 3 - 1 / 3 * X01 * X234 + 1 / 3 ∧
    u τ 3 = 1 / 15 * X01 * X234 ^ 3 - 1 / 3 * X01 * X234 + 1 / 3 ∧
    u τ 4 = -1 / 10 * X01 * X234 ^ 3 + 1 / 6 * X01 * X234 ∧
    u τ 5 = 1 / 15 * X01 * X234 ^ 3 ∧
    u τ 6 = 1 / 15 * X01 * X234 ^ 3 ∧
    u τ 7 = -1 / 10 * X01 * X234 ^ 3 + 1 / 6 * X01 * X234 ∧
    u τ 8 = 1 / 15 * X01 * X234 ^ 3 ∧
    u τ 9 = 1 / 15 * X01 * X234 ^ 3 ∧
    u τ 10 = -1 / 10 * X01 * X234 ^ 3 + 1 / 6 * X01 * X234 ∧
    u τ 11 = 1 / 15 * X01 * X234 ^ 3 ∧
    u τ 12 = 1 / 15 * X01 * X234 ^ 3 ∧
    u τ 13 = -1 / 10 * X01 * X234 ^ 3 + 1 / 6 * X01 * X234 ∧
    u τ 14 = -1 / 10 * X01 * X234 ^ 3 + 1 / 6 * X01 * X234 ∧
    u τ 15 = -1 / 10 * X01 * X234 ^ 3 + 1 / 6 * X01 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 3 [.leaf 0, .leaf 1], .node 28 [.leaf 2, .leaf 3, .leaf 4]])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [(3, 1), (28, 3)]), (-1 / 3, [(3, 1), (28, 1)]), (1 / 3, [])])
      (P₂ := [(1 / 15, [(3, 1), (28, 3)]), (-1 / 3, [(3, 1), (28, 1)]), (1 / 3, [])])
      (P₃ := [(1 / 15, [(3, 1), (28, 3)]), (-1 / 3, [(3, 1), (28, 1)]), (1 / 3, [])])
      (P₄ := [(-1 / 10, [(3, 1), (28, 3)]), (1 / 6, [(3, 1), (28, 1)])])
      (P₅ := [(1 / 15, [(3, 1), (28, 3)])])
      (P₆ := [(1 / 15, [(3, 1), (28, 3)])])
      (P₇ := [(-1 / 10, [(3, 1), (28, 3)]), (1 / 6, [(3, 1), (28, 1)])])
      (P₈ := [(1 / 15, [(3, 1), (28, 3)])])
      (P₉ := [(1 / 15, [(3, 1), (28, 3)])])
      (P₁₀ := [(-1 / 10, [(3, 1), (28, 3)]), (1 / 6, [(3, 1), (28, 1)])])
      (P₁₁ := [(1 / 15, [(3, 1), (28, 3)])])
      (P₁₂ := [(1 / 15, [(3, 1), (28, 3)])])
      (P₁₃ := [(-1 / 10, [(3, 1), (28, 3)]), (1 / 6, [(3, 1), (28, 1)])])
      (P₁₄ := [(-1 / 10, [(3, 1), (28, 3)]), (1 / 6, [(3, 1), (28, 1)])])
      (P₁₅ := [(-1 / 10, [(3, 1), (28, 3)]), (1 / 6, [(3, 1), (28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:767 ADR11.rootingDist5_1_3”. -/
theorem rootingDist5_1_3 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{2, 3, 4}, {1,
    2, 3, 4}}) :
    let X234 := exp (-τ.length {2, 3, 4})
    let X1234 := exp (-τ.length {1, 2, 3, 4})
    u τ 1 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 2 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 3 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 4 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 - 1 / 9 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 5 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 6 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 7 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 - 1 / 9 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 8 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 9 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 10 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 - 1 / 9 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 11 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 12 = 1 / 90 * X234 ^ 3 * X1234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 13 = -2 / 45 * X234 ^ 3 * X1234 ^ 6 - 1 / 18 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 14 = -2 / 45 * X234 ^ 3 * X1234 ^ 6 - 1 / 18 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 15 = -2 / 45 * X234 ^ 3 * X1234 ^ 6 - 1 / 18 * X234 ^ 3 + 1 / 6 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 30 [.node 28 [.leaf 2, .leaf 3, .leaf 4], .leaf 1], .leaf 0])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₂ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₃ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₄ := [(1 / 90, [(28, 3), (30, 6)]), (-1 / 9, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₅ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)])])
      (P₆ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)])])
      (P₇ := [(1 / 90, [(28, 3), (30, 6)]), (-1 / 9, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₈ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)])])
      (P₉ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)])])
      (P₁₀ := [(1 / 90, [(28, 3), (30, 6)]), (-1 / 9, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₁ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)])])
      (P₁₂ := [(1 / 90, [(28, 3), (30, 6)]), (1 / 18, [(28, 3)])])
      (P₁₃ := [(-2 / 45, [(28, 3), (30, 6)]), (-1 / 18, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₄ := [(-2 / 45, [(28, 3), (30, 6)]), (-1 / 18, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₅ := [(-2 / 45, [(28, 3), (30, 6)]), (-1 / 18, [(28, 3)]), (1 / 6, [(28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:806 ADR11.rootingDist5_1_4”. -/
theorem rootingDist5_1_4 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{2, 3, 4}, {0,
    2, 3, 4}}) :
    let X234 := exp (-τ.length {2, 3, 4})
    let X0234 := exp (-τ.length {0, 2, 3, 4})
    u τ 1 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 2 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 3 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 - 1 / 3 * X234 + 1 / 3 ∧
    u τ 4 = -2 / 45 * X234 ^ 3 * X0234 ^ 6 - 1 / 18 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 5 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 6 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 7 = -2 / 45 * X234 ^ 3 * X0234 ^ 6 - 1 / 18 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 8 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 9 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 10 = -2 / 45 * X234 ^ 3 * X0234 ^ 6 - 1 / 18 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 11 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 12 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 + 1 / 18 * X234 ^ 3 ∧
    u τ 13 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 - 1 / 9 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 14 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 - 1 / 9 * X234 ^ 3 + 1 / 6 * X234 ∧
    u τ 15 = 1 / 90 * X234 ^ 3 * X0234 ^ 6 - 1 / 9 * X234 ^ 3 + 1 / 6 * X234 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 29 [.node 28 [.leaf 2, .leaf 3, .leaf 4], .leaf 0], .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₂ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₃ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)]), (-1 / 3, [(28, 1)]), (1 / 3, [])])
      (P₄ := [(-2 / 45, [(28, 3), (29, 6)]), (-1 / 18, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₅ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)])])
      (P₆ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)])])
      (P₇ := [(-2 / 45, [(28, 3), (29, 6)]), (-1 / 18, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₈ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)])])
      (P₉ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)])])
      (P₁₀ := [(-2 / 45, [(28, 3), (29, 6)]), (-1 / 18, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₁ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)])])
      (P₁₂ := [(1 / 90, [(28, 3), (29, 6)]), (1 / 18, [(28, 3)])])
      (P₁₃ := [(1 / 90, [(28, 3), (29, 6)]), (-1 / 9, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₄ := [(1 / 90, [(28, 3), (29, 6)]), (-1 / 9, [(28, 3)]), (1 / 6, [(28, 1)])])
      (P₁₅ := [(1 / 90, [(28, 3), (29, 6)]), (-1 / 9, [(28, 3)]), (1 / 6, [(28, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:845 ADR11.rootingDist5_1_5”. -/
theorem rootingDist5_1_5 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    3, 4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X0134 := exp (-τ.length {0, 1, 3, 4})
    u τ 1 = -2 / 45 * X01 * X0134 ^ 6 - 2 / 9 * X01 + 1 / 3 ∧
    u τ 2 = 1 / 90 * X01 * X0134 ^ 6 - 5 / 18 * X01 + 1 / 3 ∧
    u τ 3 = 1 / 90 * X01 * X0134 ^ 6 - 5 / 18 * X01 + 1 / 3 ∧
    u τ 4 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 5 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 6 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 7 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 8 = -2 / 45 * X01 * X0134 ^ 6 + 1 / 9 * X01 ∧
    u τ 9 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 10 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 11 = -2 / 45 * X01 * X0134 ^ 6 + 1 / 9 * X01 ∧
    u τ 12 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 13 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 14 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 ∧
    u τ 15 = 1 / 90 * X01 * X0134 ^ 6 + 1 / 18 * X01 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 27 [.node 3 [.leaf 0, .leaf 1], .leaf 3, .leaf 4], .leaf 2])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 45, [(3, 1), (27, 6)]), (-2 / 9, [(3, 1)]), (1 / 3, [])])
      (P₂ := [(1 / 90, [(3, 1), (27, 6)]), (-5 / 18, [(3, 1)]), (1 / 3, [])])
      (P₃ := [(1 / 90, [(3, 1), (27, 6)]), (-5 / 18, [(3, 1)]), (1 / 3, [])])
      (P₄ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₅ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₆ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₇ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₈ := [(-2 / 45, [(3, 1), (27, 6)]), (1 / 9, [(3, 1)])])
      (P₉ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₁₀ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₁₁ := [(-2 / 45, [(3, 1), (27, 6)]), (1 / 9, [(3, 1)])])
      (P₁₂ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₁₃ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₁₄ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
      (P₁₅ := [(1 / 90, [(3, 1), (27, 6)]), (1 / 18, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:884 ADR11.rootingDist5_1_6”. -/
theorem rootingDist5_1_6 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2, 4}}) :
    let X01 := exp (-τ.length {0, 1})
    let X0124 := exp (-τ.length {0, 1, 2, 4})
    u τ 1 = 1 / 90 * X01 * X0124 ^ 6 - 5 / 18 * X01 + 1 / 3 ∧
    u τ 2 = -2 / 45 * X01 * X0124 ^ 6 - 2 / 9 * X01 + 1 / 3 ∧
    u τ 3 = 1 / 90 * X01 * X0124 ^ 6 - 5 / 18 * X01 + 1 / 3 ∧
    u τ 4 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 5 = -2 / 45 * X01 * X0124 ^ 6 + 1 / 9 * X01 ∧
    u τ 6 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 7 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 8 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 9 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 10 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 11 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 12 = -2 / 45 * X01 * X0124 ^ 6 + 1 / 9 * X01 ∧
    u τ 13 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 14 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 ∧
    u τ 15 = 1 / 90 * X01 * X0124 ^ 6 + 1 / 18 * X01 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 23 [.node 3 [.leaf 0, .leaf 1], .leaf 2, .leaf 4], .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(3, 1), (23, 6)]), (-5 / 18, [(3, 1)]), (1 / 3, [])])
      (P₂ := [(-2 / 45, [(3, 1), (23, 6)]), (-2 / 9, [(3, 1)]), (1 / 3, [])])
      (P₃ := [(1 / 90, [(3, 1), (23, 6)]), (-5 / 18, [(3, 1)]), (1 / 3, [])])
      (P₄ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₅ := [(-2 / 45, [(3, 1), (23, 6)]), (1 / 9, [(3, 1)])])
      (P₆ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₇ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₈ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₉ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₁₀ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₁₁ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₁₂ := [(-2 / 45, [(3, 1), (23, 6)]), (1 / 9, [(3, 1)])])
      (P₁₃ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₁₄ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
      (P₁₅ := [(1 / 90, [(3, 1), (23, 6)]), (1 / 18, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:923 ADR11.rootingDist5_1_7”. -/
theorem rootingDist5_1_7 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1}, {0, 1,
    2, 3}}) :
    let X01 := exp (-τ.length {0, 1})
    let X0123 := exp (-τ.length {0, 1, 2, 3})
    u τ 1 = 1 / 90 * X01 * X0123 ^ 6 - 5 / 18 * X01 + 1 / 3 ∧
    u τ 2 = 1 / 90 * X01 * X0123 ^ 6 - 5 / 18 * X01 + 1 / 3 ∧
    u τ 3 = -2 / 45 * X01 * X0123 ^ 6 - 2 / 9 * X01 + 1 / 3 ∧
    u τ 4 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 5 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 6 = -2 / 45 * X01 * X0123 ^ 6 + 1 / 9 * X01 ∧
    u τ 7 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 8 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 9 = -2 / 45 * X01 * X0123 ^ 6 + 1 / 9 * X01 ∧
    u τ 10 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 11 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 12 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 13 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 14 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 ∧
    u τ 15 = 1 / 90 * X01 * X0123 ^ 6 + 1 / 18 * X01 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 15 [.node 3 [.leaf 0, .leaf 1], .leaf 2, .leaf 3], .leaf 4])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(3, 1), (15, 6)]), (-5 / 18, [(3, 1)]), (1 / 3, [])])
      (P₂ := [(1 / 90, [(3, 1), (15, 6)]), (-5 / 18, [(3, 1)]), (1 / 3, [])])
      (P₃ := [(-2 / 45, [(3, 1), (15, 6)]), (-2 / 9, [(3, 1)]), (1 / 3, [])])
      (P₄ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₅ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₆ := [(-2 / 45, [(3, 1), (15, 6)]), (1 / 9, [(3, 1)])])
      (P₇ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₈ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₉ := [(-2 / 45, [(3, 1), (15, 6)]), (1 / 9, [(3, 1)])])
      (P₁₀ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₁₁ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₁₂ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₁₃ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₁₄ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
      (P₁₅ := [(1 / 90, [(3, 1), (15, 6)]), (1 / 18, [(3, 1)])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:962 ADR11.rootingDist5_0_0”. -/
theorem rootingDist5_0_0 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf ∅) :
    u τ 1 = 1 / 15 ∧
    u τ 2 = 1 / 15 ∧
    u τ 3 = 1 / 15 ∧
    u τ 4 = 1 / 15 ∧
    u τ 5 = 1 / 15 ∧
    u τ 6 = 1 / 15 ∧
    u τ 7 = 1 / 15 ∧
    u τ 8 = 1 / 15 ∧
    u τ 9 = 1 / 15 ∧
    u τ 10 = 1 / 15 ∧
    u τ 11 = 1 / 15 ∧
    u τ 12 = 1 / 15 ∧
    u τ 13 = 1 / 15 ∧
    u τ 14 = 1 / 15 ∧
    u τ 15 = 1 / 15 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 15, [])])
      (P₂ := [(1 / 15, [])])
      (P₃ := [(1 / 15, [])])
      (P₄ := [(1 / 15, [])])
      (P₅ := [(1 / 15, [])])
      (P₆ := [(1 / 15, [])])
      (P₇ := [(1 / 15, [])])
      (P₈ := [(1 / 15, [])])
      (P₉ := [(1 / 15, [])])
      (P₁₀ := [(1 / 15, [])])
      (P₁₁ := [(1 / 15, [])])
      (P₁₂ := [(1 / 15, [])])
      (P₁₃ := [(1 / 15, [])])
      (P₁₄ := [(1 / 15, [])])
      (P₁₅ := [(1 / 15, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:999 ADR11.rootingDist5_0_1”. -/
theorem rootingDist5_0_1 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{1, 2, 3, 4}}) :
    let X1234 := exp (-τ.length {1, 2, 3, 4})
    u τ 1 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 2 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 3 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 4 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 5 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 6 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 7 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 8 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 9 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 10 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 11 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 12 = 1 / 90 * X1234 ^ 6 + 1 / 18 ∧
    u τ 13 = -2 / 45 * X1234 ^ 6 + 1 / 9 ∧
    u τ 14 = -2 / 45 * X1234 ^ 6 + 1 / 9 ∧
    u τ 15 = -2 / 45 * X1234 ^ 6 + 1 / 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 30 [.leaf 1, .leaf 2, .leaf 3, .leaf 4], .leaf 0])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₂ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₃ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₄ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₅ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₆ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₇ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₈ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₉ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₁₀ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₁₁ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₁₂ := [(1 / 90, [(30, 6)]), (1 / 18, [])])
      (P₁₃ := [(-2 / 45, [(30, 6)]), (1 / 9, [])])
      (P₁₄ := [(-2 / 45, [(30, 6)]), (1 / 9, [])])
      (P₁₅ := [(-2 / 45, [(30, 6)]), (1 / 9, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:1037 ADR11.rootingDist5_0_2”. -/
theorem rootingDist5_0_2 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 2, 3, 4}}) :
    let X0234 := exp (-τ.length {0, 2, 3, 4})
    u τ 1 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 2 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 3 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 4 = -2 / 45 * X0234 ^ 6 + 1 / 9 ∧
    u τ 5 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 6 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 7 = -2 / 45 * X0234 ^ 6 + 1 / 9 ∧
    u τ 8 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 9 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 10 = -2 / 45 * X0234 ^ 6 + 1 / 9 ∧
    u τ 11 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 12 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 13 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 14 = 1 / 90 * X0234 ^ 6 + 1 / 18 ∧
    u τ 15 = 1 / 90 * X0234 ^ 6 + 1 / 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 29 [.leaf 0, .leaf 2, .leaf 3, .leaf 4], .leaf 1])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₂ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₃ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₄ := [(-2 / 45, [(29, 6)]), (1 / 9, [])])
      (P₅ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₆ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₇ := [(-2 / 45, [(29, 6)]), (1 / 9, [])])
      (P₈ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₉ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₁₀ := [(-2 / 45, [(29, 6)]), (1 / 9, [])])
      (P₁₁ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₁₂ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₁₃ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₁₄ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
      (P₁₅ := [(1 / 90, [(29, 6)]), (1 / 18, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:1075 ADR11.rootingDist5_0_3”. -/
theorem rootingDist5_0_3 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1, 3, 4}}) :
    let X0134 := exp (-τ.length {0, 1, 3, 4})
    u τ 1 = -2 / 45 * X0134 ^ 6 + 1 / 9 ∧
    u τ 2 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 3 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 4 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 5 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 6 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 7 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 8 = -2 / 45 * X0134 ^ 6 + 1 / 9 ∧
    u τ 9 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 10 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 11 = -2 / 45 * X0134 ^ 6 + 1 / 9 ∧
    u τ 12 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 13 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 14 = 1 / 90 * X0134 ^ 6 + 1 / 18 ∧
    u τ 15 = 1 / 90 * X0134 ^ 6 + 1 / 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 27 [.leaf 0, .leaf 1, .leaf 3, .leaf 4], .leaf 2])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(-2 / 45, [(27, 6)]), (1 / 9, [])])
      (P₂ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₃ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₄ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₅ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₆ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₇ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₈ := [(-2 / 45, [(27, 6)]), (1 / 9, [])])
      (P₉ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₁₀ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₁₁ := [(-2 / 45, [(27, 6)]), (1 / 9, [])])
      (P₁₂ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₁₃ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₁₄ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
      (P₁₅ := [(1 / 90, [(27, 6)]), (1 / 18, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:1113 ADR11.rootingDist5_0_4”. -/
theorem rootingDist5_0_4 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1, 2, 4}}) :
    let X0124 := exp (-τ.length {0, 1, 2, 4})
    u τ 1 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 2 = -2 / 45 * X0124 ^ 6 + 1 / 9 ∧
    u τ 3 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 4 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 5 = -2 / 45 * X0124 ^ 6 + 1 / 9 ∧
    u τ 6 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 7 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 8 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 9 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 10 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 11 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 12 = -2 / 45 * X0124 ^ 6 + 1 / 9 ∧
    u τ 13 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 14 = 1 / 90 * X0124 ^ 6 + 1 / 18 ∧
    u τ 15 = 1 / 90 * X0124 ^ 6 + 1 / 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 23 [.leaf 0, .leaf 1, .leaf 2, .leaf 4], .leaf 3])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₂ := [(-2 / 45, [(23, 6)]), (1 / 9, [])])
      (P₃ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₄ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₅ := [(-2 / 45, [(23, 6)]), (1 / 9, [])])
      (P₆ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₇ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₈ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₉ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₁₀ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₁₁ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₁₂ := [(-2 / 45, [(23, 6)]), (1 / 9, [])])
      (P₁₃ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₁₄ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
      (P₁₅ := [(1 / 90, [(23, 6)]), (1 / 18, [])])
  root_finish

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Statements.lean:1151 ADR11.rootingDist5_0_5”. -/
theorem rootingDist5_0_5 (τ : SpeciesTree (Fin 5)) (hτ : τ.clusters = hierarchyOf {{0, 1, 2, 3}}) :
    let X0123 := exp (-τ.length {0, 1, 2, 3})
    u τ 1 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 2 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 3 = -2 / 45 * X0123 ^ 6 + 1 / 9 ∧
    u τ 4 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 5 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 6 = -2 / 45 * X0123 ^ 6 + 1 / 9 ∧
    u τ 7 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 8 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 9 = -2 / 45 * X0123 ^ 6 + 1 / 9 ∧
    u τ 10 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 11 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 12 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 13 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 14 = 1 / 90 * X0123 ^ 6 + 1 / 18 ∧
    u τ 15 = 1 / 90 * X0123 ^ 6 + 1 / 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    root_u5 τ hτ (.node 31 [.node 15 [.leaf 0, .leaf 1, .leaf 2, .leaf 3], .leaf 4])
      (by decide +kernel) rfl (by decide +kernel)
      (P₁ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₂ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₃ := [(-2 / 45, [(15, 6)]), (1 / 9, [])])
      (P₄ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₅ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₆ := [(-2 / 45, [(15, 6)]), (1 / 9, [])])
      (P₇ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₈ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₉ := [(-2 / 45, [(15, 6)]), (1 / 9, [])])
      (P₁₀ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₁₁ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₁₂ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₁₃ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₁₄ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
      (P₁₅ := [(1 / 90, [(15, 6)]), (1 / 18, [])])
  root_finish

end Rhone.ADR11
