/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
/-
Provenance:
  source: https://github.com/igor-kortchemski/random-trees-lean
  commit: 1117de92488e1d0b90872400b766f8a941944559
  path: BGW/Skorokhod/TimeChange.lean
  license: Apache-2.0
  authors: Igor Kortchemski
  bib: kortchemski2026_random_trees_lean
  declarations: Rhone.MarkovChain.External.RandomTrees.Skorokhod.TimeChange <- BGW.Skorokhod.TimeChange [https://github.com/igor-kortchemski/random-trees-lean/blob/1117de92488e1d0b90872400b766f8a941944559/BGW/Skorokhod/TimeChange.lean],
    Rhone.MarkovChain.External.RandomTrees.Skorokhod.TimeChange.abs_sub_le <- BGW.Skorokhod.TimeChange.abs_sub_le [https://github.com/igor-kortchemski/random-trees-lean/blob/1117de92488e1d0b90872400b766f8a941944559/BGW/Skorokhod/TimeChange.lean],
    Rhone.MarkovChain.External.RandomTrees.Skorokhod.TimeChange.apply_top <- BGW.Skorokhod.TimeChange.apply_top [https://github.com/igor-kortchemski/random-trees-lean/blob/1117de92488e1d0b90872400b766f8a941944559/BGW/Skorokhod/TimeChange.lean],
    Rhone.MarkovChain.External.RandomTrees.Skorokhod.TimeChange.apply_zero <- BGW.Skorokhod.TimeChange.apply_zero [https://github.com/igor-kortchemski/random-trees-lean/blob/1117de92488e1d0b90872400b766f8a941944559/BGW/Skorokhod/TimeChange.lean],
    Rhone.MarkovChain.External.RandomTrees.Skorokhod.TimeChange.iSup_abs_sub_symm <- BGW.Skorokhod.TimeChange.iSup_abs_sub_symm [https://github.com/igor-kortchemski/random-trees-lean/blob/1117de92488e1d0b90872400b766f8a941944559/BGW/Skorokhod/TimeChange.lean]
  changes: Wrap declarations in the Rhone external namespace and update the import path;
    shorten comments and adjust Lean linter syntax.
Source: kortchemski2026_random_trees_lean, BGW/Skorokhod/TimeChange.lean at https://github.com/igor-kortchemski/random-trees-lean/blob/1117de92488e1d0b90872400b766f8a941944559/BGW/Skorokhod/TimeChange.lean.
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # Skorokhod time changes on a compact interval -/

@[expose] public section

open Set

namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod

/-- Source: kortchemski2026_random_trees_lean, “BGW/Skorokhod/TimeChange.lean:26”. -/
abbrev TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T

variable {T : ℝ}

/-- Source: kortchemski2026_random_trees_lean, “BGW/Skorokhod/TimeChange.lean:31”. -/
theorem TimeChange.apply_zero (σ : TimeChange T) (hT : 0 ≤ T) :
    σ ⟨0, by simp [hT]⟩ = ⟨0, by simp [hT]⟩ := by
  apply Subtype.ext
  have hpre : (0 : ℝ) ≤ (σ.symm ⟨0, by simp [hT]⟩ : ℝ) :=
    (σ.symm ⟨0, by simp [hT]⟩).property.1
  have hpre' : (⟨0, by simp [hT]⟩ : Set.Icc (0 : ℝ) T) ≤ σ.symm ⟨0, by simp [hT]⟩ := by
    exact hpre
  have hmono := σ.monotone hpre'
  have hmono' : (σ ⟨0, by simp [hT]⟩ : ℝ) ≤ 0 := by
    exact (Subtype.coe_le_coe).2 (by simpa only [OrderIso.apply_symm_apply] using hmono)
  have hle : (σ ⟨0, by simp [hT]⟩ : ℝ) ≤ 0 := hmono'
  exact le_antisymm hle (σ ⟨0, by simp [hT]⟩).property.1

/-- Source: kortchemski2026_random_trees_lean, “BGW/Skorokhod/TimeChange.lean:45”. -/
theorem TimeChange.apply_top (σ : TimeChange T) (hT : 0 ≤ T) :
    σ ⟨T, by simp [hT]⟩ = ⟨T, by simp [hT]⟩ := by
  apply Subtype.ext
  have hpre : (σ.symm ⟨T, by simp [hT]⟩ : ℝ) ≤ T :=
    (σ.symm ⟨T, by simp [hT]⟩).property.2
  have hpre' : σ.symm ⟨T, by simp [hT]⟩ ≤ (⟨T, by simp [hT]⟩ : Set.Icc (0 : ℝ) T) := by
    exact hpre
  have hmono := σ.monotone hpre'
  have hmono' : T ≤ (σ ⟨T, by simp [hT]⟩ : ℝ) := by
    exact (Subtype.coe_le_coe).2 (by simpa only [OrderIso.apply_symm_apply] using hmono)
  have hle : T ≤ (σ ⟨T, by simp [hT]⟩ : ℝ) := hmono'
  exact le_antisymm (σ ⟨T, by simp [hT]⟩).property.2 hle

/-- Source: kortchemski2026_random_trees_lean, “BGW/Skorokhod/TimeChange.lean:59”. -/
theorem TimeChange.abs_sub_le (σ : TimeChange T) (_hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    |(σ t : ℝ) - t| ≤ T := by
  have ht := t.property
  have hσ := (σ t).property
  rw [abs_le]
  rcases ht with ⟨ht0, htT⟩
  rcases hσ with ⟨hσ0, hσT⟩
  constructor <;> linarith

/-- Source: kortchemski2026_random_trees_lean, “BGW/Skorokhod/TimeChange.lean:69”. -/
theorem TimeChange.iSup_abs_sub_symm (σ : TimeChange T) :
    (⨆ t : Set.Icc (0 : ℝ) T, |(σ.symm t : ℝ) - t|) =
      ⨆ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| := by
  calc
    (⨆ t : Set.Icc (0 : ℝ) T, |(σ.symm t : ℝ) - t|) =
        ⨆ t : Set.Icc (0 : ℝ) T, |(σ (σ.symm t) : ℝ) - σ.symm t| := by
          apply iSup_congr
          intro t
          rw [σ.apply_symm_apply]
          simp only [abs_sub_comm]
    _ = ⨆ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| := by
          exact Equiv.iSup_comp
            (g := fun t : Set.Icc (0 : ℝ) T => |(σ t : ℝ) - t|) σ.symm.toEquiv

end Rhone.MarkovChain.External.RandomTrees.Skorokhod
