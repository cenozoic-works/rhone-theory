/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.EffectiveSize
public import Rhone.MarkovChain.Moran

/-! # No scalar variance effective size for two isolated demes -/

@[expose] public section

namespace Rhone.MarkovChain

noncomputable def isolatedWfGlobalVar (i1 i2 : Fin 3) : ℝ :=
  ∑ j1 : Fin 3, ∑ j2 : Fin 3, wf 2 i1 j1 * wf 2 i2 j2 *
    (((j1 : ℝ) + j2) / 4 - ((i1 : ℝ) + i2) / 4) ^ 2

theorem isolatedWfGlobalVar_split :
    isolatedWfGlobalVar 0 2 = 0 ∧ isolatedWfGlobalVar 1 1 = 1 / 16 := by
  constructor <;>
  · simp [isolatedWfGlobalVar, wf, wfRow, binomRow, Fin.sum_univ_succ, Nat.choose]
    norm_num

/-- Source: durrett2008, sec. 4.4, pp. 143–144; durrett2008, sec. 4.6, p. 150. -/
theorem variance_effective_not_scalar_isolated_wf :
    ¬ ∃ Ne : ℝ, 0 < Ne ∧ ∀ i1 i2 : Fin 3, i1.val + i2.val = 2 →
      isolatedWfGlobalVar i1 i2 = (1 / 2) * (1 - 1 / 2) / (2 * Ne) := by
  rintro ⟨Ne, hNe, h⟩
  have h02 := h 0 2 (by simp)
  rw [isolatedWfGlobalVar_split.1] at h02
  have : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * Ne) := by positivity
  linarith

noncomputable def isolatedWfGlobalVarFour (i1 i2 : Fin 3) : ℝ :=
  ∑ j1 : Fin 5, ∑ j2 : Fin 5, binomRow 4 ((i1 : ℝ) / 2) j1 * binomRow 4 ((i2 : ℝ) / 2) j2 *
    (((j1 : ℝ) + j2) / 8 - ((i1 : ℝ) + i2) / 4) ^ 2

theorem isolatedWfGlobalVarFour_split :
    isolatedWfGlobalVarFour 0 2 = 0 ∧ isolatedWfGlobalVarFour 1 1 = 1 / 32 := by
  constructor <;>
  · simp [isolatedWfGlobalVarFour, binomRow, Fin.sum_univ_succ, Nat.choose]
    norm_num

/-- Source: durrett2008, sec. 4.4, pp. 143–144; durrett2008, sec. 4.6, p. 150. -/
theorem variance_effective_not_scalar_isolated_wf_varying :
    ¬ ∃ Ne : ℝ, 0 < Ne ∧ ∀ i1 i2 : Fin 3, i1.val + i2.val = 2 →
      isolatedWfGlobalVarFour i1 i2 = (1 / 2) * (1 - 1 / 2) / (2 * Ne) := by
  rintro ⟨Ne, hNe, h⟩
  have h02 := h 0 2 (by simp)
  rw [isolatedWfGlobalVarFour_split.1] at h02
  have : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * Ne) := by positivity
  linarith

noncomputable def isolatedMoranGlobalVar (i1 i2 : Fin 3) : ℝ :=
  ∑ j : Fin 3, (1 / 2) * moran 2 1 i1 j * (((j : ℝ) + i2) / 4 - ((i1 : ℝ) + i2) / 4) ^ 2 +
  ∑ j : Fin 3, (1 / 2) * moran 2 1 i2 j * (((i1 : ℝ) + j) / 4 - ((i1 : ℝ) + i2) / 4) ^ 2

theorem isolatedMoranGlobalVar_split :
    isolatedMoranGlobalVar 0 2 = 0 ∧ isolatedMoranGlobalVar 1 1 = 1 / 32 := by
  constructor <;>
  · simp [isolatedMoranGlobalVar, moran, moranRow, moranUp, moranDown, Fin.sum_univ_succ]
    norm_num

/-- Source: felsenstein_teg2019, sec. VI.8, p. 273, eq. (VI-55). -/
theorem variance_effective_not_scalar_isolated_moran :
    ¬ ∃ Ne : ℝ, 0 < Ne ∧ ∀ i1 i2 : Fin 3, i1.val + i2.val = 2 →
      isolatedMoranGlobalVar i1 i2 = (1 / 2) * (1 - 1 / 2) / (2 * Ne) := by
  rintro ⟨Ne, hNe, h⟩
  have h02 := h 0 2 (by simp)
  rw [isolatedMoranGlobalVar_split.1] at h02
  have : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * Ne) := by positivity
  linarith

end Rhone.MarkovChain
