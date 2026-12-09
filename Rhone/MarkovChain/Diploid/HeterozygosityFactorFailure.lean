/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.DriftHeterozygosity
public import Rhone.MarkovChain.CanningsCountChain

/-! # The literal diploid heterozygosity factor fails for Moran and identity Cannings chains -/

@[expose] public section

namespace Rhone.MarkovChain

/-- Source: durrett2008, sec. 1.2, Thm 1.3, eq. (1.4), p. 7; durrett2008, sec. 8.2, pp. 322–323. -/
theorem moran_expect_het_ne_literal_factor_six :
    ¬ ((moran 6 1).expect (fun j => het 6 j) 3 = (1 - 1 / (2 * (6 : ℝ))) * het 6 3) := by
  intro h
  rw [moran_expect_het] at h
  norm_num [het] at h

noncomputable def identityCanningsModel (N : ℕ) : CanningsModel N Unit where
  w := fun _ => 1
  ν := fun _ _ => 1
  w_nonneg := fun _ => zero_le_one
  sum_w := by simp
  sum_ν := by simp
  exchangeable := by intro σ f; simp

/-- Source: durrett2008, sec. 1.2, Thm 1.3, eq. (1.4), p. 7; durrett2008, sec. 8.2, Lemma 8.1, pp.
322–323. -/
theorem identityCannings_expect_het_ne_literal_factor :
    ¬ ((identityCanningsModel 2).countKernel.expect (fun j => het 2 j) 1 =
      (1 - 1 / (2 * (2 : ℝ))) * het 2 1) := by
  intro h
  have : (identityCanningsModel 2).countKernel.expect (fun j => het 2 j) 1 = het 2 1 := by
    simp [CountKernel.expect, CanningsModel.countKernel, identityCanningsModel,
      Fin.sum_univ_succ, Finset.filter_eq']
  rw [this] at h
  norm_num [het] at h

end Rhone.MarkovChain
