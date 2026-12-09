/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.HeterozygosityFactorFailure

/-! # Census conventions for one neutral Moran replacement

One event chooses its parent and its death independently among all gene copies.
The two census conventions give different accidental agreements with
the diploid Wright–Fisher formula. -/

@[expose] public section

namespace Rhone.MarkovChain

/-- With the census measured in gene copies, the literal factor agrees at precisely four copies. -/
theorem moran_het_factor_copy_census_iff (n : ℕ) (hn : 0 < n) :
    1 - 2 / (n : ℝ) ^ 2 = 1 - 1 / (2 * (n : ℝ)) ↔ n = 4 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    have hc : (n : ℝ) * ((n : ℝ) - 4) = 0 := by
      field_simp [hn'] at h
      nlinarith
    have hs := (mul_eq_zero.mp hc).resolve_left hn'
    exact_mod_cast (show (n : ℝ) = 4 by linarith)
  · rintro rfl
    norm_num

/-- With two copies per diploid individual, the literal factor agrees at precisely two copies. -/
theorem moran_het_factor_diploid_census_iff (n : ℕ) (hn : 0 < n) :
    1 - 2 / (n : ℝ) ^ 2 = 1 - 1 / (n : ℝ) ↔ n = 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    have hc : (n : ℝ) * ((n : ℝ) - 2) = 0 := by
      field_simp [hn'] at h
      nlinarith
    have hs := (mul_eq_zero.mp hc).resolve_left hn'
    exact_mod_cast (show (n : ℝ) = 2 by linarith)
  · rintro rfl
    norm_num

/-- The same polymorphic state of the physical count kernel refutes both literal conventions. -/
theorem moran_six_het_refutes_both_census_factors :
    let expected := (moran 6 1).expect (fun j => het 6 j) 3
    expected = (17 / 18 : ℝ) * het 6 3 ∧
      expected ≠ (1 - 1 / (2 * (6 : ℝ))) * het 6 3 ∧
      expected ≠ (1 - 1 / (2 * (3 : ℝ))) * het 6 3 := by
  dsimp only
  rw [moran_expect_het]
  norm_num [het]

end Rhone.MarkovChain
