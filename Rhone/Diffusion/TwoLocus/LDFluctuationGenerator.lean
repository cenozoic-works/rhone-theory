/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.LDRelaxation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Neutral linkage disequilibrium fluctuation generator in physical time. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set Finset NormedSpace
open scoped NNReal BoundedContinuousFunction Matrix

/-- Source: durrett2008, Thm 8.9, pp. 326–327. -/
noncomputable def twoLocusLDFluctuationPolynomial (a : Fin 3) :
    MvPolynomial (Fin 2 × Fin 2) ℝ :=
  let x := margA (KB := 2) 0
  let y := margB (KA := 2) 0
  let d := MvPolynomial.X (0, 0) - x * y
  ![x * (1 - x) * y * (1 - y), d * (1 - 2 * x) * (1 - 2 * y), d ^ 2] a

/-- Source: durrett2008, Thm 8.9, eq. (8.9), pp. 326–327. -/
noncomputable def twoLocusLDFluctuationMatrix (rho : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-4, 2, 0; 0, -(10 + rho), 8; 2, 2, -(6 + 2 * rho)]

/-- Source: durrett2008, Thm 8.9, eq. (8.9), pp. 326–327. -/
theorem twoLocusGenerator_ld_fluctuation
    (rho : ℝ) (piA piB : Fin 2 → ℝ) (i0 : Fin 2)
    {z : Fin 2 × Fin 2 → ℝ} (hz : ∑ g, z g = 1) (a : Fin 3) :
    MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 0
      (twoLocusLDFluctuationPolynomial a)) =
      ∑ b : Fin 3, twoLocusLDFluctuationMatrix rho a b *
        MvPolynomial.eval z (twoLocusLDFluctuationPolynomial b) := by
  classical
  have hz' : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hz
    linarith
  set x : ℝ := z (0, 0) + z (0, 1) with hx
  set y : ℝ := z (0, 0) + z (1, 0) with hy
  have hz01 : z (0, 1) = x - z (0, 0) := by rw [hx]; ring
  have hz10 : z (1, 0) = y - z (0, 0) := by rw [hy]; ring
  have hz11 : z (1, 1) = 1 - x - y + z (0, 0) := by rw [hx, hy, hz']; ring
  have htwo (g : Fin 2 × Fin 2) :
      pderiv g (2 : MvPolynomial (Fin 2 × Fin 2) ℝ) = 0 :=
    (pderiv g).map_natCast 2
  fin_cases a <;>
    norm_num [twoLocusLDFluctuationPolynomial, twoLocusLDFluctuationMatrix,
      Fin.sum_univ_succ] <;>
    simp only [twoLocusGenerator, neutralGenerator, neutralDrift, margA, margB,
      map_zero, zero_mul, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast,
      map_zero,
      htwo, pderiv_X, pderiv_one, smul_eq_mul, nsmul_eq_mul] <;>
    simp only [map_add, map_sub, map_mul, map_pow, eval_X, eval_C] <;>
    norm_num <;>
    simp only [hz01, hz10, hz11] <;>
    ring1

end Rhone.Diffusion
