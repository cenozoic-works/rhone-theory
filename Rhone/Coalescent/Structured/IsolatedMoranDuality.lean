/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.MixedReproductionDuality
public import Rhone.Coalescent.MoranBlockDuality
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Product hypergeometric duality in two isolated Moran demes -/

@[expose] public section

namespace Rhone.Coalescent.IsolatedMoranDuality

open MarkovChain Finset Matrix MeasureTheory
open scoped Kronecker

noncomputable def independentPair {S T : Type} [Fintype S] [Fintype T] (C : FinChain S)
    (D : FinChain T) : FinChain (S × T) where
  P := C.P ⊗ₖ D.P
  nonneg x y := mul_nonneg (C.nonneg _ _) (D.nonneg _ _)
  row_sum x := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, ← mul_sum, C.row_sum, D.row_sum]

noncomputable def population (n m : ℕ) : FinChain (Fin (n + 1) × Fin (m + 1)) :=
  independentPair (moranChain n 1 one_pos) (moranChain m 1 one_pos)

noncomputable def ancestry (n m : ℕ) : FinChain (Fin (n + 1) × Fin (m + 1)) :=
  independentPair (moranBlockChain n) (moranBlockChain m)

noncomputable def sampleMoment (n m : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) ℝ :=
  hypergeomDual n ⊗ₖ hypergeomDual m

theorem sampleMoment_factorial (n m : ℕ) (i a : Fin (n + 1)) (j b : Fin (m + 1)) :
    sampleMoment n m (i,j) (a,b) =
      ((i.val.descFactorial a.val : ℝ) / n.descFactorial a.val) *
      ((j.val.descFactorial b.val : ℝ) / m.descFactorial b.val) := by
  unfold sampleMoment
  rw [Matrix.kronecker_apply, hypergeomDual_eq_descFactorial, hypergeomDual_eq_descFactorial]

theorem population_independent (n m : ℕ) (x y : Fin (n + 1) × Fin (m + 1)) :
    (population n m).P x y =
      (moranChain n 1 one_pos).P x.1 y.1 * (moranChain m 1 one_pos).P x.2 y.2 := rfl

theorem ancestry_independent (n m : ℕ) (x y : Fin (n + 1) × Fin (m + 1)) :
    (ancestry n m).P x y =
      (moranBlockChain n).P x.1 y.1 * (moranBlockChain m).P x.2 y.2 := rfl

theorem product_duality (n m : ℕ) :
    (population n m).MomentDuality (ancestry n m) (sampleMoment n m) := by
  apply FinChain.MomentDuality.of_step
  change (((moranChain n 1 one_pos).P ⊗ₖ (moranChain m 1 one_pos).P) *
      (hypergeomDual n ⊗ₖ hypergeomDual m)) =
    (hypergeomDual n ⊗ₖ hypergeomDual m) * ((moranBlockChain n).P ⊗ₖ (moranBlockChain m).P)ᵀ
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    (moran_blockCount_duality n).step, (moran_blockCount_duality m).step]

theorem product_duality_path (n m t : ℕ) (x r : Fin (n + 1) × Fin (m + 1)) :
    (∫ ω, sampleMoment n m (ω t) r ∂(population n m).pathLaw x) =
      ∫ ω, sampleMoment n m x (ω t) ∂(ancestry n m).pathLaw r := by
  rw [(population n m).integral_eval t (fun y => sampleMoment n m y r) x,
    (ancestry n m).integral_eval t (fun q => sampleMoment n m x q) r]
  exact (product_duality n m).expectN_eq t x r

end Rhone.Coalescent.IsolatedMoranDuality
