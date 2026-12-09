/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.MaternalEffectCovariance

/-! # Multitrait maternal transmission and the covariance matrices of a parent–offspring trio -/

@[expose] public section

namespace Rhone.Statistics.MaternalEffectMatrix

open MeasureTheory ProbabilityTheory
open scoped Matrix

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Traits (ι Ω : Type*) := ι → Ω → ℝ

noncomputable def crossCov (μ : Measure Ω) (x y : Traits ι Ω) : Matrix ι ι ℝ :=
  fun i j => cov[x i, y j; μ]

noncomputable def carry (M : Matrix ι ι ℝ) (x : Traits ι Ω) : Traits ι Ω :=
  fun i => ∑ k, M i k • x k

theorem crossCov_carry_left (M : Matrix ι ι ℝ) {x y : Traits ι Ω}
    (hx : ∀ i, MemLp (x i) 2 μ) (hy : ∀ i, MemLp (y i) 2 μ) :
    crossCov μ (carry M x) y = M * crossCov μ x y := by
  ext i j
  simp only [crossCov, Matrix.mul_apply]
  unfold carry
  rw [covariance_sum_left (fun k => (hx k).const_smul (M i k)) (hy j)]
  simp only [covariance_smul_left]

theorem crossCov_carry_right (M : Matrix ι ι ℝ) {x y : Traits ι Ω}
    (hx : ∀ i, MemLp (x i) 2 μ) (hy : ∀ i, MemLp (y i) 2 μ) :
    crossCov μ x (carry M y) = crossCov μ x y * M.transpose := by
  ext i j
  simp only [crossCov, Matrix.mul_apply, Matrix.transpose_apply]
  unfold carry
  rw [covariance_sum_right (fun k => (hy k).const_smul (M j k)) (hx i)]
  exact Finset.sum_congr rfl fun k _ => by rw [covariance_smul_right, mul_comm]

omit [IsProbabilityMeasure μ] in
theorem memLp_carry (M : Matrix ι ι ℝ) {x : Traits ι Ω}
    (hx : ∀ i, MemLp (x i) 2 μ) (i : ι) : MemLp (carry M x i) 2 μ := by
  exact memLp_finsetSum' Finset.univ fun k _ => (hx k).const_smul (M i k)

noncomputable def additiveChild (aDam aSire segregation : Traits ι Ω) : Traits ι Ω :=
  fun i => (1 / 2 : ℝ) • (aDam i + aSire i) + segregation i

noncomputable def phenotypeChild (M : Matrix ι ι ℝ) (aChild pDam env : Traits ι Ω) : Traits ι Ω :=
  aChild + carry M pDam + env

omit [Fintype ι] in
theorem crossCov_additiveChild {aDam aSire segregation z : Traits ι Ω}
    (hD : ∀ i, MemLp (aDam i) 2 μ) (hS : ∀ i, MemLp (aSire i) 2 μ)
    (hR : ∀ i, MemLp (segregation i) 2 μ) (hZ : ∀ i, MemLp (z i) 2 μ) :
    crossCov μ (additiveChild aDam aSire segregation) z =
      (1 / 2 : ℝ) • (crossCov μ aDam z + crossCov μ aSire z) + crossCov μ segregation z := by
  ext i j
  simp only [crossCov, additiveChild, Matrix.add_apply, Matrix.smul_apply]
  rw [covariance_add_left (((hD i).add (hS i)).const_smul _) (hR i) (hZ j),
    covariance_smul_left, covariance_add_left (hD i) (hS i) (hZ j)]
  rfl

theorem crossCov_phenotypeChild {M : Matrix ι ι ℝ} {aChild pDam env z : Traits ι Ω}
    (hA : ∀ i, MemLp (aChild i) 2 μ) (hD : ∀ i, MemLp (pDam i) 2 μ)
    (hE : ∀ i, MemLp (env i) 2 μ) (hZ : ∀ i, MemLp (z i) 2 μ) :
    crossCov μ (phenotypeChild M aChild pDam env) z =
      crossCov μ aChild z + M * crossCov μ pDam z + crossCov μ env z := by
  rw [← crossCov_carry_left M hD hZ]
  ext i j
  simp only [crossCov, phenotypeChild, Pi.add_apply, Matrix.add_apply]
  rw [covariance_add_left ((hA i).add (memLp_carry M hD i)) (hE i) (hZ j),
    covariance_add_left (hA i) (memLp_carry M hD i) (hZ j)]

theorem crossCov_phenotypeChild_right {M : Matrix ι ι ℝ} {z aChild pDam env : Traits ι Ω}
    (hA : ∀ i, MemLp (aChild i) 2 μ) (hD : ∀ i, MemLp (pDam i) 2 μ)
    (hE : ∀ i, MemLp (env i) 2 μ) (hZ : ∀ i, MemLp (z i) 2 μ) :
    crossCov μ z (phenotypeChild M aChild pDam env) =
      crossCov μ z aChild + crossCov μ z pDam * M.transpose + crossCov μ z env := by
  rw [← crossCov_carry_right M hZ hD]
  ext i j
  simp only [crossCov, phenotypeChild, Pi.add_apply, Matrix.add_apply]
  rw [covariance_add_right (hZ i) ((hA j).add (memLp_carry M hD j)) (hE j),
    covariance_add_right (hZ i) (hA j) (memLp_carry M hD j)]

theorem identify_from_trio [DecidableEq ι] (M inverse : Matrix ι ι ℝ)
    (aDam aSire pDam pSire segregation env : Traits ι Ω)
    (haD : ∀ i, MemLp (aDam i) 2 μ) (haS : ∀ i, MemLp (aSire i) 2 μ)
    (hpD : ∀ i, MemLp (pDam i) 2 μ) (hpS : ∀ i, MemLp (pSire i) 2 μ)
    (hR : ∀ i, MemLp (segregation i) 2 μ) (hE : ∀ i, MemLp (env i) 2 μ)
    (hSex : crossCov μ aSire pSire = crossCov μ aDam pDam)
    (hCrossDam : crossCov μ aSire pDam = 0)
    (hCrossSire : crossCov μ aDam pSire = 0)
    (hPair : crossCov μ pDam pSire = 0)
    (hRD : crossCov μ segregation pDam = 0) (hRS : crossCov μ segregation pSire = 0)
    (hED : crossCov μ env pDam = 0) (hES : crossCov μ env pSire = 0)
    (hEA : crossCov μ (additiveChild aDam aSire segregation) env = 0)
    (hK : crossCov μ (additiveChild aDam aSire segregation)
      (phenotypeChild M (additiveChild aDam aSire segregation) pDam env) =
        crossCov μ aDam pDam)
    (hInv : crossCov μ pDam pDam * inverse = 1) :
    let a := additiveChild aDam aSire segregation
    let p := phenotypeChild M a pDam env
    let dam := crossCov μ p pDam
    let sire := crossCov μ p pSire
    let recovered := (dam - sire) * inverse
    M = recovered ∧
      crossCov μ a a = (2 : ℝ) • (sire * (1 - (1 / 2 : ℝ) • recovered.transpose)) := by
  let a := additiveChild aDam aSire segregation
  have ha (i) : MemLp (a i) 2 μ := (((haD i).add (haS i)).const_smul _).add (hR i)
  let p := phenotypeChild M a pDam env
  let K := crossCov μ aDam pDam
  let G := crossCov μ a a
  have hAD : crossCov μ a pDam = (1 / 2 : ℝ) • K := by
    rw [crossCov_additiveChild haD haS hR hpD, hCrossDam, hRD, add_zero, add_zero]
  have hAS : crossCov μ a pSire = (1 / 2 : ℝ) • K := by
    rw [crossCov_additiveChild haD haS hR hpS, hCrossSire, hSex, hRS, zero_add, add_zero]
  have hD : crossCov μ p pDam = (1 / 2 : ℝ) • K + M * crossCov μ pDam pDam := by
    rw [crossCov_phenotypeChild ha hpD hE hpD, hAD, hED, add_zero]
  have hS : crossCov μ p pSire = (1 / 2 : ℝ) • K := by
    rw [crossCov_phenotypeChild ha hpD hE hpS, hAS, hPair, hES, mul_zero, add_zero, add_zero]
  have hStat : K = G + ((1 / 2 : ℝ) • K) * M.transpose := by
    change crossCov μ a p = K at hK
    rw [crossCov_phenotypeChild_right ha hpD hE ha, hAD, hEA, add_zero] at hK
    exact hK.symm
  have hMixed : G = K * (1 - (1 / 2 : ℝ) • M.transpose) := by
    rw [mul_sub, mul_one, Matrix.mul_smul]
    rw [Matrix.smul_mul] at hStat
    exact eq_sub_of_add_eq hStat.symm
  have hTwo : K = (2 : ℝ) • crossCov μ p pSire := by
    rw [hS, smul_smul]
    norm_num
  exact MaternalEffectCovariance.matrix_components_identified hInv
    (hD.trans (by rw [hS])) hTwo hMixed

end Rhone.Statistics.MaternalEffectMatrix
