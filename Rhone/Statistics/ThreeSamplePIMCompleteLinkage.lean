/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMCompleteLinkage
public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMObservationContrast
public import Rhone.Coalescent.SmcPrime.KingmanRootHeightLength
public import Rhone.Statistics.TreeLengthLaplace

/-! # Exact PIM contrast agreement at three chromosomes and complete linkage -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open Finset MeasureTheory ProbabilityTheory IntervalProcess TypedAncestralChain
open scoped NNReal

open MarkovChain Rhone.Statistics in
open scoped ENNReal in
theorem fullARG_zero_integral_tripleContrast_closed (x y : GenomicProbe) (θA θB : ℝ≥0) :
    (∫ w, tripleContrastWeight w ∂(fullARGGenealogyLaw 3 0).bind
      (twoProbePIMObservationKernel x y (PMF.uniformOfFintype (Fin 4))
        (PMF.uniformOfFintype (Fin 4)) θA θB)) =
      2 / ((2 + (θA : ℝ) + (θB : ℝ)) * (1 + (θA : ℝ) + (θB : ℝ))) := by
  rw [fullARG_zero_integral_tripleContrast]
  let s := ((θA : ℝ) + (θB : ℝ)) / 2
  have hL : Measurable (fun T : Tree 3 => ENNReal.ofReal (treeLength T)) :=
    ENNReal.measurable_ofReal.comp (treeLength_joint_measurable 3)
  have hF : Measurable (fun t : ℝ≥0∞ => Real.exp (-(s * t.toReal))) := by fun_prop
  have hp : Measurable (@partitionTreeLength (Fin 3) _ _) :=
    (partitionChain (Fin 3)).measurable_costBefore (coalescedPartitions (Fin 3))
      (fun p => (p.parts.card : ℝ))
  have hm : (kingmanTreeLaw 3).map (fun T => ENNReal.ofReal (treeLength T)) =
      ((partitionChain (Fin 3)).jumpHoldLaw ⊥).map partitionTreeLength := by
    rw [kingmanTreeLaw_treeLength_eq_treeLength, map_partitionTreeLength]
    rfl
  calc
    _ = ∫ t : ℝ≥0∞, Real.exp (-(s * t.toReal))
        ∂(kingmanTreeLaw 3).map (fun T => ENNReal.ofReal (treeLength T)) := by
      rw [integral_map hL.aemeasurable hF.aestronglyMeasurable]
      simp_rw [ENNReal.toReal_ofReal (treeLength_nonneg _), neg_mul]
      rfl
    _ = ∏ j ∈ Icc (1 : ℕ) (3 - 1), (j : ℝ) / ((j : ℝ) + 2 * s) := by
      rw [hm, integral_map hp.aemeasurable hF.aestronglyMeasurable,
        laplace_partitionTreeLength 3 (by positivity)]
    _ = _ := by
      have he : Icc 1 (3 - 1) = ({1,2} : Finset ℕ) := by decide
      rw [he, prod_insert (by decide), prod_singleton]
      norm_num [s]
      field_simp
      ring

open TwoLocusGenealogy in
theorem fullARG_zero_integral_tripleContrast_eq_weighted_qProb (x y : GenomicProbe)
    (θA θB : ℝ≥0) (ha : 0 < θA) (hb : 0 < θB) :
    (∫ w, tripleContrastWeight w ∂(fullARGGenealogyLaw 3 0).bind
      (twoProbePIMObservationKernel x y (PMF.uniformOfFintype (Fin 4))
        (PMF.uniformOfFintype (Fin 4)) θA θB)) =
      ∑ w, tripleContrastWeight w * qProb (θA : ℝ) (θB : ℝ) 0 (fun _ => 1 / 4)
        (fun _ => 1 / 4) (cSample w.1 w.2) := by
  rw [fullARG_zero_integral_tripleContrast_closed,
    weighted_qProb_triplePIM_completeLinkage (by exact_mod_cast ha) (by exact_mod_cast hb)]

end Rhone.Coalescent.SmcPrime
