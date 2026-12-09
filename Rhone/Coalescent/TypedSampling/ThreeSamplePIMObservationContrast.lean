/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMContrast
public import Rhone.Coalescent.TypedSampling.TreePIMPairTable
public import Rhone.Coalescent.SmcPrime.KingmanZeroRecombination
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Distributions.Uniform

/-! # The joint three-leaf reset contrast for mutation observations -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open Finset MeasureTheory ProbabilityTheory IntervalProcess TypedAncestralChain
open scoped NNReal

theorem uniformFour_tripleContrast_block (S : Finset (Fin 3)) :
    (∫ a, ∏ i ∈ S, tripleContrast i a ∂(PMF.uniformOfFintype (Fin 4)).toMeasure) =
      if S = ∅ ∨ S = univ then 1 else 0 := by
  rw [integral_fintype Integrable.of_finite, ← sum_tripleContrast S]
  refine sum_congr rfl fun a _ => ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [PMF.uniformOfFintype_apply, smul_eq_mul]

theorem twoProbePIMObservation_integral_tripleContrast {x y : GenomicProbe}
    (θA θB : ℝ≥0) (g : Genealogy 3) (T U : Tree 3)
    (hx : g x = treePairMRCA T) (hy : g y = treePairMRCA U)
    (hnT : TreeNormalized T) (hpT : TreeNonnegative T) (hcT : TreeChronology T)
    (huT : TreeActiveUnique T) (hnU : TreeNormalized U) (hpU : TreeNonnegative U)
    (hcU : TreeChronology U) (huU : TreeActiveUnique U) :
    (∫ w, tripleContrastWeight w ∂twoProbePIMObservationKernel x y
      (PMF.uniformOfFintype (Fin 4)) (PMF.uniformOfFintype (Fin 4)) θA θB g) =
      Real.exp (-((θA : ℝ) / 2) * treeLength T - (θB : ℝ) / 2 * treeLength U) := by
  let := probePIMObservationKernel_isMarkov (N := 3) x (PMF.uniformOfFintype (Fin 4)) θA
  let := probePIMObservationKernel_isMarkov (N := 3) y (PMF.uniformOfFintype (Fin 4)) θB
  rw [twoProbePIMObservationKernel, Kernel.prod_apply, probePIMObservationKernel,
    Kernel.comap_apply, probePIMObservationKernel, Kernel.comap_apply, hx, hy,
    pairTablePIMMutationKernel_treePairMRCA _ _ T hnT hpT hcT huT,
    pairTablePIMMutationKernel_treePairMRCA _ _ U hnU hpU hcU huU]
  unfold tripleContrastWeight
  let f (w : Fin 3 → Fin 4) : ℝ := ∏ i, tripleContrast i (w i)
  let := treePIMMutationKernel_isMarkov (N := 3) (PMF.uniformOfFintype (Fin 4)) θA
  let := treePIMMutationKernel_isMarkov (N := 3) (PMF.uniformOfFintype (Fin 4)) θB
  change (∫ w, f w.1 * f w.2 ∂((treePIMMutationKernel (PMF.uniformOfFintype (Fin 4)) θA) T).prod
      ((treePIMMutationKernel (PMF.uniformOfFintype (Fin 4)) θB) U)) = _
  rw [integral_prod_mul f f]
  dsimp only [f]
  rw [treePIMMutationKernel_integral_centered_product_eq_treeLength _ _ T _
      uniformFour_tripleContrast_block
      hnT hpT hcT,
    treePIMMutationKernel_integral_centered_product_eq_treeLength _ _ U _
      uniformFour_tripleContrast_block
      hnU hpU hcU, ← Real.exp_add]
  congr 1
  ring

theorem fullARG_zero_integral_tripleContrast (x y : GenomicProbe) (θA θB : ℝ≥0) :
    (∫ w, tripleContrastWeight w ∂(fullARGGenealogyLaw 3 0).bind
      (twoProbePIMObservationKernel x y (PMF.uniformOfFintype (Fin 4))
        (PMF.uniformOfFintype (Fin 4)) θA θB)) =
      ∫ T, Real.exp (-(((θA : ℝ) + (θB : ℝ)) / 2) * treeLength T) ∂kingmanTreeLaw 3 := by
  let π := PMF.uniformOfFintype (Fin 4)
  let K := twoProbePIMObservationKernel (N := 3) x y π π θA θB
  let := twoProbePIMObservationKernel_isMarkov (N := 3) x y π π θA θB
  let h : Tree 3 → Genealogy 3 := fun T _ i j => treePairMRCA T i j
  let F := tripleContrastWeight
  let ν : Kernel Unit (Genealogy 3) := Kernel.const Unit ((kingmanTreeLaw 3).map h)
  have hi : Integrable F ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, F w ∂(fullARGGenealogyLaw 3 0).bind K) = _
  rw [fullARGGenealogyLaw_zero_eq_kingmanTree]
  change (∫ w, F w ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  change (∫ g, (∫ w, F w ∂K g) ∂(kingmanTreeLaw 3).map h) = _
  have hmeas : StronglyMeasurable (fun g => ∫ w, F w ∂K g) :=
    Measurable.of_discrete.stronglyMeasurable.integral_kernel
  rw [integral_map (treeConstantGenealogy_measurable 3).aemeasurable hmeas.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [kingmanTreeLaw_normalized 3, kingmanTreeLaw_nonnegative 3,
    kingmanTreeLaw_chronology 3 (by omega), kingmanTreeLaw_active_unique 3 (by omega)]
    with T hn hp hc hu
  change (∫ w, tripleContrastWeight w ∂K (h T)) = _
  rw [twoProbePIMObservation_integral_tripleContrast θA θB (h T) T T rfl rfl
    hn hp hc hu hn hp hc hu]
  congr 1
  ring

end Rhone.Coalescent.SmcPrime
