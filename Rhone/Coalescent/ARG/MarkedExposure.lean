/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.ExposureLaplace
public import Rhone.Coalescent.TypedSampling.PairTableExposureGeometry
public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMObservationContrast

/-! # The actual three-sample PIM contrast at arbitrary recombination -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open Finset MeasureTheory ProbabilityTheory IntervalProcess IntervalCounts TypedAncestralChain
open scoped ENNReal NNReal

theorem pairTablePIMMutationKernel_integral_centered_product {N K : ℕ} (hN : 0 < N)
    (π : PMF (Fin K)) (θ : ℝ≥0) (d : PairMRCATable N) (φ : Fin N → Fin K → ℝ)
    (hφ : ∀ S : Finset (Fin N), (∫ a, ∏ i ∈ S, φ i a ∂π.toMeasure) =
      if S = ∅ ∨ S = univ then 1 else 0)
    (hfin : ∀ i j, d i j ≠ ⊤) (hs : ∀ i j, d i j = d j i)
    (hu : ∀ i j k, d i k ≤ max (d i j) (d j k)) (hdiag : ∀ i, d i i = 0) :
    (∫ w, ∏ i, φ i (w i) ∂pairTablePIMMutationKernel π θ d) =
      Real.exp (-((θ : ℝ) / 2) * (observedPreMRCAExposure d).toReal) := by
  rw [pairTablePIMMutationKernel, Kernel.comap_apply,
    treePIMMutationKernel_integral_centered_product_eq_treeLength_of_laminar π θ _ φ hφ
      (canonicalMRCATree_positiveCarriers_laminar d hfin),
    observedPreMRCAExposure_eq_canonical_length hN d hfin hs hu hdiag,
    ENNReal.toReal_ofReal (treeLength_nonneg _)]

theorem fullARG_integral_tripleContrast_eq_countPotential (R : ℝ) (hR : 0 ≤ R)
    (qx qy : GenomicProbe) (hxy : qx < qy) (θA θB : ℝ≥0) :
    (∫ w, tripleContrastWeight w ∂(fullARGGenealogyLaw 3 R).bind
      (twoProbePIMObservationKernel qx qy (PMF.uniformOfFintype (Fin 4))
        (PMF.uniformOfFintype (Fin 4)) θA θB)) =
      branchExposurePotential (R * ((qy.val : ℝ) - (qx.val : ℝ)))
        (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))) 3 θA θB (0,0,3) := by
  let π := PMF.uniformOfFintype (Fin 4)
  let K := twoProbePIMObservationKernel (N := 3) qx qy π π θA θB
  let := twoProbePIMObservationKernel_isMarkov (N := 3) qx qy π π θA θB
  let KA := probePIMObservationKernel (N := 3) qx π θA
  let KB := probePIMObservationKernel (N := 3) qy π θB
  let := probePIMObservationKernel_isMarkov (N := 3) qx π θA
  let := probePIMObservationKernel_isMarkov (N := 3) qy π θB
  let μ := fullARGGenealogyLaw 3 R
  let ν : Kernel Unit (Genealogy 3) := Kernel.const Unit μ
  let f (w : Fin 3 → Fin 4) : ℝ := ∏ i, tripleContrast i (w i)
  let P := branchExposurePotential (R * ((qy.val : ℝ) - (qx.val : ℝ)))
    (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))) 3 θA θB (0,0,3)
  let F (g : Genealogy 3) :=
    Real.exp (-((θA : ℝ) / 2 * (observedPreMRCAExposure (g qx)).toReal +
      (θB : ℝ) / 2 * (observedPreMRCAExposure (g qy)).toReal))
  have hi : Integrable tripleContrastWeight ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, tripleContrastWeight w ∂((K ∘ₖ ν) ())) = P
  rw [Kernel.integral_comp hi]
  change (∫ g, (∫ w, tripleContrastWeight w ∂K g) ∂μ) = P
  have he : ∀ᵐ g ∂μ, (∫ w, tripleContrastWeight w ∂K g) = F g := by
    filter_upwards [fullARGGenealogyLaw_ae_finite 3 R hR,
      fullARGGenealogyLaw_ae_ultrametric 3 R hR] with g hf hu
    change (∫ w, f w.1 * f w.2 ∂(KA.prod KB) g) = F g
    rw [Kernel.prod_apply, integral_prod_mul f f]
    change (∫ w, f w ∂pairTablePIMMutationKernel π θA (g qx)) *
      (∫ w, f w ∂pairTablePIMMutationKernel π θB (g qy)) = F g
    dsimp only [f]
    rw [pairTablePIMMutationKernel_integral_centered_product (by omega) _ _ _ _
      uniformFour_tripleContrast_block (fun i j => (hf qx i j).ne)
      (hu qx).2.1 (hu qx).2.2 (hu qx).1,
      pairTablePIMMutationKernel_integral_centered_product (by omega) _ _ _ _
        uniformFour_tripleContrast_block (fun i j => (hf qy i j).ne)
        (hu qy).2.1 (hu qy).2.2 (hu qy).1,
      ← Real.exp_add]
    unfold F
    congr 1
    ring
  rw [integral_congr_ae he]
  have hm (q : GenomicProbe) :
      Measurable (fun g : Genealogy 3 => (observedPreMRCAExposure (g q)).toReal) :=
    ENNReal.measurable_toReal.comp ((observedPreMRCAExposure_measurable 3).comp
      (measurable_pi_apply q))
  have hFm : Measurable F :=
    Real.measurable_exp.comp (((hm qx).const_mul _).add ((hm qy).const_mul _)).neg
  have hFint : Integrable F μ := (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (by positivity))
  have hFnonneg : 0 ≤ ∫ g, F g ∂μ := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hPnonneg : 0 ≤ P := (branchExposurePotential_mem _ _ _ _ _ _).1
  apply (ENNReal.ofReal_eq_ofReal_iff hFnonneg hPnonneg).mp
  rw [ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact fullARG_exposureLaplace_eq_countPotential 3 R hR qx qy hxy θA.coe_nonneg θB.coe_nonneg

end Rhone.Coalescent.SmcPrime
