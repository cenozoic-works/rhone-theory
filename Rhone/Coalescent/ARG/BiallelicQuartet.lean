/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.BiallelicPairMoments

/-! # Four-sign observation under the physical interval ARG -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory IntervalProcess SmcPrime
open scoped NNReal ENNReal

theorem uniformBiallelic_sign_power (k : ℕ) :
    (∫ a, alleleSign a ^ k ∂(PMF.uniformOfFintype (Fin 2)).toMeasure) =
      if Even k then 1 else 0 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    smul_eq_mul]
  have h1 : alleleSign 1 = -1 := by norm_num [alleleSign]
  rw [h1]
  by_cases hk : Even k
  · norm_num [alleleSign, hk, hk.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp hk
    norm_num [alleleSign, hk, ho.neg_one_pow]

noncomputable def quartetSignMoment (a : ℝ≥0) (d : PairMRCATable 4) : ℝ :=
  (∑ p, Real.exp (-((a : ℝ) / 2) * coveredPairLength (canonicalMRCATree d) (quartetPairings p))) -
    2 * Real.exp (-((a : ℝ) / 2) * coveredPairLength (canonicalMRCATree d) univ)

theorem pairTable_integral_quartet_sign (a : ℝ≥0) (d : PairMRCATable 4)
    (hfin : ∀ i j, d i j ≠ ⊤) :
    (∫ w, ∏ i, alleleSign (w i)
      ∂pairTablePIMMutationKernel (PMF.uniformOfFintype (Fin 2)) a d) =
      quartetSignMoment a d := by
  rw [pairTablePIMMutationKernel, Kernel.comap_apply]
  exact treePIMMutationKernel_integral_quartet _ _ _ _ uniformBiallelic_sign_power
    (canonicalMRCATree_positiveCarriers_laminar d hfin)

theorem fullARG_integral_quartet_sign (R : ℝ) (hR : 0 ≤ R) (x : GenomicProbe) (a : ℝ≥0) :
    (∫ w, ∏ i, alleleSign (w i) ∂(fullARGGenealogyLaw 4 R).bind
      (probePIMObservationKernel x (PMF.uniformOfFintype (Fin 2)) a)) =
      ∫ g, quartetSignMoment a (g x) ∂fullARGGenealogyLaw 4 R := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := probePIMObservationKernel (N := 4) x π a
  let μ := fullARGGenealogyLaw 4 R
  let ν : Kernel Unit (Genealogy 4) := Kernel.const Unit μ
  let := probePIMObservationKernel_isMarkov (N := 4) x π a
  let f (w : Fin 4 → Fin 2) : ℝ := ∏ i, alleleSign (w i)
  have hi : Integrable f ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, f w ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  apply integral_congr_ae
  filter_upwards [fullARGGenealogyLaw_ae_finite 4 R hR] with g hf
  exact pairTable_integral_quartet_sign a (g x) (fun i j => (hf x i j).ne)

private theorem fullARG_integral_quartet_mul (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0)
    (G : (Fin 4 → Fin 2) → ℝ) (H : PairMRCATable 4 → ℝ)
    (hG : ∀ d, (∀ i j, d i j ≠ ⊤) → (∀ i, d i i = 0) →
      (∀ i j, d i j = d j i) → (∀ i j k, d i k ≤ max (d i j) (d j k)) →
      (∫ w, G w ∂pairTablePIMMutationKernel (PMF.uniformOfFintype (Fin 2)) b d) = H d) :
    (∫ w, (∏ k, alleleSign (w.1 k)) * G w.2
      ∂(fullARGGenealogyLaw 4 R).bind (twoProbePIMObservationKernel x y
        (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)) =
      ∫ g, quartetSignMoment a (g x) * H (g y) ∂fullARGGenealogyLaw 4 R := by
  let π := PMF.uniformOfFintype (Fin 2)
  let KA := probePIMObservationKernel (N := 4) x π a
  let KB := probePIMObservationKernel (N := 4) y π b
  let K := twoProbePIMObservationKernel (N := 4) x y π π a b
  let := probePIMObservationKernel_isMarkov (N := 4) x π a
  let := probePIMObservationKernel_isMarkov (N := 4) y π b
  let := twoProbePIMObservationKernel_isMarkov (N := 4) x y π π a b
  let μ := fullARGGenealogyLaw 4 R
  let ν : Kernel Unit (Genealogy 4) := Kernel.const Unit μ
  let f (w : Fin 4 → Fin 2) : ℝ := ∏ k, alleleSign (w k)
  have hi : Integrable (fun w => f w.1 * G w.2) ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, f w.1 * G w.2 ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  apply integral_congr_ae
  filter_upwards [fullARGGenealogyLaw_ae_finite 4 R hR,
    fullARGGenealogyLaw_ae_ultrametric 4 R hR] with t hf hu
  change (∫ w, f w.1 * G w.2 ∂(KA.prod KB) t) = _
  rw [Kernel.prod_apply, integral_prod_mul f G]
  change (∫ w, (∏ k, alleleSign (w k)) ∂pairTablePIMMutationKernel π a (t x)) *
    (∫ w, G w ∂pairTablePIMMutationKernel π b (t y)) = _
  rw [pairTable_integral_quartet_sign a (t x) (fun k l => (hf x k l).ne),
    hG (t y) (fun k l => (hf y k l).ne) (hu y).1 (hu y).2.1 (hu y).2.2]

theorem fullARG_integral_quartet_pair_sign (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) (i j : Fin 4) :
    (∫ w, (∏ k, alleleSign (w.1 k)) * (alleleSign (w.2 i) * alleleSign (w.2 j))
      ∂(fullARGGenealogyLaw 4 R).bind (twoProbePIMObservationKernel x y
        (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)) =
      ∫ g, quartetSignMoment a (g x) * Real.exp (-((b : ℝ) * (g y i j).toReal))
        ∂fullARGGenealogyLaw 4 R :=
  fullARG_integral_quartet_mul R hR x y a b _ _ fun d hf hd hs hu =>
    pairTable_integral_sign_pair d b hf hs hu hd i j

theorem fullARG_integral_two_quartet_signs (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) :
    (∫ w, (∏ k, alleleSign (w.1 k)) * (∏ k, alleleSign (w.2 k))
      ∂(fullARGGenealogyLaw 4 R).bind (twoProbePIMObservationKernel x y
        (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)) =
      ∫ g, quartetSignMoment a (g x) * quartetSignMoment b (g y) ∂fullARGGenealogyLaw 4 R :=
  fullARG_integral_quartet_mul R hR x y a b _ _ fun d hf _ _ _ =>
    pairTable_integral_quartet_sign b d hf

end Rhone.Coalescent.BiallelicObservation
