/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.PairTableSelectedLength
public import Rhone.Coalescent.ARG.SampledPairLaplace
public import Rhone.Coalescent.ARG.ExposureReward
public import Rhone.Coalescent.TypedSampling.BiallelicThreeSampleCriterion

/-! # One-site sign moments in the marked full interval ARG -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory SmcPrime IntervalProcess
open scoped ENNReal NNReal

theorem pairTable_integral_sign_pair {N : ℕ} (d : PairMRCATable N) (θ : ℝ≥0)
    (hfin : ∀ i j, d i j ≠ ⊤) (hs : ∀ i j, d i j = d j i)
    (hu : ∀ i j k, d i k ≤ max (d i j) (d j k)) (hdiag : ∀ i, d i i = 0)
    (i j : Fin N) :
    (∫ w, alleleSign (w i) * alleleSign (w j)
      ∂pairTablePIMMutationKernel (PMF.uniformOfFintype (Fin 2)) θ d) =
      Real.exp (-((θ : ℝ) * (d i j).toReal)) := by
  let π := PMF.uniformOfFintype (Fin 2)
  let μ := pairTablePIMMutationKernel π θ d
  let := pairTablePIMMutationKernel_isMarkov (N := N) π θ
  let f (w : Fin N → Fin 2) := (w i, w j)
  let g (u : Fin 2 × Fin 2) := alleleSign u.1 * alleleSign u.2
  let p : ℝ := Real.exp (-((θ : ℝ) * (d i j).toReal))
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hple : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hmass (u : Fin 2 × Fin 2) :
      (μ.map f).real {u} = p * (if u.1 = u.2 then 1 / 2 else 0) + (1 - p) / 4 := by
    have he : f ⁻¹' {u} = {w | w i = u.1 ∧ w j = u.2} := by
      rcases u with ⟨u,v⟩
      ext w
      simp [f]
    unfold Measure.real
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, he]
    change (pairTablePIMMutationKernel π θ d {w | w i = u.1 ∧ w j = u.2}).toReal = _
    rw [pairTablePIMMutationKernel_pair π θ d hfin hs hu hdiag i j]
    change (ENNReal.ofReal p * (if u.1 = u.2 then π u.1 else 0) +
      (1 - ENNReal.ofReal p) * (π u.1 * π u.2)).toReal = _
    have hπ (a : Fin 2) : π a = (1 / 2 : ℝ≥0∞) := by
      simp [π, PMF.uniformOfFintype_apply]
    have hp' : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr hple
    have hA : ENNReal.ofReal p * (if u.1 = u.2 then π u.1 else 0) ≠ ⊤ := by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      split_ifs <;> simp [hπ]
    have hB : (1 - ENNReal.ofReal p) * (π u.1 * π u.2) ≠ ⊤ := by
      apply ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      exact ENNReal.mul_ne_top (π.apply_ne_top _) (π.apply_ne_top _)
    rw [ENNReal.toReal_add hA hB]
    simp only [hπ, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hp' ENNReal.one_ne_top,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_one, ENNReal.toReal_div, apply_ite,
      ENNReal.toReal_zero, ENNReal.toReal_ofNat]
    ring
  change (∫ w, g (f w) ∂μ) = p
  rw [← integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [hmass]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, g, alleleSign]
  ring

private theorem integral_probe_pair {N : ℕ} (R : ℝ) (hR : 0 ≤ R) (x : GenomicProbe)
    (a : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    (∫ g, (∫ w, alleleSign (w i) * alleleSign (w j) ∂probePIMObservationKernel x
      (PMF.uniformOfFintype (Fin 2)) a g) ∂fullARGGenealogyLaw N R) = (1 + (a : ℝ))⁻¹ := by
  let μ := fullARGGenealogyLaw N R
  let F (g : Genealogy N) := Real.exp (-((a : ℝ) * (g x i j).toReal))
  have he : ∀ᵐ g ∂μ, (∫ w, alleleSign (w i) * alleleSign (w j)
      ∂probePIMObservationKernel x (PMF.uniformOfFintype (Fin 2)) a g) = F g := by
    filter_upwards [fullARGGenealogyLaw_ae_finite N R hR,
      fullARGGenealogyLaw_ae_ultrametric N R hR] with g hf hu
    exact pairTable_integral_sign_pair (g x) a (fun i j => (hf x i j).ne)
      (hu x).2.1 (hu x).2.2 (hu x).1 i j
  rw [integral_congr_ae he]
  have hev : Measurable (fun g : Genealogy N => g x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply x))
  have hF : Measurable F :=
    Real.measurable_exp.comp ((ENNReal.measurable_toReal.comp hev).const_mul (a : ℝ)).neg
  have hint : Integrable F μ := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
    (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simpa only [F, one_div] using fullARG_sampledPair_laplace N R hR x hij (a : ℝ) a.coe_nonneg

private theorem integral_left_pair {N : ℕ} (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (a b : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    (∫ w, alleleSign (w.1 i) * alleleSign (w.1 j) ∂(fullARGGenealogyLaw N R).bind
      (twoProbePIMObservationKernel x y (PMF.uniformOfFintype (Fin 2))
        (PMF.uniformOfFintype (Fin 2)) a b)) = (1 + (a : ℝ))⁻¹ := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let KA := probePIMObservationKernel (N := N) x π a
  let KB := probePIMObservationKernel (N := N) y π b
  let := probePIMObservationKernel_isMarkov (N := N) x π a
  let := probePIMObservationKernel_isMarkov (N := N) y π b
  let μ := fullARGGenealogyLaw N R
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit μ
  let f (w : Fin N → Fin 2) : ℝ := alleleSign (w i) * alleleSign (w j)
  have hi : Integrable (fun w => f w.1) ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, f w.1 ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  change (∫ g, (∫ w, f w.1 ∂(KA.prod KB) g) ∂μ) = _
  have he (g : Genealogy N) : (∫ w, f w.1 ∂(KA.prod KB) g) = ∫ w, f w ∂KA g := by
    rw [Kernel.prod_apply]
    simpa using integral_prod_mul f (fun _ : Fin N → Fin 2 => (1 : ℝ))
      (μ := KA g) (ν := KB g)
  simp_rw [he]
  exact integral_probe_pair R hR x a hij

private theorem integral_right_pair {N : ℕ} (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (a b : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    (∫ w, alleleSign (w.2 i) * alleleSign (w.2 j) ∂(fullARGGenealogyLaw N R).bind
      (twoProbePIMObservationKernel x y (PMF.uniformOfFintype (Fin 2))
        (PMF.uniformOfFintype (Fin 2)) a b)) = (1 + (b : ℝ))⁻¹ := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let KA := probePIMObservationKernel (N := N) x π a
  let KB := probePIMObservationKernel (N := N) y π b
  let := probePIMObservationKernel_isMarkov (N := N) x π a
  let := probePIMObservationKernel_isMarkov (N := N) y π b
  let μ := fullARGGenealogyLaw N R
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit μ
  let f (w : Fin N → Fin 2) : ℝ := alleleSign (w i) * alleleSign (w j)
  have hi : Integrable (fun w => f w.2) ((K ∘ₖ ν) ()) := Integrable.of_finite
  change (∫ w, f w.2 ∂((K ∘ₖ ν) ())) = _
  rw [Kernel.integral_comp hi]
  change (∫ g, (∫ w, f w.2 ∂(KA.prod KB) g) ∂μ) = _
  have he (g : Genealogy N) : (∫ w, f w.2 ∂(KA.prod KB) g) = ∫ w, f w ∂KB g := by
    rw [Kernel.prod_apply]
    simpa using integral_prod_mul (fun _ : Fin N → Fin 2 => (1 : ℝ)) f
      (μ := KA g) (ν := KB g)
  simp_rw [he]
  exact integral_probe_pair R hR y b hij

theorem fullARGBiallelicMass_left_pair_moment {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    twoSiteMoment (fullARGBiallelicMass R x y a b) {i,j} ∅ = (1 + (a : ℝ))⁻¹ := by
  rw [← integral_left_pair R hR x y a b hij]
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit (fullARGGenealogyLaw N R)
  let μ := (K ∘ₖ ν) ()
  have : IsProbabilityMeasure μ := inferInstance
  unfold twoSiteMoment
  change (∑ w, μ.real {w} * _) = ∫ w, alleleSign (w.1 i) * alleleSign (w.1 j) ∂μ
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro w _
  simp [subsetSign, Finset.prod_insert, hij, smul_eq_mul]

theorem fullARGBiallelicMass_right_pair_moment {N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    twoSiteMoment (fullARGBiallelicMass R x y a b) ∅ {i,j} = (1 + (b : ℝ))⁻¹ := by
  rw [← integral_right_pair R hR x y a b hij]
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit (fullARGGenealogyLaw N R)
  let μ := (K ∘ₖ ν) ()
  have : IsProbabilityMeasure μ := inferInstance
  unfold twoSiteMoment
  change (∑ w, μ.real {w} * _) = ∫ w, alleleSign (w.2 i) * alleleSign (w.2 j) ∂μ
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro w _
  simp [subsetSign, Finset.prod_insert, hij, smul_eq_mul]

end Rhone.Coalescent.BiallelicObservation
