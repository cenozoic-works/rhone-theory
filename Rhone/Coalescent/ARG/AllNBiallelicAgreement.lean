/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.BiallelicThreeSampleCriterion
public import Rhone.Coalescent.ARG.ParityPath
public import Rhone.Coalescent.TypedSampling.TypedParitySolution

/-! # Recovery of the full biallelic two-probe law from even moments -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset MeasureTheory ProbabilityTheory IntervalProcess SmcPrime TypedAncestralChain
  TwoLocusGenealogy Rhone.Probability SmcBound
open scoped NNReal

private theorem fullARGBiallelicMass_eq_qProb_of_even_moments {N : ℕ} (R : ℝ) (x y : GenomicProbe)
    (a b : ℝ≥0) {ρ : ℝ} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (hρ : 0 ≤ ρ)
    (h : ∀ S T : Finset (Fin N), Even S.card → Even T.card →
      twoSiteMoment (fullARGBiallelicMass R x y a b) S T =
        twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ) ρ) S T) :
    fullARGBiallelicMass (N := N) R x y a b = qProbBiallelicMass (a : ℝ) (b : ℝ) ρ := by
  have hm (S T : Finset (Fin N)) : twoSiteMoment (fullARGBiallelicMass R x y a b) S T =
      twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ) ρ) S T := by
    by_cases heS : Even S.card
    · by_cases heT : Even T.card
      · exact h S T heS heT
      · have ho : Odd S.card ∨ Odd T.card := Or.inr (Nat.not_even_iff_odd.mp heT)
        rw [fullARGBiallelicMass_odd_moment R x y a b S T ho,
          qProbBiallelicMass_odd_moment ha hb hρ S T ho]
    · have ho : Odd S.card ∨ Odd T.card := Or.inl (Nat.not_even_iff_odd.mp heS)
      rw [fullARGBiallelicMass_odd_moment R x y a b S T ho,
        qProbBiallelicMass_odd_moment ha hb hρ S T ho]
  funext w
  apply mul_left_cancel₀ (show (2 : ℝ)^N * (2 : ℝ)^N ≠ 0 by positivity)
  rw [← twoSiteMoment_inversion, ← twoSiteMoment_inversion]
  simp_rw [hm]

private theorem smcPrime_qProb_event_tv_of_mass_eq {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (a b : ℝ≥0) {ρ : ℝ}
    (h : fullARGBiallelicMass (N := N) R x y a b = qProbBiallelicMass (a : ℝ) (b : ℝ) ρ)
    (E : Finset ((Fin N → Fin 2) × (Fin N → Fin 2))) :
    |((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real (↑E) -
      ∑ w ∈ E, qProbBiallelicMass (a : ℝ) (b : ℝ) ρ w| ≤
      min 1 (R ^ 2 * quadraticCoefficient (N - 1)) := by
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let U := (fullARGGenealogyLaw N R).bind K
  let V := (smcPrimeGenealogyLaw N R).bind K
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  have hTv := twoProbePIMObservation_ARG_smcPrime_tv x y (N := N) hN R hR π π a b
  have hm := (eventTV_le_iff U V _).mp hTv (↑E) E.measurableSet
  change |V.real (↑E) - _| ≤ _
  rw [← h]
  change |V.real (↑E) - ∑ w ∈ E, U.real {w}| ≤ _
  rw [sum_measureReal_singleton, abs_sub_comm]
  have hnonneg := (doubleBound_nonneg R hR (N-1)).trans (doubleBound_le_min R hR (N-1))
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hm

theorem fullARGBiallelicMass_eq_qProb {N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    fullARGBiallelicMass (N := N) R x y a b =
      qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) := by
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨ψ, hψ, hbound⟩ := ParityCount.globally_bounded_solution_exists N hρ ha' hb'
  apply fullARGBiallelicMass_eq_qProb_of_even_moments R x y a b ha' hb' hρ
  intro S T hS hT
  rw [show twoSiteMoment (qProbBiallelicMass (a : ℝ) (b : ℝ) ρ) S T =
      ψ (ParityCount.fromOddIds S T) from
    qProb_signMoment_eq_parityPotential ha' hb' hρ S T hS hT hψ]
  let π := PMF.uniformOfFintype (Fin 2)
  let K := twoProbePIMObservationKernel (N := N) x y π π a b
  let μ := (fullARGGenealogyLaw N R).bind K
  let := twoProbePIMObservationKernel_isMarkov (N := N) x y π π a b
  rw [← fullARG_jointEvenSignMoment_eq_parityPotential R hR x y hxy a b S T hS hT hψ hbound]
  change (∑ w, μ.real {w} * _) = ∫ w, _ ∂μ
  rw [integral_fintype Integrable.of_finite]
  simp [subsetSign, smul_eq_mul]

theorem smcPrime_qProb_event_tv {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (E : Finset ((Fin N → Fin 2) × (Fin N → Fin 2))) :
    |((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real (↑E) -
      ∑ w ∈ E, qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) w| ≤
      min 1 (R ^ 2 * quadraticCoefficient (N - 1)) :=
  smcPrime_qProb_event_tv_of_mass_eq hN hR x y a b
    (fullARGBiallelicMass_eq_qProb hR x y hxy a b ha hb) E

theorem smcPrime_qProb_atom_tv {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b)
    (w : (Fin N → Fin 2) × (Fin N → Fin 2)) :
    |((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real {w} -
      qProbBiallelicMass (a : ℝ) (b : ℝ) (R * ((y.val : ℝ) - (x.val : ℝ))) w| ≤
      min 1 (R ^ 2 * quadraticCoefficient (N - 1)) := by
  classical
  simpa using smcPrime_qProb_event_tv hN hR x y hxy a b ha hb {w}

theorem smcPrime_q_event_tv {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ))
    (E : Finset ((Fin N → Fin 2) × (Fin N → Fin 2))) :
    |((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real (↑E) -
      ∑ w ∈ E, Rhone.LinearAlgebra.Recursion.q
        (πA := fun _ : Fin 2 => 1 / 2) (πB := fun _ : Fin 2 => 1 / 2) ha hb
        (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))) (cSample w.1 w.2)| ≤
      min 1 (R ^ 2 * quadraticCoefficient (N - 1)) := by
  have hρ : 0 ≤ R * ((y.val : ℝ) - (x.val : ℝ)) :=
    mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  let π : Fin 2 → ℝ := fun _ => 1 / 2
  have hπ₀ (i : Fin 2) : 0 ≤ π i := by norm_num [π]
  have hπ₁ : ∑ i, π i = 1 := by norm_num [π, Fin.sum_univ_two]
  have h := smcPrime_qProb_event_tv hN hR x y hxy a b
    (by exact_mod_cast ha) (by exact_mod_cast hb) E
  have hq := qProb_eq_q ha hb hρ hπ₀ hπ₁ hπ₀ hπ₁
  dsimp only [π] at hq
  simpa only [qProbBiallelicMass, hq] using h

theorem smcPrime_q_atom_tv {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    (x y : GenomicProbe) (hxy : x < y) (a b : ℝ≥0) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ))
    (w : (Fin N → Fin 2) × (Fin N → Fin 2)) :
    |((smcPrimeGenealogyLaw N R).bind (twoProbePIMObservationKernel x y
         (PMF.uniformOfFintype (Fin 2)) (PMF.uniformOfFintype (Fin 2)) a b)).real {w} -
      Rhone.LinearAlgebra.Recursion.q
        (πA := fun _ : Fin 2 => 1 / 2) (πB := fun _ : Fin 2 => 1 / 2) ha hb
        (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))) (cSample w.1 w.2)| ≤
      min 1 (R ^ 2 * quadraticCoefficient (N - 1)) := by
  classical
  simpa using smcPrime_q_event_tv hN hR x y hxy a b ha hb {w}

end Rhone.Coalescent.BiallelicObservation
