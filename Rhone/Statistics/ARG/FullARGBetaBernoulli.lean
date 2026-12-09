/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.OneSiteBiallelic
public import Rhone.Diffusion.WrightFisher.Mutation.Beta

/-! # The stationary Beta–Bernoulli law of an ARG marginal -/

@[expose] public section

namespace Rhone.Statistics

open Finset Rhone.Coalescent.BiallelicObservation Rhone.Coalescent.IntervalProcess
  Rhone.Coalescent.SmcPrime

open MeasureTheory ProbabilityTheory Polynomial
open Rhone.Diffusion
open scoped NNReal

noncomputable def betaCenteredMoment (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, (1 - 2 * x) ^ n ∂betaMeasure (a/2) (a/2)

private noncomputable def centerPoly : ℝ[X] := 1 - C 2 * X

private theorem center_eval (x : ℝ) : centerPoly.eval x = 1 - 2 * x := by simp [centerPoly]

private theorem center_deriv : centerPoly.derivative = C (-2) := by
  simp [centerPoly]

private theorem center_eval_deriv (n : ℕ) (x : ℝ) :
    ((centerPoly ^ (n+1)).derivative).eval x =
      -2 * (n + 1 : ℝ) * (1 - 2*x)^n := by
  rw [Polynomial.derivative_pow]
  simp [center_eval, center_deriv]
  ring

private theorem center_eval_deriv_two (n : ℕ) (x : ℝ) :
    ((centerPoly ^ (n+2)).derivative.derivative).eval x =
      4 * (n + 1 : ℝ) * (n + 2 : ℝ) * (1 - 2*x)^n := by
  rw [Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_mul,
    Polynomial.derivative_pow]
  simp [center_eval, center_deriv]
  ring

private theorem gen_center_pow (a : ℝ) (n : ℕ) (x : ℝ) :
    wfSelectionMutationGenerator 0 (a/2) (a/2) (fun z => (centerPoly^(n+2)).eval z) x =
      (n+2 : ℝ) / 2 * ((n+1 : ℝ) * (1 - 2*x)^n -
        (n+1+a : ℝ) * (1 - 2*x)^(n+2)) := by
  rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv,
    center_eval_deriv_two]
  rw [show n+2 = (n+1)+1 by omega, center_eval_deriv]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [pow_add (1-2*x) n (1+1)]
  norm_num
  ring

theorem betaCenteredMoment_succ_two {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (n+1+a : ℝ) * betaCenteredMoment a (n+2) =
      (n+1 : ℝ) * betaCenteredMoment a n := by
  have hpos : 0 < a / 2 := by positivity
  have hm := integral_wfSelectionMutationGenerator_betaMeasure hpos hpos (centerPoly^(n+2))
  let μ := betaMeasure (a/2) (a/2)
  let : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasureBeta hpos hpos
  have hrestrict : μ.restrict (Set.Icc (0 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl _ _))
  have hi (k : ℕ) : Integrable (fun x : ℝ => (1 - 2*x)^k) μ := by
    rw [← hrestrict]
    have hct : Continuous (fun x : ℝ => (1 - 2*x)^k) := by fun_prop
    exact hct.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [gen_center_pow] at hm
  change ∫ x, (n+2 : ℝ) / 2 * ((n+1 : ℝ) * (1 - 2*x)^n -
      (n+1+a : ℝ) * (1 - 2*x)^(n+2)) ∂μ = 0 at hm
  rw [integral_const_mul, integral_sub ((hi n).const_mul _) ((hi (n+2)).const_mul _),
    integral_const_mul, integral_const_mul] at hm
  have hn : (n+2 : ℝ) / 2 ≠ 0 := by positivity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hn)).symm

theorem betaCenteredMoment_one {a : ℝ} (ha : 0 < a) : betaCenteredMoment a 1 = 0 := by
  have hpos : 0 < a / 2 := by positivity
  have hh := integral_wfSelectionMutationGenerator_betaMeasure hpos hpos centerPoly
  have hG (x : ℝ) :
      wfSelectionMutationGenerator 0 (a/2) (a/2) (fun z => centerPoly.eval z) x =
        (-a / 2) * (1-2*x)^1 := by
    rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv, center_deriv]
    simp
    ring
  simp_rw [hG] at hh
  rw [integral_const_mul] at hh
  have hn : (-a / 2) ≠ 0 := by exact div_ne_zero (neg_ne_zero.mpr ha.ne') (by norm_num)
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem betaCenteredMoment_eq_oddCarrierPotential {a : ℝ} (ha : 0 < a) (n : ℕ) :
    betaCenteredMoment a n = if Even n then oddCarrierPotential a n else 0 := by
  have hpos : 0 < a / 2 := by positivity
  let := ProbabilityTheory.isProbabilityMeasureBeta hpos hpos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with (_ | _ | n)
    · simp [betaCenteredMoment, oddCarrierPotential]
    · simp [betaCenteredMoment_one ha, Nat.even_iff]
    have hrec := betaCenteredMoment_succ_two ha n
    have hden : (n+1+a : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden
    rw [hrec, ih n (by omega)]
    have he : Even (n+2) ↔ Even n := by simp [Nat.even_iff]
    by_cases hn : Even n
    · have hh : Even (n+2) := he.mpr hn
      simp only [hn, hh, ite_true]
      have hp := oddCarrierPotential_oddDrop ha.le (n := n+2) (by omega) hh
      rw [Nat.cast_choose_two, show n+2-2 = n by omega] at hp
      push_cast at hp
      have hn2 : (n+2 : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn2
      linear_combination 2 * hp
    · have hh : ¬ Even (n+2) := fun h => hn (he.mp h)
      simp [hn, hh]

noncomputable def betaBernoulliPatternMass {N : ℕ} (a : ℝ) (w : Fin N → Fin 2) : ℝ :=
  ∫ x, ∏ i, if w i = 0 then 1 - x else x ∂betaMeasure (a/2) (a/2)

theorem betaBernoulliPattern_sign_moment {N : ℕ} {a : ℝ} (ha : 0 < a)
    (S : Finset (Fin N)) :
    (∑ w : Fin N → Fin 2, betaBernoulliPatternMass a w * subsetSign S w) =
      betaCenteredMoment a S.card := by
  classical
  let μ := betaMeasure (a/2) (a/2)
  have hapos : 0 < a / 2 := by positivity
  let : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasureBeta hapos hapos
  let P (w : Fin N → Fin 2) (x : ℝ) : ℝ := ∏ i, if w i = 0 then 1 - x else x
  have hrestrict : μ.restrict (Set.Icc (0 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl _ _))
  have hP (w : Fin N → Fin 2) : Integrable (P w) μ := by
    rw [← hrestrict]
    have hCon : Continuous (P w) := by
      apply continuous_finsetProd
      intro i _
      by_cases hi : w i = 0
      · simp only [hi, ite_true]
        fun_prop
      · simp only [hi, ite_false]
        exact continuous_id
    exact hCon.continuousOn.integrableOn_compact isCompact_Icc
  change (∑ w, (∫ x, P w x ∂μ) * subsetSign S w) = _
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum univ (fun w _ => (hP w).mul_const _)]
  apply integral_congr_ae
  filter_upwards [] with x
  let f (i : Fin N) (b : Fin 2) :=
    (if b = 0 then 1-x else x) * (if i ∈ S then alleleSign b else 1)
  have hprod (w : Fin N → Fin 2) : P w x * subsetSign S w = ∏ i, f i (w i) := by
    unfold subsetSign
    rw [show (∏ i ∈ S, alleleSign (w i)) =
        ∏ i : Fin N, if i ∈ S then alleleSign (w i) else 1 by
      rw [← Finset.prod_filter]
      simp]
    exact (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hf (i : Fin N) : (∑ b, f i b) = if i ∈ S then 1 - 2*x else 1 := by
    rw [Fin.sum_univ_two]
    by_cases hi : i ∈ S
    · simp [f, hi, alleleSign]
      ring
    · simp [f, hi]
  simp_rw [hf]
  rw [← Finset.prod_filter]
  simp

theorem fullARG_biallelicPattern_eq_betaBernoulli {N : ℕ}
    (R : ℝ) (hR : 0 ≤ R) (q : GenomicProbe) (a : ℝ≥0) (ha : 0 < a) (w : Fin N → Fin 2) :
    ((fullARGGenealogyLaw N R).bind
      (probePIMObservationKernel q (PMF.uniformOfFintype (Fin 2)) a)).real {w} =
      betaBernoulliPatternMass (a : ℝ) w := by
  classical
  let μ := (fullARGGenealogyLaw N R).bind
    (probePIMObservationKernel q (PMF.uniformOfFintype (Fin 2)) a)
  let π := PMF.uniformOfFintype (Fin 2)
  let K := probePIMObservationKernel (N := N) q π a
  let ν : Kernel Unit (Genealogy N) := Kernel.const Unit (fullARGGenealogyLaw N R)
  let := probePIMObservationKernel_isMarkov (N := N) q π a
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((K ∘ₖ ν) ())
    infer_instance
  let p : (Fin N → Fin 2) → ℝ := fun v => μ.real {v}
  let f := betaBernoulliPatternMass (N := N) (a : ℝ)
  have hmoment (S : Finset (Fin N)) :
      (∑ v, p v * subsetSign S v) = ∑ v, f v * subsetSign S v := by
    rw [betaBernoulliPattern_sign_moment (show 0 < (a : ℝ) from ha),
      betaCenteredMoment_eq_oddCarrierPotential
      (show 0 < (a : ℝ) from ha)]
    rw [← fullARG_sign_product_moment R hR q a S]
    exact (integral_fintype Integrable.of_finite).symm
  have hInv (m : (Fin N → Fin 2) → ℝ) :
      (∑ S : Finset (Fin N), subsetSign S w * ∑ v, m v * subsetSign S v) = 2 ^ N * m w := by
    calc
      _ = ∑ v, m v * ∑ S : Finset (Fin N), subsetSign S w * subsetSign S v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by
        simp only [signResolution]
        rw [Finset.sum_eq_single w]
        · simp [mul_comm]
        · intro v _ hv
          simp [Ne.symm hv]
        · simp
  apply mul_left_cancel₀ (show (2 : ℝ)^N ≠ 0 by positivity)
  change 2 ^ N * p w = 2 ^ N * f w
  rw [← hInv p, ← hInv f]
  simp_rw [hmoment]

end Rhone.Statistics
