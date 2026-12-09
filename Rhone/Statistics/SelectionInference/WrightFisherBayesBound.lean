/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.Probability.Fisher.VanTrees
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Count
/-! # Bayesian risk from selected Wright-Fisher path information -/

@[expose] public section
namespace Rhone.Statistics.WrightFisherBayesBound
open MeasureTheory Rhone.MarkovChain Rhone.Probability.Fisher
open scoped BigOperators

theorem wf_pathFisherInformation_le
    (N n : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    FinChain.pathFisherInformation (wfSelectedChain N) s n i ≤ (n : ℝ) * (N : ℝ) / 4 := by
  classical
  rw [wf_pathFisherInformation]
  have hrow (j : Fin (N + 1)) :
      (N : ℝ) * wfSelectedFrequency s ((j : ℝ) / N) *
        (1 - wfSelectedFrequency s ((j : ℝ) / N)) ≤ (N : ℝ) / 4 := by
    have hq := sq_nonneg (wfSelectedFrequency s ((j : ℝ) / N) - 1 / 2)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_nonneg hN hq]
  calc
    _ ≤ ∑ k ∈ Finset.range n, (N : ℝ) / 4 := by
      apply Finset.sum_le_sum
      intro k _
      have hm := (wfSelectedChain N s).expectN_mono k hrow i
      simpa only [FinChain.expectN_const] using hm
    _ = (n : ℝ) * (N : ℝ) / 4 := by simp [mul_div_assoc]

theorem wf_jointScoreInformation_eq
    (N n : ℕ) (i : Fin (N + 1))
    (M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))))
    (prior : ℝ → ℝ)
    (hfactor : ∀ s ω, M.density s ω =
      prior s * (wfSelectedChain N s).finitePathMass n i ω) :
    jointScoreInformation M =
      (∫ s : ℝ, (deriv prior s) ^ 2 / prior s) +
      ∫ s : ℝ, prior s * FinChain.pathFisherInformation (wfSelectedChain N) s n i := by
  classical
  let q : ℝ → Rhone.Probability.FiniteDivergence.FiniteLaw (Fin n → Fin (N + 1)) :=
    fun s => FinChain.finitePathLaw (wfSelectedChain N s) n i
  have hfac (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      M.density s ω = prior s * (q s).mass ω := hfactor s ω
  have hprior (s : ℝ) : prior s = ∑ ω : Fin n → Fin (N + 1), M.density s ω := by
    symm
    simp_rw [hfac]
    rw [← Finset.mul_sum, (q s).total, mul_one]
  have hpriorHD (s : ℝ) : HasDerivAt prior (∑ ω, M.derivative s ω) s := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) fun ω _ => M.hasDeriv s ω
    simpa only [← hprior] using! hh
  have hpriorNN (s : ℝ) : 0 ≤ prior s := by
    rw [hprior]
    exact Finset.sum_nonneg fun ω _ => M.nonneg s ω
  have hqHD (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      HasDerivAt (fun t => (q t).mass ω) (deriv (fun t => (q t).mass ω) s) s :=
    (FinChain.finitePathMass_differentiableAt (wfSelectedChain N) s
      (fun a b => (hasDerivAt_wfSelectedRow N s a b).differentiableAt) n i ω).hasDerivAt
  have hsumdq (s : ℝ) : ∑ ω, deriv (fun t => (q t).mass ω) s = 0 := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) fun ω _ => hqHD s ω
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ))
        (∑ ω, deriv (fun t => (q t).mass ω) s) s := by
      simpa only [Rhone.Probability.FiniteDivergence.FiniteLaw.total] using hh
    exact hc.unique (hasDerivAt_const s (1 : ℝ))
  have hderiv (s : ℝ) (ω : Fin n → Fin (N + 1)) : M.derivative s ω =
      deriv prior s * (q s).mass ω + prior s * deriv (fun t => (q t).mass ω) s := by
    have hh := (hpriorHD s).differentiableAt.hasDerivAt.fun_mul (hqHD s ω)
    have hm : HasDerivAt (fun t => M.density t ω)
        (deriv prior s * (q s).mass ω + prior s * deriv (fun t => (q t).mass ω) s) s := by
      simpa only [← hfac] using! hh
    exact (M.hasDeriv s ω).unique hm
  have hpoint (s : ℝ) (ω : Fin n → Fin (N + 1)) :
      M.derivative s ω ^ 2 / M.density s ω =
        (deriv prior s ^ 2 / prior s) * (q s).mass ω +
          2 * deriv prior s * deriv (fun t => (q t).mass ω) s +
          prior s * (deriv (fun t => (q t).mass ω) s ^ 2 / (q s).mass ω) := by
    rw [hderiv, hfac]
    by_cases hp : prior s = 0
    · have hm : IsLocalMin prior s :=
        Filter.Eventually.of_forall fun t => by simpa [hp] using hpriorNN t
      simp [hp, hm.deriv_eq_zero]
    · by_cases hq : (q s).mass ω = 0
      · have hm : IsLocalMin (fun t => (q t).mass ω) s :=
          Filter.Eventually.of_forall fun t => by simpa [hq] using (q t).nonneg ω
        simp [hq, hm.deriv_eq_zero]
      · field_simp [hp, hq]
        ring
  have hident (s : ℝ) : (∑ ω, M.derivative s ω ^ 2 / M.density s ω) =
      deriv prior s ^ 2 / prior s +
        prior s * FinChain.pathFisherInformation (wfSelectedChain N) s n i := by
    change (∑ ω, M.derivative s ω ^ 2 / M.density s ω) =
      deriv prior s ^ 2 / prior s + prior s *
        ∑ ω, deriv (fun t => (q t).mass ω) s ^ 2 / (q s).mass ω
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, (q s).total, hsumdq s]
    simp
  have hlikNN (s : ℝ) : 0 ≤ FinChain.pathFisherInformation (wfSelectedChain N) s n i := by
    change 0 ≤ ∑ ω, deriv (fun t => (q t).mass ω) s ^ 2 / (q s).mass ω
    exact Finset.sum_nonneg fun ω _ => div_nonneg (sq_nonneg _) ((q s).nonneg ω)
  have hSInt : Integrable (fun s : ℝ => ∑ ω, M.derivative s ω ^ 2 / M.density s ω) :=
    integrable_finsetSum _ fun ω _ => M.information_inner_integrable ω
  have hpriorMeas : Measurable prior :=
    (show Differentiable ℝ prior from fun s => (hpriorHD s).differentiableAt).continuous.measurable
  have hpriorFIInt : Integrable (fun s : ℝ => deriv prior s ^ 2 / prior s) := by
    apply hSInt.mono' (((measurable_deriv prior).pow_const 2).div hpriorMeas).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun s => by
      change ‖deriv prior s ^ 2 / prior s‖ ≤ ∑ ω, M.derivative s ω ^ 2 / M.density s ω
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hpriorNN s)), hident]
      exact le_add_of_nonneg_right (mul_nonneg (hpriorNN s) (hlikNN s))
  have hWInt : Integrable (fun s : ℝ => prior s *
      FinChain.pathFisherInformation (wfSelectedChain N) s n i) := by
    have hh := hSInt.sub hpriorFIInt
    exact hh.congr (Filter.Eventually.of_forall fun s => by
      change (∑ ω, M.derivative s ω ^ 2 / M.density s ω) - deriv prior s ^ 2 / prior s =
        prior s * FinChain.pathFisherInformation (wfSelectedChain N) s n i
      rw [hident]
      ring)
  have hinfo : jointScoreInformation M =
      ∫ ω, (∫ s, M.derivative s ω ^ 2 / M.density s ω) ∂Measure.count := by
    unfold jointScoreInformation fisherScoreIntegral
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        have hh : HasDerivAt (fun t => M.density (s + t) ω) (M.derivative s ω) 0 := by
          simpa only [Function.comp_apply, mul_one, id_eq] using!
            (M.hasDeriv s ω).comp_of_eq 0
            ((hasDerivAt_id (0 : ℝ)).const_add s) (by simp)
        simp [hh.deriv]
  rw [hinfo, integral_count, ← integral_finsetSum _ (fun ω _ => M.information_inner_integrable ω)]
  simp_rw [hident]
  exact integral_add hpriorFIInt hWInt

theorem wf_jointScoreInformation_le
    (N n : ℕ) (i : Fin (N + 1))
    (M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))))
    (prior : ℝ → ℝ)
    (hfactor : ∀ s ω, M.density s ω =
      prior s * (wfSelectedChain N s).finitePathMass n i ω) :
    jointScoreInformation M ≤ (∫ s : ℝ, (deriv prior s) ^ 2 / prior s) + (n : ℝ) * (N : ℝ) / 4 := by
  classical
  have hprior (s : ℝ) : prior s = ∑ ω : Fin n → Fin (N + 1), M.density s ω := by
    symm
    simp_rw [hfactor]
    rw [← Finset.mul_sum, FinChain.sum_finitePathMass, mul_one]
  have hpriorNN (s : ℝ) : 0 ≤ prior s := by
    rw [hprior]
    exact Finset.sum_nonneg fun ω _ => M.nonneg s ω
  have hpriorInt : Integrable prior := by
    have hh := integrable_finsetSum Finset.univ fun ω _ => M.mass_inner_integrable ω
    simpa only [← hprior] using! hh
  have hpriorNorm : (∫ s : ℝ, prior s) = 1 := by
    calc
      (∫ s : ℝ, prior s) = ∫ s : ℝ, ∑ ω : Fin n → Fin (N + 1), M.density s ω :=
        integral_congr_ae (Filter.Eventually.of_forall hprior)
      _ = ∑ ω : Fin n → Fin (N + 1), ∫ s : ℝ, M.density s ω :=
        integral_finsetSum _ fun ω _ => M.mass_inner_integrable ω
      _ = 1 := by simpa only [integral_count] using M.normalization
  have hlikNN (s : ℝ) : 0 ≤ FinChain.pathFisherInformation (wfSelectedChain N) s n i := by
    unfold FinChain.pathFisherInformation fisherScore
    exact Finset.sum_nonneg fun ω _ => div_nonneg (sq_nonneg _)
      (FinChain.finitePathMass_nonneg (wfSelectedChain N s) n i ω)
  have hw : (∫ s : ℝ, prior s *
      FinChain.pathFisherInformation (wfSelectedChain N) s n i) ≤ (n : ℝ) * (N : ℝ) / 4 := by
    calc
      _ ≤ ∫ s : ℝ, prior s * ((n : ℝ) * (N : ℝ) / 4) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun s => mul_nonneg (hpriorNN s) (hlikNN s))
          (hpriorInt.mul_const _) (Filter.Eventually.of_forall fun s =>
            mul_le_mul_of_nonneg_left (wf_pathFisherInformation_le N n s i) (hpriorNN s))
      _ = (n : ℝ) * (N : ℝ) / 4 := by
        rw [integral_mul_const, hpriorNorm, one_mul]
  rw [wf_jointScoreInformation_eq N n i M prior hfactor]
  linarith

theorem wf_vanTrees_lower
    (N n : ℕ) (i : Fin (N + 1))
    (M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))))
    (prior : ℝ → ℝ)
    (hfactor : ∀ s ω, M.density s ω =
      prior s * (wfSelectedChain N s).finitePathMass n i ω)
    (T : (Fin n → Fin (N + 1)) → ℝ) (hT : BayesianEstimatorRegular M T) :
    0 < (∫ s : ℝ, (deriv prior s) ^ 2 / prior s) + (n : ℝ) * (N : ℝ) / 4 ∧
      1 / ((∫ s : ℝ, (deriv prior s) ^ 2 / prior s) + (n : ℝ) * (N : ℝ) / 4) ≤ bayesRisk M T := by
  have hv := vanTrees_joint M T hT
  have hu := wf_jointScoreInformation_le N n i M prior hfactor
  have hrisk : 0 ≤ bayesRisk M T := by
    unfold bayesRisk
    exact integral_nonneg fun ω => integral_nonneg fun s =>
      mul_nonneg (sq_nonneg _) (M.nonneg s ω)
  have hbound : 1 ≤ bayesRisk M T *
      ((∫ s : ℝ, deriv prior s ^ 2 / prior s) + (n : ℝ) * (N : ℝ) / 4) :=
    hv.trans (mul_le_mul_of_nonneg_left hu hrisk)
  have hpos : 0 < (∫ s : ℝ, deriv prior s ^ 2 / prior s) + (n : ℝ) * (N : ℝ) / 4 := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hrisk (le_of_not_gt hn)
    linarith
  refine ⟨hpos, ?_⟩
  apply (div_le_iff₀ hpos).2
  nlinarith only [hbound]

end Rhone.Statistics.WrightFisherBayesBound
