/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Data.Matrix.Mul
public import Rhone.Statistics.EvolutionaryForecasting

/-! # Causal evolutionary counterfactuals and collateral-sensitivity drug-cycling steering -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.EvolutionaryCounterfactuals

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open Rhone.Statistics.EvolutionaryForecasting

section EvolutionarySCM

noncomputable def lawMean {Ω : Type*} [Fintype Ω] (P : Law Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω, P.mass ω * X ω

noncomputable def lawCov {Ω : Type*} [Fintype Ω] (P : Law Ω) (X Y : Ω → ℝ) : ℝ :=
  ∑ ω, P.mass ω * (X ω - lawMean P X) * (Y ω - lawMean P Y)

noncomputable def lawVar {Ω : Type*} [Fintype Ω] (P : Law Ω) (X : Ω → ℝ) : ℝ :=
  lawCov P X X

theorem lawMean_const {Ω : Type*} [Fintype Ω] (P : Law Ω) (c : ℝ) :
    lawMean P (fun _ => c) = c := by
  simp [lawMean, ← Finset.sum_mul, P.total]

theorem lawMean_add {Ω : Type*} [Fintype Ω] (P : Law Ω) (X Y : Ω → ℝ) :
    lawMean P (fun ω => X ω + Y ω) = lawMean P X + lawMean P Y := by
  simp only [lawMean, mul_add, Finset.sum_add_distrib]

theorem lawMean_const_mul {Ω : Type*} [Fintype Ω] (P : Law Ω) (c : ℝ) (X : Ω → ℝ) :
    lawMean P (fun ω => c * X ω) = c * lawMean P X := by
  simp only [lawMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem lawCov_symm {Ω : Type*} [Fintype Ω] (P : Law Ω) (X Y : Ω → ℝ) :
    lawCov P X Y = lawCov P Y X := by
  unfold lawCov
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem lawCov_const_left {Ω : Type*} [Fintype Ω] (P : Law Ω) (c : ℝ) (Y : Ω → ℝ) :
    lawCov P (fun _ => c) Y = 0 := by
  simp [lawCov, lawMean_const]

theorem lawCov_add_left {Ω : Type*} [Fintype Ω] (P : Law Ω) (X₁ X₂ Y : Ω → ℝ) :
    lawCov P (fun ω => X₁ ω + X₂ ω) Y = lawCov P X₁ Y + lawCov P X₂ Y := by
  unfold lawCov
  rw [lawMean_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem lawCov_const_mul_left {Ω : Type*} [Fintype Ω] (P : Law Ω) (c : ℝ) (X Y : Ω → ℝ) :
    lawCov P (fun ω => c * X ω) Y = c * lawCov P X Y := by
  unfold lawCov
  rw [lawMean_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem lawVar_nonneg {Ω : Type*} [Fintype Ω] (P : Law Ω) (X : Ω → ℝ) :
    0 ≤ lawVar P X := by
  unfold lawVar lawCov
  refine Finset.sum_nonneg fun ω _ => ?_
  have h : P.mass ω * (X ω - lawMean P X) * (X ω - lawMean P X) =
      P.mass ω * (X ω - lawMean P X) ^ 2 := by ring
  rw [h]
  exact mul_nonneg (P.nonneg ω) (sq_nonneg _)

theorem lawCov_sq_le_mul_lawVar {Ω : Type*} [Fintype Ω] (P : Law Ω) (X Y : Ω → ℝ) :
    (lawCov P X Y) ^ 2 ≤ lawVar P X * lawVar P Y := by
  let a : Ω → ℝ := fun ω => Real.sqrt (P.mass ω) * (X ω - lawMean P X)
  let b : Ω → ℝ := fun ω => Real.sqrt (P.mass ω) * (Y ω - lawMean P Y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hab : ∑ ω : Ω, a ω * b ω = lawCov P X Y := by
    unfold lawCov
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [a, b]
    calc
      Real.sqrt (P.mass ω) * (X ω - lawMean P X) *
          (Real.sqrt (P.mass ω) * (Y ω - lawMean P Y))
        = (Real.sqrt (P.mass ω) * Real.sqrt (P.mass ω)) *
            (X ω - lawMean P X) * (Y ω - lawMean P Y) := by ring
      _ = P.mass ω * (X ω - lawMean P X) * (Y ω - lawMean P Y) := by
            rw [Real.mul_self_sqrt (P.nonneg ω)]
  have haa : ∑ ω : Ω, a ω ^ 2 = lawVar P X := by
    unfold lawVar lawCov
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [a]
    calc
      (Real.sqrt (P.mass ω) * (X ω - lawMean P X)) ^ 2
        = (Real.sqrt (P.mass ω) * Real.sqrt (P.mass ω)) *
            (X ω - lawMean P X) * (X ω - lawMean P X) := by ring
      _ = P.mass ω * (X ω - lawMean P X) * (X ω - lawMean P X) := by
            rw [Real.mul_self_sqrt (P.nonneg ω)]
  have hbb : ∑ ω : Ω, b ω ^ 2 = lawVar P Y := by
    unfold lawVar lawCov
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [b]
    calc
      (Real.sqrt (P.mass ω) * (Y ω - lawMean P Y)) ^ 2
        = (Real.sqrt (P.mass ω) * Real.sqrt (P.mass ω)) *
            (Y ω - lawMean P Y) * (Y ω - lawMean P Y) := by ring
      _ = P.mass ω * (Y ω - lawMean P Y) * (Y ω - lawMean P Y) := by
            rw [Real.mul_self_sqrt (P.nonneg ω)]
  rwa [hab, haa, hbb] at hcs

theorem abs_lawCov_le_sqrt_mul_lawVar {Ω : Type*} [Fintype Ω] (P : Law Ω) (X Y : Ω → ℝ) :
    |lawCov P X Y| ≤ Real.sqrt (lawVar P X * lawVar P Y) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (lawCov_sq_le_mul_lawVar P X Y)

structure EvoSCM (Ω : Type*) [Fintype Ω] where
  prior : Law Ω
  genotype : Ω → ℝ
  confounder : Ω → ℝ
  env : Ω → ℝ
  traitFn : ℝ → ℝ → ℝ → ℝ
  fitnessFn : ℝ → ℝ → ℝ → ℝ → ℝ
  nextFreqFn : ℝ → ℝ → ℝ

def obsTrait {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (ω : Ω) : ℝ :=
  M.traitFn (M.genotype ω) (M.confounder ω) (M.env ω)

def obsFitness {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (ω : Ω) : ℝ :=
  M.fitnessFn (M.genotype ω) (obsTrait M ω) (M.confounder ω) (M.env ω)

def obsNextFreq {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (ω : Ω) : ℝ :=
  M.nextFreqFn (M.genotype ω) (obsFitness M ω)

def doTraitIntervene {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z : ℝ) : EvoSCM Ω where
  prior := M.prior
  genotype := M.genotype
  confounder := M.confounder
  env := M.env
  traitFn := fun _ _ _ => z
  fitnessFn := M.fitnessFn
  nextFreqFn := M.nextFreqFn

theorem doTraitIntervene_trait {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z : ℝ) (ω : Ω) :
    obsTrait (doTraitIntervene M z) ω = z :=
  rfl

theorem doTraitIntervene_fitness {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z : ℝ) (ω : Ω) :
    obsFitness (doTraitIntervene M z) ω =
      M.fitnessFn (M.genotype ω) z (M.confounder ω) (M.env ω) :=
  rfl

noncomputable def doFitnessMean {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z : ℝ) : ℝ :=
  lawMean M.prior (obsFitness (doTraitIntervene M z))

open scoped Classical in
noncomputable def obsCondEventProb {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z : ℝ) : ℝ :=
  ∑ ω, if obsTrait M ω = z then M.prior.mass ω else 0

open scoped Classical in
noncomputable def obsCondMean {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (X : Ω → ℝ) (z : ℝ) : ℝ :=
  (∑ ω, if obsTrait M ω = z then M.prior.mass ω * X ω else 0) /
    obsCondEventProb M z

open scoped Classical in
noncomputable def obsCondFitnessMean {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z : ℝ) : ℝ :=
  (∑ ω, if obsTrait M ω = z then M.prior.mass ω * obsFitness M ω else 0) /
    obsCondEventProb M z

open scoped Classical in
noncomputable def obsCondGivenConfProb {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z u : ℝ) : ℝ :=
  ∑ ω, if obsTrait M ω = z ∧ M.confounder ω = u then M.prior.mass ω else 0

open scoped Classical in
noncomputable def obsCondMeanGivenConf {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (X : Ω → ℝ)
    (z u : ℝ) : ℝ :=
  (∑ ω, if obsTrait M ω = z ∧ M.confounder ω = u then M.prior.mass ω * X ω else 0) /
    obsCondGivenConfProb M z u

open scoped Classical in
noncomputable def obsCondFitnessGivenConf {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z u : ℝ) : ℝ :=
  obsCondMeanGivenConf M (obsFitness M) z u

open scoped Classical in
noncomputable def confStratumProb {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (u : ℝ) : ℝ :=
  ∑ ω, if M.confounder ω = u then M.prior.mass ω else 0

open scoped Classical in
noncomputable def confStratumMean {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (X : Ω → ℝ)
    (u : ℝ) : ℝ :=
  (∑ ω, if M.confounder ω = u then M.prior.mass ω * X ω else 0) /
    confStratumProb M u

noncomputable def backdoorAdjustedFitnessMean {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (strata : Finset ℝ) (z : ℝ) : ℝ :=
  ∑ u ∈ strata, confStratumProb M u * obsCondFitnessGivenConf M z u

noncomputable def obsTraitSlope {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) : ℝ :=
  lawCov M.prior (obsFitness M) (obsTrait M) / lawVar M.prior (obsTrait M)

noncomputable def causalTraitSlope {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω) (z₁ z₂ : ℝ) : ℝ :=
  (doFitnessMean M z₂ - doFitnessMean M z₁) / (z₂ - z₁)

theorem causalTraitSlope_linear_eq {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (w₀ β_do α_U z₁ z₂ : ℝ)
    (hfit : ∀ g z u e, M.fitnessFn g z u e = w₀ + β_do * z + α_U * u + e)
    (hz : z₁ ≠ z₂) :
    causalTraitSlope M z₁ z₂ = β_do := by
  have hdo : ∀ z : ℝ,
      doFitnessMean M z =
        w₀ + β_do * z + α_U * lawMean M.prior M.confounder + lawMean M.prior M.env := by
    intro z
    unfold doFitnessMean
    have hfn : obsFitness (doTraitIntervene M z) =
        fun ω => (w₀ + β_do * z) + (α_U * M.confounder ω + M.env ω) := by
      funext ω
      rw [doTraitIntervene_fitness, hfit]
      ring
    rw [hfn, lawMean_add, lawMean_const, lawMean_add, lawMean_const_mul]
    ring
  unfold causalTraitSlope
  rw [hdo z₂, hdo z₁]
  have hne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [hne]
  ring

theorem doFitnessMean_eq_obsCond_of_unconfounded {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (w₀ β_do α_U z : ℝ)
    (hfit : ∀ g z' u e, M.fitnessFn g z' u e = w₀ + β_do * z' + α_U * u + e)
    (hpos : 0 < obsCondEventProb M z)
    (hu_indep : obsCondMean M M.confounder z = lawMean M.prior M.confounder)
    (he_indep : obsCondMean M M.env z = lawMean M.prior M.env) :
    obsCondFitnessMean M z = doFitnessMean M z := by
  classical
  have hdo : doFitnessMean M z =
      w₀ + β_do * z + α_U * lawMean M.prior M.confounder + lawMean M.prior M.env := by
    unfold doFitnessMean
    have hfn : obsFitness (doTraitIntervene M z) =
        fun ω => (w₀ + β_do * z) + (α_U * M.confounder ω + M.env ω) := by
      funext ω
      rw [doTraitIntervene_fitness, hfit]
      ring
    rw [hfn, lawMean_add, lawMean_const, lawMean_add, lawMean_const_mul]
    ring
  have hne : obsCondEventProb M z ≠ 0 := hpos.ne'
  have hnum :
      (∑ ω : Ω, if obsTrait M ω = z then M.prior.mass ω * obsFitness M ω else 0) =
        (w₀ + β_do * z) * obsCondEventProb M z +
          α_U * (∑ ω : Ω, if obsTrait M ω = z then M.prior.mass ω * M.confounder ω else 0) +
          (∑ ω : Ω, if obsTrait M ω = z then M.prior.mass ω * M.env ω else 0) := by
    unfold obsCondEventProb
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : obsTrait M ω = z
    · simp only [h, ↓reduceIte, obsFitness, hfit]
      ring
    · simp [h]
  rw [hdo, ← hu_indep, ← he_indep]
  unfold obsCondFitnessMean obsCondMean
  rw [hnum, add_div, add_div, mul_div_cancel_right₀ _ hne, mul_div_assoc]

theorem doFitnessMean_eq_backdoor_adjustment {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (strata : Finset ℝ) (w₀ β_do α_U z : ℝ)
    (hcover : ∀ ω, M.confounder ω ∈ strata)
    (hfit : ∀ g z' u e, M.fitnessFn g z' u e = w₀ + β_do * z' + α_U * u + e)
    (hpos : ∀ u ∈ strata, 0 < confStratumProb M u → 0 < obsCondGivenConfProb M z u)
    (henv : ∀ u ∈ strata, 0 < confStratumProb M u →
      obsCondMeanGivenConf M M.env z u = confStratumMean M M.env u) :
    backdoorAdjustedFitnessMean M strata z = doFitnessMean M z := by
  classical
  have hstratum : ∀ u ∈ strata,
      confStratumProb M u * obsCondFitnessGivenConf M z u =
        ∑ ω : Ω, if M.confounder ω = u then
          M.prior.mass ω * obsFitness (doTraitIntervene M z) ω else 0 := by
    intro u hu
    have hcu_nn : 0 ≤ confStratumProb M u := by
      unfold confStratumProb
      refine Finset.sum_nonneg fun ω _ => ?_
      split_ifs
      · exact M.prior.nonneg ω
      · exact le_rfl
    rcases eq_or_lt_of_le hcu_nn with hzero | hcu_pos
    · have hzero' : confStratumProb M u = 0 := hzero.symm
      rw [hzero', zero_mul]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hω : M.confounder ω = u
      · have hmass0 : M.prior.mass ω = 0 := by
          unfold confStratumProb at hzero'
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => by
            split_ifs
            · exact M.prior.nonneg ω'
            · exact le_rfl)).mp hzero' ω (Finset.mem_univ ω)
          simpa [hω] using hall
        simp [hω, hmass0]
      · simp [hω]
    · have hzu_pos : 0 < obsCondGivenConfProb M z u := hpos u hu hcu_pos
      have hzu_ne : obsCondGivenConfProb M z u ≠ 0 := hzu_pos.ne'
      have hcu_ne : confStratumProb M u ≠ 0 := hcu_pos.ne'
      have hnum :
          (∑ ω : Ω, if obsTrait M ω = z ∧ M.confounder ω = u then
              M.prior.mass ω * obsFitness M ω else 0) =
            (w₀ + β_do * z + α_U * u) * obsCondGivenConfProb M z u +
              (∑ ω : Ω, if obsTrait M ω = z ∧ M.confounder ω = u then
                M.prior.mass ω * M.env ω else 0) := by
        unfold obsCondGivenConfProb
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : obsTrait M ω = z ∧ M.confounder ω = u
        · simp only [h, and_self, ↓reduceIte, obsFitness, hfit]
          ring
        · simp [h]
      have hcond :
          obsCondFitnessGivenConf M z u =
            (w₀ + β_do * z + α_U * u) + confStratumMean M M.env u := by
        rw [← henv u hu hcu_pos]
        unfold obsCondFitnessGivenConf obsCondMeanGivenConf
        rw [hnum, add_div, mul_div_cancel_right₀ _ hzu_ne]
      rw [hcond, mul_add]
      have hterm1 :
          confStratumProb M u * (w₀ + β_do * z + α_U * u) =
            ∑ ω : Ω, if M.confounder ω = u then
              M.prior.mass ω * (w₀ + β_do * z + α_U * u) else 0 := by
        unfold confStratumProb
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
      have hterm2 :
          confStratumProb M u * confStratumMean M M.env u =
            ∑ ω : Ω, if M.confounder ω = u then M.prior.mass ω * M.env ω else 0 := by
        unfold confStratumMean
        exact mul_div_cancel₀ _ hcu_ne
      rw [hterm1, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hω : M.confounder ω = u
      · simp only [hω, ↓reduceIte, doTraitIntervene_fitness, hfit]
        ring
      · simp [hω]
  unfold backdoorAdjustedFitnessMean
  rw [Finset.sum_congr rfl hstratum, Finset.sum_comm]
  unfold doFitnessMean lawMean
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq strata (M.confounder ω)
    (fun _ => M.prior.mass ω * obsFitness (doTraitIntervene M z) ω)]
  simp [hcover ω]

theorem landeArnold_observational_vs_causal_gap {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (w₀ β_do α_U z₁ z₂ : ℝ)
    (hfit : ∀ g z u e, M.fitnessFn g z u e = w₀ + β_do * z + α_U * u + e)
    (henv : lawCov M.prior M.env (obsTrait M) = 0)
    (hvar : 0 < lawVar M.prior (obsTrait M))
    (hz : z₁ ≠ z₂) :
    obsTraitSlope M - causalTraitSlope M z₁ z₂ =
      lawCov M.prior M.confounder (obsTrait M) * α_U / lawVar M.prior (obsTrait M) := by
  have hcov :
      lawCov M.prior (obsFitness M) (obsTrait M) =
        β_do * lawVar M.prior (obsTrait M) +
          α_U * lawCov M.prior M.confounder (obsTrait M) := by
    have hfn : obsFitness M =
        fun ω =>
          ((w₀ + β_do * obsTrait M ω) + α_U * M.confounder ω) + M.env ω := by
      funext ω
      unfold obsFitness
      exact hfit (M.genotype ω) (obsTrait M ω) (M.confounder ω) (M.env ω)
    rw [hfn, lawCov_add_left, henv, add_zero, lawCov_add_left, lawCov_add_left,
      lawCov_const_left, zero_add, lawCov_const_mul_left, lawCov_const_mul_left]
    rfl
  rw [obsTraitSlope, hcov, causalTraitSlope_linear_eq M w₀ β_do α_U z₁ z₂ hfit hz]
  have hne : lawVar M.prior (obsTrait M) ≠ 0 := hvar.ne'
  field_simp [hne]
  ring

theorem obsTraitSlope_eq_causal_of_unconfounded {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (w₀ β_do α_U z₁ z₂ : ℝ)
    (hfit : ∀ g z u e, M.fitnessFn g z u e = w₀ + β_do * z + α_U * u + e)
    (henv : lawCov M.prior M.env (obsTrait M) = 0)
    (hvar : 0 < lawVar M.prior (obsTrait M))
    (hz : z₁ ≠ z₂)
    (hconf : lawCov M.prior M.confounder (obsTrait M) = 0 ∨ α_U = 0) :
    obsTraitSlope M = causalTraitSlope M z₁ z₂ := by
  have hgap := landeArnold_observational_vs_causal_gap M w₀ β_do α_U z₁ z₂ hfit henv hvar hz
  have hzero : lawCov M.prior M.confounder (obsTrait M) * α_U = 0 := by
    rcases hconf with h | h <;> simp [h]
  rw [hzero, zero_div] at hgap
  linarith

def simpsonsMassRat (i : Fin 4) : ℚ :=
  match i.val with
  | 0 => 3 / 8
  | 1 => 1 / 8
  | 2 => 1 / 8
  | _ => 3 / 8

def simpsonsTraitRat (i : Fin 4) : ℚ :=
  if i.val < 2 then 0 else 1

def simpsonsConfRat (i : Fin 4) : ℚ :=
  if i.val % 2 = 0 then 0 else 1

def simpsonsFitRat (z u : ℚ) : ℚ :=
  2 + (-1) * z + 4 * u

def simpsonsObsCondMeanRat (z : ℚ) : ℚ :=
  (∑ i : Fin 4,
      if simpsonsTraitRat i = z then
        simpsonsMassRat i * simpsonsFitRat (simpsonsTraitRat i) (simpsonsConfRat i)
      else 0) /
    (∑ i : Fin 4, if simpsonsTraitRat i = z then simpsonsMassRat i else 0)

def simpsonsDoMeanRat (z : ℚ) : ℚ :=
  ∑ i : Fin 4, simpsonsMassRat i * simpsonsFitRat z (simpsonsConfRat i)

def simpsonsTraitMeanRat : ℚ :=
  ∑ i : Fin 4, simpsonsMassRat i * simpsonsTraitRat i

def simpsonsFitMeanRat : ℚ :=
  ∑ i : Fin 4, simpsonsMassRat i * simpsonsFitRat (simpsonsTraitRat i) (simpsonsConfRat i)

def simpsonsObsSlopeRat : ℚ :=
  (∑ i : Fin 4,
      simpsonsMassRat i *
        (simpsonsFitRat (simpsonsTraitRat i) (simpsonsConfRat i) - simpsonsFitMeanRat) *
        (simpsonsTraitRat i - simpsonsTraitMeanRat)) /
    (∑ i : Fin 4,
      simpsonsMassRat i *
        (simpsonsTraitRat i - simpsonsTraitMeanRat) *
        (simpsonsTraitRat i - simpsonsTraitMeanRat))

def simpsonsCausalSlopeRat : ℚ :=
  (simpsonsDoMeanRat 1 - simpsonsDoMeanRat 0) / (1 - 0)

theorem witness_simpsons_paradox_rat :
    simpsonsCausalSlopeRat = -1 ∧
    simpsonsObsSlopeRat = 1 ∧
    simpsonsObsCondMeanRat 0 = 3 ∧
    simpsonsObsCondMeanRat 1 = 4 ∧
    simpsonsDoMeanRat 0 = 4 ∧
    simpsonsDoMeanRat 1 = 3 ∧
    simpsonsCausalSlopeRat < 0 ∧
    0 < simpsonsObsSlopeRat ∧
    simpsonsObsCondMeanRat 0 < simpsonsObsCondMeanRat 1 ∧
    simpsonsDoMeanRat 1 < simpsonsDoMeanRat 0 := by
  decide +kernel

noncomputable def simpsonsPrior : Law (Fin 4) where
  mass i := (simpsonsMassRat i : ℝ)
  nonneg i := by
    fin_cases i <;> norm_num [simpsonsMassRat]
  total := by
    simp [Fin.sum_univ_four, simpsonsMassRat]
    norm_num

noncomputable def simpsonsSCM : EvoSCM (Fin 4) where
  prior := simpsonsPrior
  genotype i := (simpsonsTraitRat i : ℝ)
  confounder i := (simpsonsConfRat i : ℝ)
  env _ := 0
  traitFn g _ _ := g
  fitnessFn _ z u e := 2 + (-1) * z + 4 * u + e
  nextFreqFn g _ := g

theorem simpsons_paradox_evolution_witness :
    causalTraitSlope simpsonsSCM 0 1 < 0 ∧
    0 < obsTraitSlope simpsonsSCM ∧
    obsCondFitnessMean simpsonsSCM 0 < obsCondFitnessMean simpsonsSCM 1 ∧
    doFitnessMean simpsonsSCM 1 < doFitnessMean simpsonsSCM 0 := by
  have hdo0 : doFitnessMean simpsonsSCM 0 = 4 := by
    simp [doFitnessMean, lawMean, obsFitness, obsTrait, doTraitIntervene, simpsonsSCM,
      simpsonsPrior, simpsonsMassRat, simpsonsConfRat, Fin.sum_univ_four]
    norm_num
  have hdo1 : doFitnessMean simpsonsSCM 1 = 3 := by
    simp [doFitnessMean, lawMean, obsFitness, obsTrait, doTraitIntervene, simpsonsSCM,
      simpsonsPrior, simpsonsMassRat, simpsonsConfRat, Fin.sum_univ_four]
    norm_num
  have hcausal : causalTraitSlope simpsonsSCM 0 1 = -1 := by
    unfold causalTraitSlope
    rw [hdo0, hdo1]
    norm_num
  have hmeanZ : lawMean simpsonsSCM.prior (obsTrait simpsonsSCM) = 1 / 2 := by
    simp [lawMean, obsTrait, simpsonsSCM, simpsonsPrior, simpsonsMassRat,
      simpsonsTraitRat, Fin.sum_univ_four]
    norm_num
  have hmeanU : lawMean simpsonsSCM.prior simpsonsSCM.confounder = 1 / 2 := by
    simp [lawMean, simpsonsSCM, simpsonsPrior, simpsonsMassRat,
      simpsonsConfRat, Fin.sum_univ_four]
    norm_num
  have hvarZ : lawVar simpsonsSCM.prior (obsTrait simpsonsSCM) = 1 / 4 := by
    unfold lawVar lawCov
    rw [hmeanZ]
    simp [obsTrait, simpsonsSCM, simpsonsPrior, simpsonsMassRat,
      simpsonsTraitRat, Fin.sum_univ_four]
    norm_num
  have hcovUZ : lawCov simpsonsSCM.prior simpsonsSCM.confounder (obsTrait simpsonsSCM) = 1 / 8 := by
    unfold lawCov
    rw [hmeanU, hmeanZ]
    simp [obsTrait, simpsonsSCM, simpsonsPrior, simpsonsMassRat,
      simpsonsTraitRat, simpsonsConfRat, Fin.sum_univ_four]
    norm_num
  have henv : lawCov simpsonsSCM.prior simpsonsSCM.env (obsTrait simpsonsSCM) = 0 := by
    exact lawCov_const_left simpsonsSCM.prior 0 (obsTrait simpsonsSCM)
  have hobs : obsTraitSlope simpsonsSCM = 1 := by
    have hgap := landeArnold_observational_vs_causal_gap simpsonsSCM 2 (-1) 4 0 1
      (fun _ _ _ _ => rfl) henv (by rw [hvarZ]; norm_num) (by norm_num)
    rw [hcausal, hcovUZ, hvarZ] at hgap
    linarith
  have hcond0 : obsCondFitnessMean simpsonsSCM 0 = 3 := by
    classical
    unfold obsCondFitnessMean obsCondEventProb
    simp [obsTrait, obsFitness, simpsonsSCM, simpsonsPrior, simpsonsMassRat,
      simpsonsTraitRat, simpsonsConfRat, Fin.sum_univ_four]
    norm_num
  have hcond1 : obsCondFitnessMean simpsonsSCM 1 = 4 := by
    classical
    unfold obsCondFitnessMean obsCondEventProb
    simp [obsTrait, obsFitness, simpsonsSCM, simpsonsPrior, simpsonsMassRat,
      simpsonsTraitRat, simpsonsConfRat, Fin.sum_univ_four]
    norm_num
  refine ⟨by rw [hcausal]; norm_num, by rw [hobs]; norm_num,
    by rw [hcond0, hcond1]; norm_num, by rw [hdo0, hdo1]; norm_num⟩

end EvolutionarySCM

section CounterfactualBounds

noncomputable def obsTraitShift {Ω : Type*} [Fintype Ω] (h2 : ℝ) (M : EvoSCM Ω) : ℝ :=
  h2 * lawVar M.prior (obsTrait M) * obsTraitSlope M

noncomputable def causalTraitShift {Ω : Type*} [Fintype Ω] (h2 : ℝ) (M : EvoSCM Ω)
    (z₁ z₂ : ℝ) : ℝ :=
  h2 * lawVar M.prior (obsTrait M) * causalTraitSlope M z₁ z₂

theorem counterfactual_trait_shift_gap {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (h2 w₀ β_do α_U z₁ z₂ : ℝ)
    (hfit : ∀ g z u e, M.fitnessFn g z u e = w₀ + β_do * z + α_U * u + e)
    (henv : lawCov M.prior M.env (obsTrait M) = 0)
    (hvar : 0 < lawVar M.prior (obsTrait M))
    (hz : z₁ ≠ z₂) :
    obsTraitShift h2 M - causalTraitShift h2 M z₁ z₂ =
      h2 * lawCov M.prior M.confounder (obsTrait M) * α_U := by
  unfold obsTraitShift causalTraitShift
  have hgap := landeArnold_observational_vs_causal_gap M w₀ β_do α_U z₁ z₂ hfit henv hvar hz
  have hne : lawVar M.prior (obsTrait M) ≠ 0 := hvar.ne'
  calc
    h2 * lawVar M.prior (obsTrait M) * obsTraitSlope M -
        h2 * lawVar M.prior (obsTrait M) * causalTraitSlope M z₁ z₂
      = h2 * lawVar M.prior (obsTrait M) *
          (obsTraitSlope M - causalTraitSlope M z₁ z₂) := by ring
    _ = h2 * lawVar M.prior (obsTrait M) *
          (lawCov M.prior M.confounder (obsTrait M) * α_U /
            lawVar M.prior (obsTrait M)) := by rw [hgap]
    _ = h2 * lawCov M.prior M.confounder (obsTrait M) * α_U := by
          field_simp [hne]

theorem counterfactual_trajectory_interval_sound {Ω : Type*} [Fintype Ω] (M : EvoSCM Ω)
    (h2 w₀ β_do α_U z₁ z₂ Δ_conf : ℝ)
    (hfit : ∀ g z u e, M.fitnessFn g z u e = w₀ + β_do * z + α_U * u + e)
    (henv : lawCov M.prior M.env (obsTrait M) = 0)
    (hvar : 0 < lawVar M.prior (obsTrait M))
    (hz : z₁ ≠ z₂)
    (hconf : |h2 * lawCov M.prior M.confounder (obsTrait M) * α_U| ≤ Δ_conf) :
    obsTraitShift h2 M - Δ_conf ≤ causalTraitShift h2 M z₁ z₂ ∧
      causalTraitShift h2 M z₁ z₂ ≤ obsTraitShift h2 M + Δ_conf := by
  have hgap := counterfactual_trait_shift_gap M h2 w₀ β_do α_U z₁ z₂ hfit henv hvar hz
  rw [← hgap] at hconf
  have habs := abs_le.mp hconf
  constructor <;> linarith

theorem counterfactual_trajectory_interval_cauchy_schwarz {Ω : Type*} [Fintype Ω]
    (M : EvoSCM Ω) (h2 w₀ β_do α_U z₁ z₂ A V_U : ℝ)
    (hfit : ∀ g z u e, M.fitnessFn g z u e = w₀ + β_do * z + α_U * u + e)
    (henv : lawCov M.prior M.env (obsTrait M) = 0)
    (hvar : 0 < lawVar M.prior (obsTrait M))
    (hz : z₁ ≠ z₂)
    (hh2 : 0 ≤ h2)
    (hA : |α_U| ≤ A)
    (hVU : lawVar M.prior M.confounder ≤ V_U) :
    obsTraitShift h2 M - h2 * A * Real.sqrt (V_U * lawVar M.prior (obsTrait M)) ≤
        causalTraitShift h2 M z₁ z₂ ∧
      causalTraitShift h2 M z₁ z₂ ≤
        obsTraitShift h2 M + h2 * A * Real.sqrt (V_U * lawVar M.prior (obsTrait M)) := by
  refine counterfactual_trajectory_interval_sound M h2 w₀ β_do α_U z₁ z₂
    (h2 * A * Real.sqrt (V_U * lawVar M.prior (obsTrait M))) hfit henv hvar hz ?_
  have hcov :
      |lawCov M.prior M.confounder (obsTrait M)| ≤
        Real.sqrt (V_U * lawVar M.prior (obsTrait M)) := by
    refine (abs_lawCov_le_sqrt_mul_lawVar M.prior M.confounder (obsTrait M)).trans ?_
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hVU hvar.le)
  have hA0 : 0 ≤ A := (abs_nonneg α_U).trans hA
  have hprod :
      |lawCov M.prior M.confounder (obsTrait M)| * |α_U| ≤
        A * Real.sqrt (V_U * lawVar M.prior (obsTrait M)) := by
    calc
      |lawCov M.prior M.confounder (obsTrait M)| * |α_U|
        ≤ Real.sqrt (V_U * lawVar M.prior (obsTrait M)) * A :=
          mul_le_mul hcov hA (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = A * Real.sqrt (V_U * lawVar M.prior (obsTrait M)) := mul_comm _ _
  calc
    |h2 * lawCov M.prior M.confounder (obsTrait M) * α_U|
      = h2 * (|lawCov M.prior M.confounder (obsTrait M)| * |α_U|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh2, mul_assoc]
    _ ≤ h2 * (A * Real.sqrt (V_U * lawVar M.prior (obsTrait M))) :=
          mul_le_mul_of_nonneg_left hprod hh2
    _ = h2 * A * Real.sqrt (V_U * lawVar M.prior (obsTrait M)) := by ring

noncomputable def obsTrajectory {Ω : Type*} [Fintype Ω] {T : ℕ}
    (z₀ h2 : ℝ) (M : Fin T → EvoSCM Ω) : ℝ :=
  z₀ + ∑ t : Fin T, obsTraitShift h2 (M t)

noncomputable def causalTrajectory {Ω : Type*} [Fintype Ω] {T : ℕ}
    (z₀ h2 : ℝ) (M : Fin T → EvoSCM Ω) (z₁ z₂ : Fin T → ℝ) : ℝ :=
  z₀ + ∑ t : Fin T, causalTraitShift h2 (M t) (z₁ t) (z₂ t)

theorem counterfactual_multistep_trajectory_sound {Ω : Type*} [Fintype Ω] {T : ℕ}
    (z₀ h2 Δ_conf : ℝ) (M : Fin T → EvoSCM Ω) (w₀ β_do α_U z₁ z₂ : Fin T → ℝ)
    (hfit : ∀ t g z u e, (M t).fitnessFn g z u e = w₀ t + β_do t * z + α_U t * u + e)
    (henv : ∀ t, lawCov (M t).prior (M t).env (obsTrait (M t)) = 0)
    (hvar : ∀ t, 0 < lawVar (M t).prior (obsTrait (M t)))
    (hz : ∀ t, z₁ t ≠ z₂ t)
    (hconf : ∀ t, |h2 * lawCov (M t).prior (M t).confounder (obsTrait (M t)) * α_U t| ≤ Δ_conf) :
    obsTrajectory z₀ h2 M - (T : ℝ) * Δ_conf ≤ causalTrajectory z₀ h2 M z₁ z₂ ∧
      causalTrajectory z₀ h2 M z₁ z₂ ≤ obsTrajectory z₀ h2 M + (T : ℝ) * Δ_conf := by
  have hstep : ∀ t : Fin T,
      obsTraitShift h2 (M t) - Δ_conf ≤ causalTraitShift h2 (M t) (z₁ t) (z₂ t) ∧
        causalTraitShift h2 (M t) (z₁ t) (z₂ t) ≤ obsTraitShift h2 (M t) + Δ_conf :=
    fun t => counterfactual_trajectory_interval_sound (M t) h2 (w₀ t) (β_do t) (α_U t)
      (z₁ t) (z₂ t) Δ_conf (hfit t) (henv t) (hvar t) (hz t) (hconf t)
  have hsum_const : ∑ _t : Fin T, Δ_conf = (T : ℝ) * Δ_conf := by
    simp
  have hlo : (∑ t : Fin T, obsTraitShift h2 (M t)) - (T : ℝ) * Δ_conf ≤
      ∑ t : Fin T, causalTraitShift h2 (M t) (z₁ t) (z₂ t) := by
    calc
      (∑ t : Fin T, obsTraitShift h2 (M t)) - (T : ℝ) * Δ_conf
        = ∑ t : Fin T, (obsTraitShift h2 (M t) - Δ_conf) := by
            rw [Finset.sum_sub_distrib, hsum_const]
      _ ≤ ∑ t : Fin T, causalTraitShift h2 (M t) (z₁ t) (z₂ t) :=
            Finset.sum_le_sum fun t _ => (hstep t).1
  have hhi : ∑ t : Fin T, causalTraitShift h2 (M t) (z₁ t) (z₂ t) ≤
      (∑ t : Fin T, obsTraitShift h2 (M t)) + (T : ℝ) * Δ_conf := by
    calc
      ∑ t : Fin T, causalTraitShift h2 (M t) (z₁ t) (z₂ t)
        ≤ ∑ t : Fin T, (obsTraitShift h2 (M t) + Δ_conf) :=
            Finset.sum_le_sum fun t _ => (hstep t).2
      _ = (∑ t : Fin T, obsTraitShift h2 (M t)) + (T : ℝ) * Δ_conf := by
            rw [Finset.sum_add_distrib, hsum_const]
  unfold obsTrajectory causalTrajectory
  constructor <;> linarith

noncomputable def binaryUniformPrior : Law (Fin 2) where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by
    simp

noncomputable def tightnessSCM (β_do α_U : ℝ) : EvoSCM (Fin 2) where
  prior := binaryUniformPrior
  genotype i := if i.val = 0 then -1 else 1
  confounder i := if i.val = 0 then -1 else 1
  env _ := 0
  traitFn g _ _ := g
  fitnessFn _ z u e := 0 + β_do * z + α_U * u + e
  nextFreqFn g _ := g

private lemma tightnessSCM_var (β_do α_U : ℝ) :
    lawVar (tightnessSCM β_do α_U).prior (obsTrait (tightnessSCM β_do α_U)) = 1 := by
  have hmean : lawMean (tightnessSCM β_do α_U).prior (obsTrait (tightnessSCM β_do α_U)) = 0 := by
    simp [lawMean, obsTrait, tightnessSCM, binaryUniformPrior, Fin.sum_univ_two]
  unfold lawVar lawCov
  rw [hmean]
  simp [obsTrait, tightnessSCM, binaryUniformPrior, Fin.sum_univ_two]
  norm_num

private lemma tightnessSCM_cov (β_do α_U : ℝ) :
    lawCov (tightnessSCM β_do α_U).prior (tightnessSCM β_do α_U).confounder
      (obsTrait (tightnessSCM β_do α_U)) = 1 := by
  have hmeanZ : lawMean (tightnessSCM β_do α_U).prior (obsTrait (tightnessSCM β_do α_U)) = 0 := by
    simp [lawMean, obsTrait, tightnessSCM, binaryUniformPrior, Fin.sum_univ_two]
  have hmeanU : lawMean (tightnessSCM β_do α_U).prior (tightnessSCM β_do α_U).confounder = 0 := by
    simp [lawMean, tightnessSCM, binaryUniformPrior, Fin.sum_univ_two]
  unfold lawCov
  rw [hmeanU, hmeanZ]
  simp [obsTrait, tightnessSCM, binaryUniformPrior, Fin.sum_univ_two]
  norm_num

private lemma tightnessSCM_shifts (h2 β_do α_U : ℝ) :
    causalTraitShift h2 (tightnessSCM β_do α_U) 0 1 = h2 * β_do ∧
      obsTraitShift h2 (tightnessSCM β_do α_U) = h2 * (β_do + α_U) := by
  have hvar := tightnessSCM_var β_do α_U
  have hcov := tightnessSCM_cov β_do α_U
  have henv :
      lawCov (tightnessSCM β_do α_U).prior (tightnessSCM β_do α_U).env
        (obsTrait (tightnessSCM β_do α_U)) = 0 :=
    lawCov_const_left _ 0 _
  have hcausal : causalTraitSlope (tightnessSCM β_do α_U) 0 1 = β_do :=
    causalTraitSlope_linear_eq (tightnessSCM β_do α_U) 0 β_do α_U 0 1
      (fun _ _ _ _ => rfl) (by norm_num)
  have hgap := landeArnold_observational_vs_causal_gap (tightnessSCM β_do α_U) 0 β_do α_U 0 1
    (fun _ _ _ _ => rfl) henv (by rw [hvar]; norm_num) (by norm_num)
  rw [hcausal, hcov, hvar] at hgap
  have hobs : obsTraitSlope (tightnessSCM β_do α_U) = β_do + α_U := by linarith
  constructor
  · unfold causalTraitShift
    rw [hvar, hcausal]
    ring
  · unfold obsTraitShift
    rw [hvar, hobs]
    ring

theorem counterfactual_interval_tight (Δ_hat Δ_conf h2 : ℝ) (hΔ : 0 ≤ Δ_conf) (hh2 : 0 < h2) :
    ∃ (M_lo M_hi : EvoSCM (Fin 2)) (β_lo α_lo β_hi α_hi : ℝ),
      (∀ g z u e, M_lo.fitnessFn g z u e = 0 + β_lo * z + α_lo * u + e) ∧
      (∀ g z u e, M_hi.fitnessFn g z u e = 0 + β_hi * z + α_hi * u + e) ∧
      lawCov M_lo.prior M_lo.env (obsTrait M_lo) = 0 ∧
      lawCov M_hi.prior M_hi.env (obsTrait M_hi) = 0 ∧
      0 < lawVar M_lo.prior (obsTrait M_lo) ∧
      0 < lawVar M_hi.prior (obsTrait M_hi) ∧
      |h2 * lawCov M_lo.prior M_lo.confounder (obsTrait M_lo) * α_lo| ≤ Δ_conf ∧
      |h2 * lawCov M_hi.prior M_hi.confounder (obsTrait M_hi) * α_hi| ≤ Δ_conf ∧
      obsTraitShift h2 M_lo = Δ_hat ∧
      obsTraitShift h2 M_hi = Δ_hat ∧
      causalTraitShift h2 M_lo 0 1 = Δ_hat - Δ_conf ∧
      causalTraitShift h2 M_hi 0 1 = Δ_hat + Δ_conf := by
  let β_lo : ℝ := (Δ_hat - Δ_conf) / h2
  let α_lo : ℝ := Δ_conf / h2
  let β_hi : ℝ := (Δ_hat + Δ_conf) / h2
  let α_hi : ℝ := -Δ_conf / h2
  refine ⟨tightnessSCM β_lo α_lo, tightnessSCM β_hi α_hi, β_lo, α_lo, β_hi, α_hi,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    lawCov_const_left _ 0 _, lawCov_const_left _ 0 _,
    by rw [tightnessSCM_var]; norm_num, by rw [tightnessSCM_var]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tightnessSCM_cov, mul_one]
    have hmul : h2 * α_lo = Δ_conf := by
      dsimp only [α_lo]
      field_simp [hh2.ne']
    rw [hmul, abs_of_nonneg hΔ]
  · rw [tightnessSCM_cov, mul_one]
    have hmul : h2 * α_hi = -Δ_conf := by
      dsimp only [α_hi]
      field_simp [hh2.ne']
    rw [hmul, abs_neg, abs_of_nonneg hΔ]
  · rw [(tightnessSCM_shifts h2 β_lo α_lo).2]
    dsimp only [β_lo, α_lo]
    field_simp [hh2.ne']
    ring
  · rw [(tightnessSCM_shifts h2 β_hi α_hi).2]
    dsimp only [β_hi, α_hi]
    field_simp [hh2.ne']
    ring
  · rw [(tightnessSCM_shifts h2 β_lo α_lo).1]
    dsimp only [β_lo]
    field_simp [hh2.ne']
  · rw [(tightnessSCM_shifts h2 β_hi α_hi).1]
    dsimp only [β_hi]
    field_simp [hh2.ne']

end CounterfactualBounds

section DrugSteeringLandscape

structure DrugLandscape (G D : Type*) [Fintype G] [Fintype D] where
  trans : D → Matrix G G ℝ
  fitness : D → G → ℝ
  nonneg : ∀ d i j, 0 ≤ trans d i j
  row_sum_one : ∀ d i, ∑ j : G, trans d i j = 1

def collateralSteeringStep {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (p : G → ℝ) (j : G) : ℝ :=
  ∑ i : G, p i * L.trans d i j

theorem collateralSteeringStep_nonneg {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) {p : G → ℝ} (hp0 : ∀ i, 0 ≤ p i) (j : G) :
    0 ≤ collateralSteeringStep L d p j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (L.nonneg d i j)

theorem sum_collateralSteeringStep_eq_one {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) {p : G → ℝ} (hp1 : ∑ i : G, p i = 1) :
    ∑ j : G, collateralSteeringStep L d p j = 1 := by
  unfold collateralSteeringStep
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, L.row_sum_one d, mul_one, hp1]

def policyTransitionMatrix {G D : Type*} [Fintype G] [Fintype D] [DecidableEq G]
    (L : DrugLandscape G D) : List D → Matrix G G ℝ
  | [] => 1
  | d :: ds => L.trans d * policyTransitionMatrix L ds

theorem policyTransitionMatrix_nonneg {G D : Type*} [Fintype G] [Fintype D] [DecidableEq G]
    (L : DrugLandscape G D) (ds : List D) (i j : G) :
    0 ≤ policyTransitionMatrix L ds i j := by
  induction ds generalizing i j with
  | nil =>
    simp only [policyTransitionMatrix, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons d ds ih =>
    simp only [policyTransitionMatrix, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (L.nonneg d i k) (ih k j)

theorem policyTransitionMatrix_row_sum_one {G D : Type*} [Fintype G] [Fintype D] [DecidableEq G]
    (L : DrugLandscape G D) (ds : List D) (i : G) :
    ∑ j : G, policyTransitionMatrix L ds i j = 1 := by
  induction ds generalizing i with
  | nil =>
    simp [policyTransitionMatrix, Matrix.one_apply]
  | cons d ds ih =>
    simp only [policyTransitionMatrix, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, L.row_sum_one d]

theorem policyTransitionMatrix_append {G D : Type*} [Fintype G] [Fintype D] [DecidableEq G]
    (L : DrugLandscape G D) (ds₁ ds₂ : List D) :
    policyTransitionMatrix L (ds₁ ++ ds₂) =
      policyTransitionMatrix L ds₁ * policyTransitionMatrix L ds₂ := by
  induction ds₁ with
  | nil =>
    simp [policyTransitionMatrix]
  | cons d ds₁ ih =>
    simp [policyTransitionMatrix, ih, Matrix.mul_assoc]

def applyDrugSchedule {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) : List D → (G → ℝ) → (G → ℝ)
  | [] => fun p => p
  | d :: ds => fun p => applyDrugSchedule L ds (collateralSteeringStep L d p)

theorem applyDrugSchedule_eq_matrix {G D : Type*} [Fintype G] [Fintype D] [DecidableEq G]
    (L : DrugLandscape G D) (ds : List D) (p : G → ℝ) (j : G) :
    applyDrugSchedule L ds p j = ∑ i : G, p i * policyTransitionMatrix L ds i j := by
  induction ds generalizing p j with
  | nil =>
    simp [applyDrugSchedule, policyTransitionMatrix, Matrix.one_apply]
  | cons d ds ih =>
    simp only [applyDrugSchedule, policyTransitionMatrix, Matrix.mul_apply]
    rw [ih (collateralSteeringStep L d p) j]
    unfold collateralSteeringStep
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

def expectedFitnessLoad {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (p : G → ℝ) : ℝ :=
  ∑ g : G, p g * L.fitness d g

def monotherapyState {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (p₀ : G → ℝ) : ℕ → (G → ℝ)
  | 0 => p₀
  | t + 1 => collateralSteeringStep L d (monotherapyState L d p₀ t)

theorem monotherapyState_nonneg {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) {p₀ : G → ℝ} (hp0 : ∀ g, 0 ≤ p₀ g) :
    ∀ t g, 0 ≤ monotherapyState L d p₀ t g := by
  intro t
  induction t with
  | zero => exact hp0
  | succ t ih => exact collateralSteeringStep_nonneg L d ih

theorem sum_monotherapyState_eq_one {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) {p₀ : G → ℝ} (hp1 : ∑ g : G, p₀ g = 1) :
    ∀ t, ∑ g : G, monotherapyState L d p₀ t g = 1 := by
  intro t
  induction t with
  | zero => exact hp1
  | succ t ih => exact sum_collateralSteeringStep_eq_one L d ih

theorem monotherapy_resistant_mass_mono {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (gStar : G) {p₀ : G → ℝ}
    (hp0 : ∀ g, 0 ≤ p₀ g) (habs : L.trans d gStar gStar = 1) (t : ℕ) :
    monotherapyState L d p₀ t gStar ≤ monotherapyState L d p₀ (t + 1) gStar := by
  classical
  change monotherapyState L d p₀ t gStar ≤
    ∑ g : G, monotherapyState L d p₀ t g * L.trans d g gStar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ gStar), habs, mul_one]
  have hrest :
      0 ≤ ∑ g ∈ Finset.univ.erase gStar, monotherapyState L d p₀ t g * L.trans d g gStar :=
    Finset.sum_nonneg fun g _ =>
      mul_nonneg (monotherapyState_nonneg L d hp0 t g) (L.nonneg d g gStar)
  linarith

theorem monotherapy_nonresistant_mass_decay {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (gStar : G) {δ : ℝ} (hδ1 : δ ≤ 1)
    (habs : L.trans d gStar gStar = 1) (hreach : ∀ g, g ≠ gStar → δ ≤ L.trans d g gStar)
    {p₀ : G → ℝ} (hp0 : ∀ g, 0 ≤ p₀ g) (hp1 : ∑ g : G, p₀ g = 1) (t : ℕ) :
    1 - monotherapyState L d p₀ t gStar ≤ (1 - δ) ^ t * (1 - p₀ gStar) := by
  classical
  induction t with
  | zero =>
    simp [monotherapyState]
  | succ t ih =>
    set p := monotherapyState L d p₀ t
    have hp_nn : ∀ g, 0 ≤ p g := monotherapyState_nonneg L d hp0 t
    have hp_sum : ∑ g : G, p g = 1 := sum_monotherapyState_eq_one L d hp1 t
    have hstep : p gStar + δ * (1 - p gStar) ≤ monotherapyState L d p₀ (t + 1) gStar := by
      change p gStar + δ * (1 - p gStar) ≤ ∑ g : G, p g * L.trans d g gStar
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ gStar), habs, mul_one]
      have herase_sum : ∑ g ∈ Finset.univ.erase gStar, p g = 1 - p gStar := by
        have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ gStar)
        linarith
      have hge :
          δ * (1 - p gStar) ≤ ∑ g ∈ Finset.univ.erase gStar, p g * L.trans d g gStar := by
        rw [← herase_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun g hg => ?_
        have hne : g ≠ gStar := (Finset.mem_erase.mp hg).1
        calc
          δ * p g = p g * δ := mul_comm _ _
          _ ≤ p g * L.trans d g gStar := mul_le_mul_of_nonneg_left (hreach g hne) (hp_nn g)
      linarith
    have hone_sub : 1 - monotherapyState L d p₀ (t + 1) gStar ≤ (1 - δ) * (1 - p gStar) := by
      linarith
    have hmul : (1 - δ) * (1 - p gStar) ≤ (1 - δ) * ((1 - δ) ^ t * (1 - p₀ gStar)) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    calc
      1 - monotherapyState L d p₀ (t + 1) gStar
        ≤ (1 - δ) * (1 - p gStar) := hone_sub
      _ ≤ (1 - δ) * ((1 - δ) ^ t * (1 - p₀ gStar)) := hmul
      _ = (1 - δ) ^ (t + 1) * (1 - p₀ gStar) := by ring

theorem monotherapy_converges_to_resistant_absorbing {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (gStar : G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (habs : L.trans d gStar gStar = 1) (hreach : ∀ g, g ≠ gStar → δ ≤ L.trans d g gStar)
    {p₀ : G → ℝ} (hp0 : ∀ g, 0 ≤ p₀ g) (hp1 : ∑ g : G, p₀ g = 1) :
    Tendsto (fun t => monotherapyState L d p₀ t gStar) atTop (nhds 1) := by
  have hsub_ge : ∀ t, 0 ≤ 1 - monotherapyState L d p₀ t gStar := by
    intro t
    have hle : monotherapyState L d p₀ t gStar ≤ ∑ g : G, monotherapyState L d p₀ t g :=
      Finset.single_le_sum (fun g _ => monotherapyState_nonneg L d hp0 t g) (Finset.mem_univ gStar)
    rw [sum_monotherapyState_eq_one L d hp1 t] at hle
    linarith
  have hsub_le : ∀ t, 1 - monotherapyState L d p₀ t gStar ≤ (1 - δ) ^ t * (1 - p₀ gStar) :=
    fun t => monotherapy_nonresistant_mass_decay L d gStar hδ1 habs hreach hp0 hp1 t
  have hpow : Tendsto (fun t : ℕ => (1 - δ) ^ t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hupper : Tendsto (fun t : ℕ => (1 - δ) ^ t * (1 - p₀ gStar)) atTop (nhds 0) := by
    simpa [zero_mul] using hpow.mul_const (1 - p₀ gStar)
  have hsub_zero : Tendsto (fun t => 1 - monotherapyState L d p₀ t gStar) atTop (nhds 0) :=
    squeeze_zero hsub_ge hsub_le hupper
  have hrew : (fun t => monotherapyState L d p₀ t gStar) =
      fun t => 1 - (1 - monotherapyState L d p₀ t gStar) := by
    funext t
    ring
  rw [hrew]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero

theorem monotherapy_fitness_load_tendsto {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (d : D) (gStar : G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (habs : L.trans d gStar gStar = 1) (hreach : ∀ g, g ≠ gStar → δ ≤ L.trans d g gStar)
    {p₀ : G → ℝ} (hp0 : ∀ g, 0 ≤ p₀ g) (hp1 : ∑ g : G, p₀ g = 1) :
    Tendsto (fun t => expectedFitnessLoad L d (monotherapyState L d p₀ t))
      atTop (nhds (L.fitness d gStar)) := by
  classical
  let M : ℝ := ∑ g : G, |L.fitness d g - L.fitness d gStar|
  have hbound : ∀ t,
      |expectedFitnessLoad L d (monotherapyState L d p₀ t) - L.fitness d gStar| ≤
        (1 - monotherapyState L d p₀ t gStar) * M := by
    intro t
    set p := monotherapyState L d p₀ t
    have hp_nn : ∀ g, 0 ≤ p g := monotherapyState_nonneg L d hp0 t
    have hp_sum : ∑ g : G, p g = 1 := sum_monotherapyState_eq_one L d hp1 t
    have hdiff :
        expectedFitnessLoad L d p - L.fitness d gStar =
          ∑ g : G, p g * (L.fitness d g - L.fitness d gStar) := by
      unfold expectedFitnessLoad
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ gStar)]
    simp only [sub_self, mul_zero, zero_add]
    have herase_sum : ∑ g ∈ Finset.univ.erase gStar, p g = 1 - p gStar := by
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ gStar)
      linarith
    calc
      |∑ g ∈ Finset.univ.erase gStar, p g * (L.fitness d g - L.fitness d gStar)|
        ≤ ∑ g ∈ Finset.univ.erase gStar, |p g * (L.fitness d g - L.fitness d gStar)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ g ∈ Finset.univ.erase gStar, p g * |L.fitness d g - L.fitness d gStar| := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [abs_mul, abs_of_nonneg (hp_nn g)]
      _ ≤ ∑ g ∈ Finset.univ.erase gStar, p g * M := by
          refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (hp_nn g)
          exact Finset.single_le_sum
            (f := fun x => |L.fitness d x - L.fitness d gStar|)
            (fun x _ => abs_nonneg _) (Finset.mem_univ g)
      _ = (∑ g ∈ Finset.univ.erase gStar, p g) * M := (Finset.sum_mul ..).symm
      _ = (1 - p gStar) * M := by rw [herase_sum]
  have hconv := monotherapy_converges_to_resistant_absorbing L d gStar hδ0 hδ1 habs hreach hp0 hp1
  have hupper : Tendsto (fun t => (1 - monotherapyState L d p₀ t gStar) * M) atTop (nhds 0) := by
    have h1 : Tendsto (fun t => 1 - monotherapyState L d p₀ t gStar) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hconv
    simpa [zero_mul] using h1.mul_const M
  have habs_zero :
      Tendsto (fun t => |expectedFitnessLoad L d (monotherapyState L d p₀ t) - L.fitness d gStar|)
        atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hupper
  rw [Metric.tendsto_atTop] at habs_zero ⊢
  intro ε hε
  rcases habs_zero ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  simpa [Real.dist_eq, abs_abs] using hN n hn

end DrugSteeringLandscape

section CollateralCycling

noncomputable def nicholLandscape : DrugLandscape (Fin 3) (Fin 2) where
  trans d i j :=
    match d.val, i.val, j.val with
    | 0, 0, 0 => 1 / 2
    | 0, 0, 1 => 1 / 2
    | 0, 1, 1 => 1
    | 0, 2, 0 => 3 / 4
    | 0, 2, 1 => 1 / 4
    | 1, 0, 0 => 1 / 2
    | 1, 0, 2 => 1 / 2
    | 1, 1, 0 => 3 / 4
    | 1, 1, 2 => 1 / 4
    | 1, 2, 2 => 1
    | _, _, _ => 0
  fitness d g :=
    match d.val, g.val with
    | 0, 0 => 1 / 4
    | 0, 1 => 1
    | 0, 2 => 1 / 10
    | 1, 0 => 1 / 4
    | 1, 1 => 1 / 10
    | 1, 2 => 1
    | _, _ => 0
  nonneg d i j := by
    fin_cases d <;> fin_cases i <;> fin_cases j <;> norm_num
  row_sum_one d i := by
    fin_cases d <;> fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

def alternatingDrug (t : ℕ) : Fin 2 :=
  if t % 2 = 0 then 0 else 1

def alternatingCycleState {G : Type*} [Fintype G]
    (L : DrugLandscape G (Fin 2)) (p₀ : G → ℝ) : ℕ → (G → ℝ)
  | 0 => p₀
  | t + 1 => collateralSteeringStep L (alternatingDrug t) (alternatingCycleState L p₀ t)

theorem alternatingCycleState_nonneg {G : Type*} [Fintype G]
    (L : DrugLandscape G (Fin 2)) {p₀ : G → ℝ} (hp0 : ∀ g, 0 ≤ p₀ g) :
    ∀ t g, 0 ≤ alternatingCycleState L p₀ t g := by
  intro t
  induction t with
  | zero => exact hp0
  | succ t ih => exact collateralSteeringStep_nonneg L (alternatingDrug t) ih

theorem sum_alternatingCycleState_eq_one {G : Type*} [Fintype G]
    (L : DrugLandscape G (Fin 2)) {p₀ : G → ℝ} (hp1 : ∑ g : G, p₀ g = 1) :
    ∀ t, ∑ g : G, alternatingCycleState L p₀ t g = 1 := by
  intro t
  induction t with
  | zero => exact hp1
  | succ t ih => exact sum_collateralSteeringStep_eq_one L (alternatingDrug t) ih

theorem drug_steering_noncommutative :
    nicholLandscape.trans 0 * nicholLandscape.trans 1 ≠
      nicholLandscape.trans 1 * nicholLandscape.trans 0 ∧
    policyTransitionMatrix nicholLandscape [0, 1] ≠
      policyTransitionMatrix nicholLandscape [1, 0] := by
  have hne :
      nicholLandscape.trans 0 * nicholLandscape.trans 1 ≠
        nicholLandscape.trans 1 * nicholLandscape.trans 0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h01
    simp [nicholLandscape] at h01
    norm_num at h01
  refine ⟨hne, ?_⟩
  simpa [policyTransitionMatrix] using hne

noncomputable def nicholCycleEven : Fin 3 → ℝ := ![3 / 5, 0, 2 / 5]

noncomputable def nicholCycleOdd : Fin 3 → ℝ := ![3 / 5, 2 / 5, 0]

theorem nichol_cycle_stationary_even :
    collateralSteeringStep nicholLandscape 0 nicholCycleEven = nicholCycleOdd := by
  funext j
  fin_cases j <;>
    simp [collateralSteeringStep, Fin.sum_univ_three, nicholLandscape,
      nicholCycleEven, nicholCycleOdd] <;>
    norm_num

theorem nichol_cycle_stationary_odd :
    collateralSteeringStep nicholLandscape 1 nicholCycleOdd = nicholCycleEven := by
  funext j
  fin_cases j <;>
    simp [collateralSteeringStep, Fin.sum_univ_three, nicholLandscape,
      nicholCycleEven, nicholCycleOdd] <;>
    norm_num

theorem nichol_cycle_stationary_load :
    expectedFitnessLoad nicholLandscape 0 nicholCycleEven = 19 / 100 ∧
    expectedFitnessLoad nicholLandscape 1 nicholCycleOdd = 19 / 100 := by
  constructor <;>
    simp [expectedFitnessLoad, Fin.sum_univ_three, nicholLandscape,
      nicholCycleEven, nicholCycleOdd] <;>
    norm_num

theorem collateral_cycling_strictly_dominates_monotherapy :
    (∀ (d : Fin 2) (π : Fin 3 → ℝ),
      (∀ g, 0 ≤ π g) → (∑ g : Fin 3, π g = 1) →
      collateralSteeringStep nicholLandscape d π = π →
      expectedFitnessLoad nicholLandscape 0 nicholCycleEven <
        expectedFitnessLoad nicholLandscape d π) ∧
    (∀ (p₀ : Fin 3 → ℝ), (∀ g, 0 ≤ p₀ g) → (∑ g : Fin 3, p₀ g = 1) →
      (∀ t : ℕ, 1 ≤ t →
        expectedFitnessLoad nicholLandscape (alternatingDrug t)
          (alternatingCycleState nicholLandscape p₀ t) ≤ 1 / 4) ∧
      (∀ d : Fin 2,
        Tendsto (fun t => expectedFitnessLoad nicholLandscape d
            (monotherapyState nicholLandscape d p₀ t))
          atTop (nhds 1))) := by
  constructor
  · intro d π _ hπ1 hstat
    have hload_even : expectedFitnessLoad nicholLandscape 0 nicholCycleEven = 19 / 100 :=
      nichol_cycle_stationary_load.1
    rw [hload_even]
    have hsum : π 0 + π 1 + π 2 = 1 := by simpa [Fin.sum_univ_three] using hπ1
    fin_cases d
    · have h0 := congrFun hstat 0
      have h2 := congrFun hstat 2
      simp [collateralSteeringStep, Fin.sum_univ_three, nicholLandscape] at h0 h2
      have hπ2 : π 2 = 0 := by linarith
      have hπ0 : π 0 = 0 := by linarith
      have hπ1' : π 1 = 1 := by linarith
      simp [expectedFitnessLoad, Fin.sum_univ_three, nicholLandscape, hπ0, hπ1', hπ2]
      norm_num
    · have h0 := congrFun hstat 0
      have h1 := congrFun hstat 1
      simp [collateralSteeringStep, Fin.sum_univ_three, nicholLandscape] at h0 h1
      have hπ1' : π 1 = 0 := by linarith
      have hπ0 : π 0 = 0 := by linarith
      have hπ2 : π 2 = 1 := by linarith
      simp [expectedFitnessLoad, Fin.sum_univ_three, nicholLandscape, hπ0, hπ1', hπ2]
      norm_num
  · intro p₀ hp0 hp1
    constructor
    · intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      set q := alternatingCycleState nicholLandscape p₀ (k + 1)
      have hq0 : ∀ g, 0 ≤ q g := alternatingCycleState_nonneg nicholLandscape hp0 (k + 1)
      have hq1 : q 0 + q 1 + q 2 = 1 := by
        simpa [Fin.sum_univ_three] using
          sum_alternatingCycleState_eq_one nicholLandscape hp1 (k + 1)
      by_cases hpar : k % 2 = 0
      · have hd_prev : alternatingDrug k = 0 := by simp [alternatingDrug, hpar]
        have hd_curr : alternatingDrug (k + 1) = 1 := by
          simp only [alternatingDrug]
          have hodd : (k + 1) % 2 ≠ 0 := by omega
          simp [hodd]
        have hq2 : q 2 = 0 := by
          change collateralSteeringStep nicholLandscape (alternatingDrug k)
            (alternatingCycleState nicholLandscape p₀ k) 2 = 0
          rw [hd_prev]
          simp [collateralSteeringStep, nicholLandscape]
        rw [hd_curr]
        simp [expectedFitnessLoad, Fin.sum_univ_three, nicholLandscape, hq2]
        have h0 := hq0 0
        have h1 := hq0 1
        linarith
      · have hd_prev : alternatingDrug k = 1 := by simp [alternatingDrug, hpar]
        have hd_curr : alternatingDrug (k + 1) = 0 := by
          simp only [alternatingDrug]
          have heven : (k + 1) % 2 = 0 := by omega
          simp [heven]
        have hq1_zero : q 1 = 0 := by
          change collateralSteeringStep nicholLandscape (alternatingDrug k)
            (alternatingCycleState nicholLandscape p₀ k) 1 = 0
          rw [hd_prev]
          simp [collateralSteeringStep, nicholLandscape]
        rw [hd_curr]
        simp [expectedFitnessLoad, Fin.sum_univ_three, nicholLandscape, hq1_zero]
        have h0 := hq0 0
        have h2 := hq0 2
        linarith
    · intro d
      fin_cases d
      · have hfit : nicholLandscape.fitness 0 1 = 1 := by simp [nicholLandscape]
        rw [← hfit]
        refine monotherapy_fitness_load_tendsto nicholLandscape 0 1 (δ := 1 / 4)
          (by norm_num) (by norm_num) (by simp [nicholLandscape]) ?_ hp0 hp1
        intro g hg
        fin_cases g
        · simp [nicholLandscape]; norm_num
        · exact absurd rfl hg
        · simp [nicholLandscape]
      · have hfit : nicholLandscape.fitness 1 2 = 1 := by simp [nicholLandscape]
        rw [← hfit]
        refine monotherapy_fitness_load_tendsto nicholLandscape 1 2 (δ := 1 / 4)
          (by norm_num) (by norm_num) (by simp [nicholLandscape]) ?_ hp0 hp1
        intro g hg
        fin_cases g
        · simp [nicholLandscape]; norm_num
        · simp [nicholLandscape]
        · exact absurd rfl hg

end CollateralCycling

section BellmanOptimalSteering

def closedLoopPolicyLoad {G D : Type*} [Fintype G] [Fintype D]
    (L : DrugLandscape G D) (γ : ℝ) :
    ℕ → (ℕ → (G → ℝ) → D) → (G → ℝ) → ℝ
  | 0, _, _ => 0
  | H + 1, π, p =>
      let d := π H p
      expectedFitnessLoad L d p +
        γ * closedLoopPolicyLoad L γ H π (collateralSteeringStep L d p)

noncomputable def optimalSteeringValue {G D : Type*} [Fintype G] [Fintype D] [Nonempty D]
    (L : DrugLandscape G D) (γ : ℝ) : ℕ → (G → ℝ) → ℝ
  | 0, _ => 0
  | H + 1, p =>
      Finset.univ.inf' Finset.univ_nonempty fun d : D =>
        expectedFitnessLoad L d p +
          γ * optimalSteeringValue L γ H (collateralSteeringStep L d p)

noncomputable def bellmanGreedyPolicy {G D : Type*} [Fintype G] [Fintype D] [Nonempty D]
    (L : DrugLandscape G D) (γ : ℝ) : ℕ → (G → ℝ) → D :=
  fun H p =>
    Classical.choose
      (Finset.exists_min_image Finset.univ
        (fun d : D =>
          expectedFitnessLoad L d p +
            γ * optimalSteeringValue L γ H (collateralSteeringStep L d p))
        Finset.univ_nonempty)

theorem bellman_optimal_steering_dominates_all_policies {G D : Type*} [Fintype G] [Fintype D]
    [Nonempty D] (L : DrugLandscape G D) {γ : ℝ} (hγ : 0 ≤ γ)
    (H : ℕ) (p : G → ℝ) (π : ℕ → (G → ℝ) → D) :
    optimalSteeringValue L γ H p ≤ closedLoopPolicyLoad L γ H π p := by
  induction H generalizing p with
  | zero =>
    simp [optimalSteeringValue, closedLoopPolicyLoad]
  | succ H ih =>
    simp only [optimalSteeringValue, closedLoopPolicyLoad]
    set d := π H p
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty
          (fun d' : D =>
            expectedFitnessLoad L d' p +
              γ * optimalSteeringValue L γ H (collateralSteeringStep L d' p)) ≤
          expectedFitnessLoad L d p +
            γ * optimalSteeringValue L γ H (collateralSteeringStep L d p) :=
      Finset.inf'_le _ (Finset.mem_univ d)
    have hrec :
        γ * optimalSteeringValue L γ H (collateralSteeringStep L d p) ≤
          γ * closedLoopPolicyLoad L γ H π (collateralSteeringStep L d p) :=
      mul_le_mul_of_nonneg_left (ih (collateralSteeringStep L d p)) hγ
    linarith

theorem bellman_greedy_attains_optimal {G D : Type*} [Fintype G] [Fintype D] [Nonempty D]
    (L : DrugLandscape G D) (γ : ℝ) (H : ℕ) (p : G → ℝ) :
    closedLoopPolicyLoad L γ H (bellmanGreedyPolicy L γ) p = optimalSteeringValue L γ H p := by
  induction H generalizing p with
  | zero =>
    simp [closedLoopPolicyLoad, optimalSteeringValue]
  | succ H ih =>
    simp only [closedLoopPolicyLoad, optimalSteeringValue]
    set f : D → ℝ := fun d =>
      expectedFitnessLoad L d p +
        γ * optimalSteeringValue L γ H (collateralSteeringStep L d p)
    set d := bellmanGreedyPolicy L γ H p
    rw [ih (collateralSteeringStep L d p)]
    have hspec :=
      Classical.choose_spec
        (Finset.exists_min_image Finset.univ f Finset.univ_nonempty)
    have hle_all : ∀ d' ∈ (Finset.univ : Finset D), f d ≤ f d' := hspec.2
    exact le_antisymm
      (Finset.le_inf' Finset.univ_nonempty f hle_all)
      (Finset.inf'_le f (Finset.mem_univ d))

end BellmanOptimalSteering

section ResistanceSwitchEProcess

def resistanceSwitchScore {G : Type*} [DecidableEq G] (gStar : G) (r₀ : ℝ) (g : G) : ℝ :=
  if g = gStar then 1 - r₀ else -r₀

theorem abs_resistanceSwitchScore_le_one {G : Type*} [DecidableEq G] (gStar : G)
    {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (g : G) :
    |resistanceSwitchScore gStar r₀ g| ≤ 1 := by
  unfold resistanceSwitchScore
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem rejection_resistanceSwitchScore {G : Type*} [Fintype G] [DecidableEq G]
    (P : Law G) (gStar : G) (r₀ : ℝ) :
    rejection P (resistanceSwitchScore gStar r₀) = P.mass gStar - r₀ := by
  unfold rejection resistanceSwitchScore
  have hpt : ∀ g : G,
      P.mass g * (if g = gStar then 1 - r₀ else -r₀) =
        (if g = gStar then P.mass g else 0) - P.mass g * r₀ := by
    intro g
    split_ifs <;> ring
  simp [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.sum_mul, P.total]

def resistanceSwitchStepFactor {G : Type*} [DecidableEq G]
    (gStar : G) (r₀ : ℝ) (lam : ∀ t : ℕ, (Fin t → G) → ℝ) :
    ∀ t : ℕ, (Fin t → G) → G → ℝ :=
  fun t hist g => 1 + lam t hist * resistanceSwitchScore gStar r₀ g

def resistanceSwitchEProcess {G : Type*} [DecidableEq G]
    (gStar : G) (r₀ : ℝ) (lam : ∀ t : ℕ, (Fin t → G) → ℝ) :
    ℕ → (ℕ → G) → ℝ :=
  adaptiveBettingProcess (resistanceSwitchStepFactor gStar r₀ lam)

noncomputable def resistanceSwitchTestSupermartingale {G : Type*} [Fintype G] [DecidableEq G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : Law G) (gStar : G) {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1)
    (hnull : P.mass gStar ≤ r₀)
    (lam : ∀ t : ℕ, (Fin t → G) → ℝ)
    (hlam0 : ∀ t hist, 0 ≤ lam t hist) (hlam1 : ∀ t hist, lam t hist ≤ 1) :
    TestSupermartingale (coordFiltration G) (iidStreamMeasure P) :=
  adaptiveBettingProcess_testSupermartingale P (resistanceSwitchStepFactor gStar r₀ lam)
    (fun t hist g => one_add_mul_nonneg_of_abs_le_one
      (abs_le.mpr ⟨by linarith [hlam0 t hist], hlam1 t hist⟩)
      (abs_resistanceSwitchScore_le_one gStar hr0 hr1 g))
    (fun t hist => by
      unfold resistanceSwitchStepFactor
      rw [rejection_const_add_mul, rejection_resistanceSwitchScore]
      have hmul : lam t hist * (P.mass gStar - r₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hlam0 t hist) (by linarith)
      linarith)

theorem resistanceSwitchEProcess_anytime_valid {G : Type*} [Fintype G] [DecidableEq G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (P : Law G) (gStar : G) {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1)
    (hnull : P.mass gStar ≤ r₀)
    (lam : ∀ t : ℕ, (Fin t → G) → ℝ)
    (hlam0 : ∀ t hist, 0 ≤ lam t hist) (hlam1 : ∀ t hist, lam t hist ≤ 1) :
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure P).real
        {ω | ∃ t : ℕ, 1 / α ≤ resistanceSwitchEProcess gStar r₀ lam t ω} ≤ α) ∧
    (∀ (τ : (ℕ → G) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure P).real
        {ω | 1 / α ≤ resistanceSwitchEProcess gStar r₀ lam (τ ω) ω} ≤ α) := by
  let M := resistanceSwitchTestSupermartingale P gStar hr0 hr1 hnull lam hlam0 hlam1
  exact ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun τ {_α} hα => supermartingale_anytime_ville_stopped M τ hα⟩

theorem resistanceSwitch_pos_log_growth_of_escape {G : Type*} [Fintype G] [DecidableEq G]
    (P : Law G) (gStar : G) {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1)
    (hesc : r₀ < P.mass gStar) :
    let Z := resistanceSwitchScore gStar r₀
    let μ := P.mass gStar - r₀
    let lam := μ / 2
    0 < μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    (∀ g, 0 < 1 + lam * Z g) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection P (fun g => Real.log (1 + lam * Z g)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid P L) (fun ω => Real.log (bettingFiniteVal Z lam L ω)) := by
  intro Z μ lam
  have hZ : ∀ g, |Z g| ≤ 1 := abs_resistanceSwitchScore_le_one gStar hr0 hr1
  have hrejZ : rejection P Z = μ := rejection_resistanceSwitchScore P gStar r₀
  have hμ_pos : 0 < μ := by linarith
  have hmass_le : P.mass gStar ≤ 1 := by
    have hle := Finset.single_le_sum (fun g _ => P.nonneg g) (Finset.mem_univ gStar)
    linarith [P.total]
  have hμ_le : μ ≤ 1 := by linarith
  have hlam_abs : |lam| ≤ 1 / 2 := by
    dsimp only [lam]
    rw [abs_of_pos (by linarith)]
    linarith
  have hprod_abs : ∀ g, |lam * Z g| ≤ 1 / 2 := by
    intro g
    rw [abs_mul]
    calc
      |lam| * |Z g| ≤ (1 / 2) * 1 := mul_le_mul hlam_abs (hZ g) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hstep_log : μ ^ 2 / 4 ≤ rejection P (fun g => Real.log (1 + lam * Z g)) := by
    have hpt : ∀ g, -(lam ^ 2) + lam * Z g ≤ Real.log (1 + lam * Z g) := by
      intro g
      have hlog := log_one_add_ge_quad (hprod_abs g)
      have hZsq : (Z g) ^ 2 ≤ 1 := by
        have h1 := (sq_le_sq₀ (abs_nonneg (Z g)) (by norm_num : (0 : ℝ) ≤ 1)).mpr (hZ g)
        simpa [sq_abs] using h1
      have hquad : (lam * Z g) ^ 2 ≤ lam ^ 2 := by
        rw [mul_pow]
        calc
          lam ^ 2 * (Z g) ^ 2 ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hZsq (sq_nonneg lam)
          _ = lam ^ 2 := mul_one _
      linarith
    have hsum_le :
        rejection P (fun g => -(lam ^ 2) + lam * Z g) ≤
          rejection P (fun g => Real.log (1 + lam * Z g)) := by
      unfold rejection
      exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (P.nonneg g)
    have hlin : rejection P (fun g => -(lam ^ 2) + lam * Z g) = μ ^ 2 / 4 := by
      rw [rejection_const_add_mul, hrejZ]
      dsimp only [lam]
      ring
    linarith
  have hkelly := bettingProcess_kelly_log_growth P hZ (by rw [hrejZ]; exact hμ_pos.ne')
  have hkelly_iid : ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid P L) (fun ω => Real.log (bettingFiniteVal Z lam L ω)) := by
    simpa only [hrejZ] using hkelly.2.2.2
  exact ⟨hμ_pos, by dsimp only [lam]; linarith, by dsimp only [lam]; linarith,
    fun g => by linarith [(abs_le.mp (hprod_abs g)).1], by positivity, hstep_log, hkelly_iid⟩

def resistanceSwitchScoreRat {G : Type*} [DecidableEq G] (gStar : G) (r₀ : ℚ) (g : G) : ℚ :=
  if g = gStar then 1 - r₀ else -r₀

def evalResistanceSwitchBettingRat {G : Type*} [DecidableEq G]
    (gStar : G) (r₀ lam : ℚ) (obs : List G) : RatInterval :=
  evalBettingWealthRatTR
    (obs.map fun g => (lam, RatInterval.point (resistanceSwitchScoreRat gStar r₀ g)))

theorem resistanceSwitchScoreRat_cast {G : Type*} [DecidableEq G]
    (gStar : G) (r₀ : ℚ) (g : G) :
    (resistanceSwitchScoreRat gStar r₀ g : ℝ) = resistanceSwitchScore gStar (r₀ : ℝ) g := by
  unfold resistanceSwitchScoreRat resistanceSwitchScore
  split_ifs <;> push_cast <;> rfl

theorem evalResistanceSwitchBettingRat_ofFn_mem {G : Type*} [DecidableEq G] {L : ℕ}
    (gStar : G) (r₀ lam : ℚ) (obs : Fin L → G) :
    (evalResistanceSwitchBettingRat gStar r₀ lam (List.ofFn obs)).containsReal
      (bettingFiniteVal (resistanceSwitchScore gStar (r₀ : ℝ)) (lam : ℝ) L obs) := by
  unfold evalResistanceSwitchBettingRat bettingFiniteVal
  rw [evalBettingWealthRatTR_eq, List.map_ofFn]
  have h := evalBettingWealthRat_ofFn_mem
    ((fun g => (lam, RatInterval.point (resistanceSwitchScoreRat gStar r₀ g))) ∘ obs)
    (fun t => (resistanceSwitchScoreRat gStar r₀ (obs t) : ℝ))
    (fun t => RatInterval.point_mem (resistanceSwitchScoreRat gStar r₀ (obs t)))
  simpa only [Function.comp_apply, resistanceSwitchScoreRat_cast] using h

theorem resistanceSwitch_computable_ball_confidence_set_sound {G : Type*} [Fintype G] [DecidableEq G]
    {L : ℕ} (Q : Law G) (gStar : G) {r₀ lam : ℚ}
    (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hnull : Q.mass gStar ≤ (r₀ : ℝ))
    (P : Law (Fin L → G)) {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P (fun obs =>
        decideConfidenceSetMembershipRat α δ
          (evalResistanceSwitchBettingRat gStar r₀ lam (List.ofFn obs)) = true) ∧
    probability P (fun obs =>
      decideConfidenceSetRejectionRat α δ
        (evalResistanceSwitchBettingRat gStar r₀ lam (List.ofFn obs)) = true) ≤
      (α : ℝ) := by
  have hr0R : (0 : ℝ) ≤ (r₀ : ℝ) := Rat.cast_nonneg.mpr hr0
  have hr1R : (r₀ : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hlam0R : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr hlam0
  have hlam1R : (lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  let e : FiniteEValue (iid Q L) :=
    bettingProcess_finiteEValue Q (resistanceSwitchScore gStar (r₀ : ℝ)) (lam : ℝ) L
      (fun g => one_add_mul_nonneg_of_abs_le_one
        (abs_le.mpr ⟨by linarith, hlam1R⟩)
        (abs_resistanceSwitchScore_le_one gStar hr0R hr1R g))
      (by
        rw [rejection_resistanceSwitchScore]
        exact mul_nonpos_of_nonneg_of_nonpos hlam0R (by linarith))
  exact computable_ball_confidence_set_sound
    (Θ := Unit) (E := fun _ => e.val)
    (B := fun _ obs => evalResistanceSwitchBettingRat gStar r₀ lam (List.ofFn obs))
    P (iid Q L) (θ := ())
    (fun obs => evalResistanceSwitchBettingRat_ofFn_mem gStar r₀ lam obs)
    e.nonneg e.expect_le_one hα hTV

def nicholMatRat (d : Fin 2) (i j : Fin 3) : ℚ :=
  match d.val, i.val, j.val with
  | 0, 0, 0 => 1 / 2
  | 0, 0, 1 => 1 / 2
  | 0, 1, 1 => 1
  | 0, 2, 0 => 3 / 4
  | 0, 2, 1 => 1 / 4
  | 1, 0, 0 => 1 / 2
  | 1, 0, 2 => 1 / 2
  | 1, 1, 0 => 3 / 4
  | 1, 1, 2 => 1 / 4
  | 1, 2, 2 => 1
  | _, _, _ => 0

def nicholFitnessRat (d : Fin 2) (g : Fin 3) : ℚ :=
  match d.val, g.val with
  | 0, 0 => 1 / 4
  | 0, 1 => 1
  | 0, 2 => 1 / 10
  | 1, 0 => 1 / 4
  | 1, 1 => 1 / 10
  | 1, 2 => 1
  | _, _ => 0

def nicholStepRat (d : Fin 2) (p : Fin 3 → ℚ) (j : Fin 3) : ℚ :=
  p 0 * nicholMatRat d 0 j + p 1 * nicholMatRat d 1 j + p 2 * nicholMatRat d 2 j

def nicholLoadRat (d : Fin 2) (p : Fin 3 → ℚ) : ℚ :=
  p 0 * nicholFitnessRat d 0 + p 1 * nicholFitnessRat d 1 + p 2 * nicholFitnessRat d 2

def applyScheduleRat : List (Fin 2) → (Fin 3 → ℚ) → (Fin 3 → ℚ)
  | [], p => p
  | d :: ds, p => applyScheduleRat ds (nicholStepRat d p)

def scheduleCumulativeLoadRat : List (Fin 2) → (Fin 3 → ℚ) → ℚ
  | [], _ => 0
  | d :: ds, p => nicholLoadRat d p + scheduleCumulativeLoadRat ds (nicholStepRat d p)

theorem witness_collateral_steering_beats_monotherapy :
    applyScheduleRat [0, 1] ![1, 0, 0] 1 ≠ applyScheduleRat [1, 0] ![1, 0, 0] 1 ∧
    nicholLoadRat 0 ![3 / 5, 0, 2 / 5] = 19 / 100 ∧
    nicholLoadRat 1 ![3 / 5, 2 / 5, 0] = 19 / 100 ∧
    (19 / 100 : ℚ) < 1 ∧
    scheduleCumulativeLoadRat [0, 1, 0, 1] ![1, 0, 0] <
      scheduleCumulativeLoadRat [0, 0, 0, 0] ![1, 0, 0] ∧
    scheduleCumulativeLoadRat [0, 1, 0, 1] ![1, 0, 0] <
      scheduleCumulativeLoadRat [1, 1, 1, 1] ![1, 0, 0] := by
  decide +kernel

theorem witness_resistance_switch_triggered :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalResistanceSwitchBettingRat (G := Fin 3) ⟨1, by decide⟩ (1 / 4) 1
        [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
         ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) = true := by
  decide +kernel

end ResistanceSwitchEProcess

end Rhone.Statistics.EvolutionaryCounterfactuals
