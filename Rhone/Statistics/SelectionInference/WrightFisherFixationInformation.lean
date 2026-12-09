/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.Statistics.SelectionInference.WrightFisherBayesBound
public import Rhone.MarkovChain.HittingTime
/-! # Wright-Fisher information through truncated fixation exposure -/

@[expose] public section
namespace Rhone.Statistics.WrightFisherFixationInformation
open MeasureTheory Rhone.MarkovChain Rhone.Probability.Fisher
open scoped BigOperators
noncomputable def informativeExposure (N : ℕ) (s : ℝ) (n : ℕ) (i : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.range n, (wfSelectedChain N s).survival {0, Fin.last N} k i

theorem informativeExposure_eq_integral_truncated_hitTime
    (N n : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    informativeExposure N s n i =
      ∫ ω : ℕ → Fin (N + 1),
        ((min (n : ℕ∞) (hitTime {0, Fin.last N} ω)).toNat : ℝ)
          ∂(wfSelectedChain N s).pathLaw i := by
  classical
  let C := wfSelectedChain N s
  let A : Finset (Fin (N + 1)) := {0, Fin.last N}
  have hA : C.IsAbsorbingSet A := by
    intro a ha
    rcases (by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using ha :
      a = 0 ∨ a = Fin.last N) with rfl | rfl
    · change binomRow N (wfSelectedFrequency s ((↑(0 : Fin (N + 1)) : ℝ) / N)) 0 = 1
      simp [binomRow, wfSelectedFrequency, wfSelectionNormalizer]
    · change binomRow N (wfSelectedFrequency s ((Fin.last N : ℝ) / N)) N = 1
      by_cases hN : N = 0
      · simp [hN, binomRow]
      · simp [binomRow, wfSelectedFrequency, wfSelectionNormalizer, hN, Real.exp_ne_zero]
  have hc (ω : ℕ → Fin (N + 1))
      (hs : ∀ k, ω k ∈ A → ω (k + 1) ∈ A) :
      ((min (n : ℕ∞) (hitTime A ω)).toNat : ℝ) =
        ∑ k ∈ Finset.range n, if ω k ∈ A then (0 : ℝ) else 1 := by
    by_cases hh : ∃ k, ω k ∈ A
    · obtain ⟨m, hm, hmem, hlt⟩ := hitTime_eq_natCast hh
      have hge : ∀ k, m ≤ k → ω k ∈ A := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hmem
        | succ k _ ih => exact hs k ih
      have he (k : ℕ) : (if ω k ∈ A then (0 : ℝ) else 1) =
          if k < m then 1 else 0 := by
        by_cases hk : k < m
        · simp [hk, hlt k hk]
        · simp [hk, hge k (Nat.le_of_not_gt hk)]
      rw [hm]
      have hemin : min (n : ℕ∞) (m : ℕ∞) = ((min n m : ℕ) : ℕ∞) := by
        by_cases hn : n ≤ m
        · rw [min_eq_left hn, min_eq_left (ENat.natCast_le_natCast.2 hn)]
        · have hm : m ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hn)
          rw [min_eq_right hm, min_eq_right (ENat.natCast_le_natCast.2 hm)]
      rw [hemin]
      simp only [ENat.toNat_natCast, he]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      rw [show (Finset.range n).filter (fun k => k < m) = Finset.range (min n m) by
        ext k; simp [lt_min_iff]]
      simp
    · have hall : ∀ k, ω k ∉ A := by simpa using hh
      rw [hitTime_eq_top_iff.2 hall]
      simp [hall]
  have hae : (fun ω : ℕ → Fin (N + 1) =>
      ((min (n : ℕ∞) (hitTime A ω)).toNat : ℝ)) =ᵐ[C.pathLaw i]
        (fun ω => ∑ k ∈ Finset.range n, if ω k ∈ A then (0 : ℝ) else 1) := by
    filter_upwards [C.ae_stays_mem hA i] with ω hω
    exact hc ω hω
  change informativeExposure N s n i =
    ∫ ω, ((min (n : ℕ∞) (hitTime A ω)).toNat : ℝ) ∂C.pathLaw i
  rw [integral_congr_ae hae, integral_finsetSum _ (fun k _ =>
    C.integrable_eval (fun j => if j ∈ A then (0 : ℝ) else 1) k i)]
  unfold informativeExposure
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C.integral_eval k (fun j => if j ∈ A then (0 : ℝ) else 1) i]
  change C.survival A k i = C.expectN k (fun j => if j ∈ A then (0 : ℝ) else 1) i
  rw [FinChain.expectN_apply, FinChain.survival]
  simp only [mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  rw [show (Finset.univ.filter fun j => j ∉ A) = Aᶜ by ext j; simp]

theorem wf_pathFisherInformation_le_exposure
    (N n : ℕ) (s : ℝ) (i : Fin (N + 1)) :
    FinChain.pathFisherInformation (wfSelectedChain N) s n i ≤
      (N : ℝ) / 4 * informativeExposure N s n i := by
  classical
  let A : Finset (Fin (N + 1)) := {0, Fin.last N}
  have hr (j : Fin (N + 1)) :
      (N : ℝ) * wfSelectedFrequency s ((j : ℝ) / N) *
        (1 - wfSelectedFrequency s ((j : ℝ) / N)) ≤
        if j ∈ A then 0 else (N : ℝ) / 4 := by
    by_cases hj : j ∈ A
    · rw [ite_eq_left hj]
      rcases (by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hj :
        j = 0 ∨ j = Fin.last N) with rfl | rfl
      · simp [wfSelectedFrequency, wfSelectionNormalizer]
      · by_cases hN : N = 0
        · simp [hN]
        · simp [wfSelectedFrequency, wfSelectionNormalizer, hN, Real.exp_ne_zero]
    · rw [ite_eq_right hj]
      have hs := sq_nonneg (wfSelectedFrequency s ((j : ℝ) / N) - 1 / 2)
      nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hs]
  have he (k : ℕ) :
      (wfSelectedChain N s).expectN k
        (fun j => if j ∈ A then 0 else (N : ℝ) / 4) i =
        (N : ℝ) / 4 * (wfSelectedChain N s).survival A k i := by
    rw [FinChain.expectN_apply, FinChain.survival, Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, zero_add]
    rw [show (Finset.univ.filter fun j => j ∉ A) = Aᶜ by ext j; simp]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [wf_pathFisherInformation, informativeExposure, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hh := (wfSelectedChain N s).expectN_mono k hr i
  simpa only [he, A] using hh

theorem wf_jointScoreInformation_le_prior_exposure
    (N n : ℕ) (i : Fin (N + 1))
    (M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))))
    (prior : ℝ → ℝ)
    (hfactor : ∀ s ω, M.density s ω =
      prior s * (wfSelectedChain N s).finitePathMass n i ω) :
    jointScoreInformation M ≤ (∫ s : ℝ, (deriv prior s) ^ 2 / prior s) +
      (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i := by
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
  have hEnn (s : ℝ) : 0 ≤ informativeExposure N s n i :=
    Finset.sum_nonneg fun k _ => (wfSelectedChain N s).survival_nonneg _ k i
  have hEle (s : ℝ) : informativeExposure N s n i ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        exact (wfSelectedChain N s).survival_le_one _ k i
      _ = (n : ℝ) := by simp
  have hPm (a b : Fin (N + 1)) : Measurable (fun s => (wfSelectedChain N s).P a b) :=
    (show Differentiable ℝ (fun s => (wfSelectedChain N s).P a b) from
      fun s => (hasDerivAt_wfSelectedRow N s a b).differentiableAt).continuous.measurable
  have hstep (k : ℕ) (a b : Fin (N + 1)) :
      Measurable (fun s => (wfSelectedChain N s).stepN k a b) := by
    induction k generalizing a b with
    | zero => simp only [FinChain.stepN_zero]; fun_prop
    | succ k ih =>
      simp only [FinChain.stepN_succ, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun y _ => (hPm a y).mul (ih y b)
  have hEm : Measurable (fun s => informativeExposure N s n i) := by
    unfold informativeExposure FinChain.survival
    exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun y _ => hstep k i y
  have hpriorEInt : Integrable (fun s : ℝ => prior s * informativeExposure N s n i) := by
    apply (hpriorInt.mul_const (n : ℝ)).mono'
      (hpriorInt.aestronglyMeasurable.mul hEm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun s => by
      change ‖prior s * informativeExposure N s n i‖ ≤ prior s * (n : ℝ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpriorNN s), abs_of_nonneg (hEnn s)]
      exact mul_le_mul_of_nonneg_left (hEle s) (hpriorNN s)
  have hlikNN (s : ℝ) : 0 ≤ FinChain.pathFisherInformation (wfSelectedChain N) s n i := by
    unfold FinChain.pathFisherInformation fisherScore
    exact Finset.sum_nonneg fun ω _ => div_nonneg (sq_nonneg _)
      (FinChain.finitePathMass_nonneg (wfSelectedChain N s) n i ω)
  have hw : (∫ s : ℝ, prior s *
      FinChain.pathFisherInformation (wfSelectedChain N) s n i) ≤
      (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i := by
    calc
      _ ≤ ∫ s : ℝ, (N : ℝ) / 4 * (prior s * informativeExposure N s n i) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun s => mul_nonneg (hpriorNN s) (hlikNN s))
          (hpriorEInt.const_mul _) (Filter.Eventually.of_forall fun s => by
            have hh := mul_le_mul_of_nonneg_left
              (wf_pathFisherInformation_le_exposure N n s i) (hpriorNN s)
            nlinarith only [hh])
      _ = (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i :=
        integral_const_mul _ _
  rw [Rhone.Statistics.WrightFisherBayesBound.wf_jointScoreInformation_eq N n i M prior hfactor]
  linarith

theorem wf_vanTrees_lower_prior_exposure
    (N n : ℕ) (i : Fin (N + 1))
    (M : BayesianDensity (Measure.count : Measure (Fin n → Fin (N + 1))))
    (prior : ℝ → ℝ)
    (hfactor : ∀ s ω, M.density s ω =
      prior s * (wfSelectedChain N s).finitePathMass n i ω)
    (T : (Fin n → Fin (N + 1)) → ℝ) (hT : BayesianEstimatorRegular M T) :
    0 < (∫ s : ℝ, (deriv prior s) ^ 2 / prior s) +
      (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i ∧
      1 / ((∫ s : ℝ, (deriv prior s) ^ 2 / prior s) +
      (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i) ≤ bayesRisk M T := by
  have hv := vanTrees_joint M T hT
  have hu := wf_jointScoreInformation_le_prior_exposure N n i M prior hfactor
  have hrisk : 0 ≤ bayesRisk M T := by
    unfold bayesRisk
    exact integral_nonneg fun ω => integral_nonneg fun s =>
      mul_nonneg (sq_nonneg _) (M.nonneg s ω)
  have hbound : 1 ≤ bayesRisk M T *
      ((∫ s : ℝ, deriv prior s ^ 2 / prior s) +
        (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i) :=
    hv.trans (mul_le_mul_of_nonneg_left hu hrisk)
  have hpos : 0 < (∫ s : ℝ, deriv prior s ^ 2 / prior s) +
      (N : ℝ) / 4 * ∫ s : ℝ, prior s * informativeExposure N s n i := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hrisk (le_of_not_gt hn)
    linarith
  refine ⟨hpos, ?_⟩
  apply (div_le_iff₀ hpos).2
  nlinarith only [hbound]

end Rhone.Statistics.WrightFisherFixationInformation
