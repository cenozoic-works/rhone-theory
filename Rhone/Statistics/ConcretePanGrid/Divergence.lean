/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.BinaryTest
public import Rhone.Statistics.FiniteObservationRate.Divergence
public import Rhone.Statistics.ConcretePanGrid.TestingEndpoint
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The concrete pan-grid obstruction through the binary divergence -/

@[expose] public section

noncomputable section

namespace Rhone.Statistics.ConcretePanGrid.Divergence

open MeasureTheory Filter Finset
open Rhone.Probability.FiniteDivergence Rhone.Statistics.FiniteObservationRate.Divergence
open Rhone.Statistics.ThreeTipSites Rhone.Statistics.ThreeSiteSeparator
  Rhone.Algebra.Identifiability Rhone.MarkovChain.Identifiability Rhone.Statistics.Identifiability
open Rhone.Statistics.DependenceBudget Rhone.Statistics.DependentPairedTest
  Rhone.Statistics.ConcreteBettingFeatures
open Rhone.Statistics.Identifiability.FinitePanelSampling Rhone.Statistics.ConcretePanGrid
  Rhone.Statistics.ConcretePatternMoments

theorem log_le_quartic {y s ℓ : ℝ} (hs : s < 1) (hlo : -s ≤ 1 - y) (hhi : 1 - y ≤ s)
    (h : -(1 - y) - (1 - y) ^ 2 / 2 - (1 - y) ^ 3 / 3 - (1 - y) ^ 4 / 4 + s ^ 5 / (1 - s) ≤ ℓ) :
    Real.log y ≤ ℓ := by
  have habs : |1 - y| ≤ s := abs_le.mpr ⟨hlo, hhi⟩
  have hlt : |1 - y| < 1 := habs.trans_lt hs
  have key := Real.abs_log_sub_add_sum_range_le hlt 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_sub_cancel] at key
  have hrem : |1 - y| ^ (4 + 1) / (1 - |1 - y|) ≤ s ^ 5 / (1 - s) := by
    apply div_le_div₀ (pow_nonneg ((abs_nonneg _).trans habs) 5)
      (pow_le_pow_left₀ (abs_nonneg _) habs 5) (by linarith) (by linarith)
  have hk := (abs_le.mp key).2
  norm_num at hk hrem ⊢
  linarith

theorem class_term_le {n p q B : ℝ} (hnp : 0 ≤ n * p)
    (hlo : -(6 / 10000 : ℝ) ≤ 1 - p / q) (hhi : 1 - p / q ≤ 6 / 10000)
    (hpoly : n * p * (-(1 - p / q) - (1 - p / q) ^ 2 / 2 - (1 - p / q) ^ 3 / 3 -
      (1 - p / q) ^ 4 / 4 + (6 / 10000 : ℝ) ^ 5 / (1 - 6 / 10000)) ≤ B) :
    n * (p * Real.log (p / q)) ≤ B := by
  have hl := log_le_quartic (y := p / q) (by norm_num) hlo hhi le_rfl
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl hnp).trans hpoly

def klTermBudget : Fin 14 → ℤ := ![-6800032782069917963, 12836853185348452545,
  -3701244559142063719, 21633026117923129143, -6920687551916513697, -10798434899624637795,
  -6747850692294943187, -20999873973805539161, 13385249273325186849, 6986095858509854061,
  -2641725498239565748, -541938440452209007, 3114437321812022665, 1205704781058527001]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem kl_term_le (c : Fin 14) :
    (sourceClassCount c : ℝ) *
        (sourceClassMass c * Real.log (sourceClassMass c / candidateClassMass c)) ≤
      (klTermBudget c : ℝ) / 10 ^ 24 := by
  fin_cases c <;>
    exact class_term_le (by norm_num [sourceClassCount, sourceClassMass])
      (by norm_num [sourceClassMass, candidateClassMass])
      (by norm_num [sourceClassMass, candidateClassMass])
      (by norm_num [sourceClassCount, sourceClassMass, candidateClassMass, klTermBudget])

theorem source_candidate_kl_le :
    kl (toFiniteLaw sourceLaw) (toFiniteLaw candidateLaw) ≤ 9578140431781987 / 10 ^ 24 := by
  have hsum : kl (toFiniteLaw sourceLaw) (toFiniteLaw candidateLaw) =
      ∑ c : Fin 14, (sourceClassCount c : ℝ) *
        (sourceClassMass c * Real.log (sourceClassMass c / candidateClassMass c)) := by
    unfold kl
    simp only [toFiniteLaw_mass, source_mass_class]
    exact full_class_sum
      (fun c => sourceClassMass c * Real.log (sourceClassMass c / candidateClassMass c))
  rw [hsum]
  calc _ ≤ ∑ c : Fin 14, (klTermBudget c : ℝ) / 10 ^ 24 := sum_le_sum fun c _ => kl_term_le c
    _ = 9578140431781987 / 10 ^ 24 := by norm_num [Fin.sum_univ_succ, klTermBudget]

theorem binKL_four_fifths_one_twentieth_gt : (19062 : ℝ) / 10000 < binKL (4 / 5) (1 / 20) := by
  have hlog2 := Real.log_two_gt_d9
  have h1916 : Real.log (19 / 16) ≤ 172096 / 1000000 :=
    log_le_quartic (s := 3 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h419 : Real.log (4 / 19) = -Real.log (19 / 16) - 2 * Real.log 2 := by
    rw [show (4 / 19 : ℝ) = (19 / 16)⁻¹ * (2 ^ 2)⁻¹ by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast
    ring
  unfold binKL
  rw [show (4 / 5 : ℝ) / (1 / 20) = 16 by norm_num,
    show (1 - 4 / 5 : ℝ) / (1 - 1 / 20) = 4 / 19 by norm_num, h16, h419]
  norm_num at hlog2 ⊢
  linarith

theorem actual_source_candidate_obstruction_sharp {N : ℕ} (hN : N ≤ 199000000)
    (φ : (Fin N → Panel 4 3) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsize : rejection (iid candidateLaw N) φ ≤ 1 / 20) :
    rejection (iid sourceLaw N) φ < 4 / 5 := by
  by_contra hpower
  replace hpower := not_lt.mp hpower
  have hac : AbsCont (toFiniteLaw sourceLaw) (toFiniteLaw candidateLaw) := fun x hx =>
    absurd hx (candidate_class_positive (rowClass (rowOf x))).ne'
  have hrej : ∀ P : Law (Panel 4 3),
      rejection (iid P N) φ = ∑ x, φ x * (prodN (toFiniteLaw P) N).mass x := fun P =>
    sum_congr rfl fun x _ => mul_comm _ _
  rw [hrej] at hsize hpower
  have hbin := binKL_le_mul_kl_prodN (toFiniteLaw sourceLaw) (toFiniteLaw candidateLaw) hac N
    φ (fun x => (hφ x).1) (fun x => (hφ x).2) (a₀ := 1 / 20) (b₀ := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) hsize hpower
  have hkl := source_candidate_kl_le
  have hkl0 := gibbs _ _ hac
  have hN' : (N : ℝ) ≤ 199000000 := by exact_mod_cast hN
  have hgt := binKL_four_fifths_one_twentieth_gt
  nlinarith [mul_le_mul_of_nonneg_right hN' hkl0]

theorem exists_pan_full_sequence_obstruction_sharp :
    ∃ r : ℝ → ℝ, LocallyIntegrable r volume ∧ (∀ t, 0 ≤ r t) ∧
      Tendsto (integratedClock r) atTop atTop ∧
      ∀ N : ℕ, N ≤ 199000000 → ∀ φ : (Fin N → Panel 4 3) → ℝ,
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∫ x, φ x ∂iidLaw
          (law (uniformBlockRoots 4 3 (by norm_num)) 2 (PanThreeSample.durationLaw r)) N) ≤
            (1 : ℝ) / 20 →
        (∫ x, φ x ∂iidLaw
          (TwoIslandSpatial.spatialSequenceLaw (uniformBlockRoots 4 3 (by norm_num))
            2 1 (1 / 100)) N) < (4 : ℝ) / 5 := by
  obtain ⟨r, hr, hn, ht, he⟩ := exists_pan_candidate_law
  refine ⟨r, hr, hn, ht, ?_⟩
  intro N hN φ hφ hsize
  rw [he, iid_integral] at hsize
  rw [← source_spatial_observer, iid_integral]
  exact actual_source_candidate_obstruction_sharp hN φ hφ hsize

end Rhone.Statistics.ConcretePanGrid.Divergence
