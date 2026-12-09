/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LinkageDisequilibrium.MarginalHeterozygosity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # First-locus heterozygosity on the recombining Wright–Fisher census clock -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.WFAllocationLD

open Filter Topology

/-- Source: durrett2008, sec. 1.2, eq. (1.4), p. 7, sec. 8.2, pp. 322–323. -/
theorem recombining_focal_expectN (M : ℕ) (hM : 0 < M) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (t : ℕ) (a : AlleleCounts M 4) :
    (ldWFChain M hM r 0 hr hr' le_rfl (by norm_num)).expectN t
        (fun b => ldMarginalH (countGametes M b)) a =
      (1 - 1/(M : ℝ))^t * ldMarginalH (countGametes M a) := by
  let C := ldWFChain M hM r 0 hr hr' le_rfl (by norm_num)
  let H := fun b => ldMarginalH (countGametes M b)
  have oneStep : C.expect H = (1 - 1/(M : ℝ)) • H := by
    funext b
    change samplingExpectation M (forcedGametes r 0 (countGametes M b)) H = _
    have hpos (i : Fin 4) : 0 ≤ Dynamics.TwoLocusSelection.vector (countGametes M b) i := by
      fin_cases i <;> change 0 ≤ (_ : ℝ) / M <;> positivity
    have htot := count_gametes_total M hM b
    have hforced := (forced_gametes_distribution r 0 _ hr hr' le_rfl (by norm_num) hpos htot).2
    dsimp only [H]
    rw [sampling_marginal_heterozygosity M hM _ hforced, forced_marginal_heterozygosity r 0 _ htot]
    simp
  change C.expectN t H a = _ * H a
  induction t with
  | zero => simp
  | succ t ih =>
    rw [FinChain.expectN_succ', oneStep, FinChain.expectN_smul]
    change (1 - 1/(M : ℝ)) * C.expectN t H a = _
    rw [ih, pow_succ]
    ring

/-- Source: durrett2008, sec. 8.2, Thm. 8.6, pp. 322–323. -/
theorem recombining_focal_clock_multiple (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (hdiv : Tendsto M atTop atTop) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (a : ∀ n, AlleleCounts (M n) 4) {H₀ : ℝ}
    (hstart : Tendsto (fun n => ldMarginalH (countGametes (M n) (a n))) atTop (𝓝 H₀)) (k : ℕ) :
    Tendsto (fun n => (ldWFChain (M n) (hM n) (r n) 0 (hr n) (hr' n) le_rfl (by norm_num)).expectN
      (M n * k) (fun b => ldMarginalH (countGametes (M n) b)) (a n)) atTop
      (𝓝 (Real.exp (-1)^k * H₀)) := by
  simp only [recombining_focal_expectN, pow_mul]
  apply Tendsto.mul _ hstart
  have hclock : Tendsto (fun n => (1 - 1/(M n : ℝ)) ^ M n) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [Function.comp_def, neg_div, ← sub_eq_add_neg] using
      (Real.tendsto_one_add_div_pow_exp (-1)).comp hdiv
  exact hclock.pow k

theorem recombining_focal_unit_time_limit (M : ℕ → ℕ) (hM : ∀ n, 0 < M n)
    (hdiv : Tendsto M atTop atTop) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (a : ∀ n, AlleleCounts (M n) 4) {H₀ : ℝ}
    (hstart : Tendsto (fun n => ldMarginalH (countGametes (M n) (a n))) atTop (𝓝 H₀)) :
    Tendsto (fun n => (ldWFChain (M n) (hM n) (r n) 0 (hr n) (hr' n) le_rfl (by norm_num)).expectN
      (M n) (fun b => ldMarginalH (countGametes (M n) b)) (a n)) atTop (𝓝 (Real.exp (-1) * H₀)) := by
  simpa using recombining_focal_clock_multiple M hM hdiv r hr hr' a hstart 1

def censusClockCouplingStart (n : ℕ) : AlleleCounts (2*n) 4 :=
  ⟨![n,0,0,n], Finset.mem_piAntidiag.mpr ⟨by simp [Fin.sum_univ_four]; omega, by simp⟩⟩

private theorem pairedStart_H {n : ℕ} (hn : 0 < n) :
    ldMarginalH (countGametes (2*n) (censusClockCouplingStart n)) = 1/4 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  norm_num [ldMarginalH, Dynamics.Gametes.pA, countGametes, Dynamics.TwoLocusSelection.fromVector,
    censusClockCouplingStart, hn', mul_comm]
  field_simp
  norm_num

theorem bounded_census_recombination_witness :
    (ldWFChain 2 (by decide) (1/2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)).expectN 2
        (fun b => ldMarginalH (countGametes 2 b)) (censusClockCouplingStart 1) = 1/16 ∧
    (ldWFChain 4 (by decide) (1/4) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)).expectN 4
        (fun b => ldMarginalH (countGametes 4 b)) (censusClockCouplingStart 2) = 81/1024 := by
  constructor <;> rw [recombining_focal_expectN]
  · rw [pairedStart_H (by decide : 0 < 1)]
    norm_num
  · rw [pairedStart_H (by decide : 0 < 2)]
    norm_num

end Rhone.MarkovChain.WFAllocationLD
