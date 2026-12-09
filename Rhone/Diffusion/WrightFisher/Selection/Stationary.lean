/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.ScalarStationaryChainLimit
public import Rhone.Diffusion.Polynomial.StationaryGeneratorAnnihilation
public import Rhone.Diffusion.WrightFisher.Selection.StationaryCharacterization
public import Rhone.Diffusion.WrightFisher.Selection.MutationGeneratorLimit

/-!
# Wright–Fisher paths with selected stationary marginals

Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain Analysis Polynomial
open scoped NNReal BoundedContinuousFunction

/-- Source: durrett2008, sec. 7.5, 7.17, eq. (7.27)–(7.28), pp. 270–271. -/
theorem wrightFisherSelectionMutation_stationaryMarginalLaw_exists
    (sigma : ℝ) {theta1 theta2 : ℝ}
    (h1 : 0 < theta1) (h2 : 0 < theta2) :
    ∃ P : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, ∀ t, w t ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : ℝ[X], ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → ℝ) →ᵇ ℝ,
          (∫ w, ((p.eval (w t) - p.eval (w s)) -
            ∫ u in (s : ℝ)..t,
              wfSelectionMutationGenerator sigma theta1 theta2
                (fun z => p.eval z) (w u.toNNReal)) *
              h (fun j => w (r j)) ∂P) = 0) ∧
      ∀ t : ℝ≥0, P.map (fun w => w t) =
        wrightMeasureSel sigma theta1 theta2 := by
  have hy01 : ∀ N : ℕ, ∀ z : Fin (N + 1),
      ((z : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro N z
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · exact freq_mem_Icc hN z
  let B := wfSMBound sigma theta1 theta2
  let c := max B (1 / 4 + B ^ 2)
  let C4 := 3 / 2 + 8 * B ^ 4
  let e : ℕ → ℝ := fun N => C4 / N
  have hβ : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      |(wfSMChain sigma theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) z -
        ((z : ℕ) : ℝ) / N| ≤ c / N := by
    filter_upwards [wfSMChain_drift_eventually sigma h1.le h2.le] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (le_max_left B (1 / 4 + B ^ 2))
      (Nat.cast_nonneg N))
  have hv : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (wfSMChain sigma theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) z ≤ c / N := by
    filter_upwards [wfSMChain_secondMoment_eventually sigma h1.le h2.le] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (le_max_right B (1 / 4 + B ^ 2))
      (Nat.cast_nonneg N))
  have hq : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (wfSMChain sigma theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) z ≤ e N / N := by
    filter_upwards [wfSMChain_fourthMoment_eventually sigma h1.le h2.le] with N hN z
    refine (hN z).trans (le_of_eq ?_)
    dsimp [e, C4, B]
    rw [div_div, sq]
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C4
  have hD : ∀ f ∈ polynomialFunctions,
      Continuous f ∧ Continuous (wfSelectionMutationGenerator sigma theta1 theta2 f) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.continuous, ?_⟩
    have hp : wfSelectionMutationGenerator sigma theta1 theta2 (fun z => p.eval z) =
        fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
          (sigma * z * (1 - z) + (theta1 * (1 - z) - theta2 * z) / 2) *
            p.derivative.eval z :=
      funext fun z => by rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    rw [hp]
    fun_prop
  obtain ⟨P, hP, hmem, hmart, hstat⟩ := exists_stationary_scalar_martingale_limit
    (fun N => wfSMChain sigma theta1 theta2 N) (fun N z => ((z : ℕ) : ℝ) / N)
    (fun N => (N : ℝ)) hy01 tendsto_natCast_atTop_atTop c e hβ hv hq he
    (wfSM_generatorLimit_polynomial sigma h1.le h2.le) hD
  have : IsProbabilityMeasure P := hP
  have hev : ∀ t : ℝ≥0, Measurable fun w : C(ℝ≥0, ℝ) => w t :=
    fun t => (continuous_eval_const t).measurable
  have hsupport : P.map (fun w => w (0 : ℝ≥0)) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply (hev 0) measurableSet_Icc.compl]
    exact mem_ae_iff.1 (hmem.mono fun w hw => hw 0)
  have hann : ∀ p : ℝ[X],
      (∫ x, wfSelectionMutationGenerator sigma theta1 theta2
        (fun z => p.eval z) x ∂(P.map (fun w => w (0 : ℝ≥0)))) = 0 := by
    intro p
    have hpD : (fun z => p.eval z) ∈ polynomialFunctions := ⟨p, rfl⟩
    apply integral_eq_zero_of_stationary_path_defect hmem hstat
      p.continuous (hD _ hpD).2
    have hm := hmart _ hpD 0 1 zero_le_one 0 Fin.elim0 (fun j => j.elim0)
      (BoundedContinuousFunction.const _ 1)
    simpa only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
      NNReal.coe_one] using hm
  have hselected := eq_wrightMeasureSel_of_wfSelectionMutation_annihilator
    sigma h1 h2 hsupport hann
  refine ⟨P, hP, hmem, ?_, fun t => (hstat t).trans hselected⟩
  intro p s t hst k r hr h
  exact hmart (fun z => p.eval z) ⟨p, rfl⟩ s t hst k r hr h

end Rhone.Diffusion
