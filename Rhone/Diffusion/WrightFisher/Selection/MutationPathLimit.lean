/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.MutationGeneratorLimit
public import Rhone.Diffusion.ChainPathLimitDrift

/-!
# Existence of the Wright–Fisher selection and mutation law

Source: durrett2008, sec. 7.2, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain Analysis
open scoped NNReal BoundedContinuousFunction

theorem wrightFisherSelectionMutationDiffusionLaw_exists
    (s : ℝ) {theta1 theta2 x : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P := by
  have hle : ∀ N : ℕ, ⌊x * N⌋₊ < N + 1 := fun N => by
    have h1 : x * N ≤ N := by nlinarith [hx.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le h1 |>.trans (by simp))
  let i : ∀ N : ℕ, Fin (N + 1) := fun N => ⟨⌊x * N⌋₊, hle N⟩
  have hi : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have hb : Tendsto (fun N : ℕ => x - 1 / (N : ℝ)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : x * N - 1 < ⌊x * N⌋₊ := by
        have := Nat.lt_floor_add_one (x * N)
        linarith
      have e : x - 1 / (N : ℝ) = (x * N - 1) / N := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1.le hNpos.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hNpos]
      exact Nat.floor_le (by have := hx.1; positivity)
  have hy01 : ∀ N : ℕ, ∀ z : Fin (N + 1),
      ((z : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro N z
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · exact freq_mem_Icc hN z
  let B := wfSMBound s theta1 theta2
  let c := max B (1 / 4 + B ^ 2)
  let C4 := 3 / 2 + 8 * B ^ 4
  let e : ℕ → ℝ := fun N => C4 / N
  have hβ : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      |(wfSMChain s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) z -
        ((z : ℕ) : ℝ) / N| ≤ c / N := by
    filter_upwards [wfSMChain_drift_eventually s htheta1 htheta2] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (le_max_left B (1 / 4 + B ^ 2))
      (Nat.cast_nonneg N))
  have hv : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (wfSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) z ≤ c / N := by
    filter_upwards [wfSMChain_secondMoment_eventually s htheta1 htheta2] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (le_max_right B (1 / 4 + B ^ 2))
      (Nat.cast_nonneg N))
  have hq : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (wfSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) z ≤ e N / N := by
    filter_upwards [wfSMChain_fourthMoment_eventually s htheta1 htheta2] with N hN z
    refine (hN z).trans (le_of_eq ?_)
    dsimp [e, C4, B]
    rw [div_div, sq]
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C4
  have hD : ∀ f ∈ polynomialFunctions,
      Continuous f ∧ Continuous (wfSelectionMutationGenerator s theta1 theta2 f) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.continuous, ?_⟩
    have hp : wfSelectionMutationGenerator s theta1 theta2 (fun z => p.eval z) =
        fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
          (s * z * (1 - z) + (theta1 * (1 - z) - theta2 * z) / 2) * p.derivative.eval z :=
      funext fun z => by rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    rw [hp]
    fun_prop
  exact exists_isMartingaleSolution_of_chains_of_drift
    (fun N => wfSMChain s theta1 theta2 N) (fun N z => ((z : ℕ) : ℝ) / N)
    (fun N => (N : ℝ)) i hy01 tendsto_natCast_atTop_atTop c e hβ hv hq he
    (wfSM_generatorLimit_polynomial s htheta1 htheta2) hD hi

end Rhone.Diffusion
