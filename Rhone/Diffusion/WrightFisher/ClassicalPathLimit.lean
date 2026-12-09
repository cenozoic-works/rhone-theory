/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.ClassicalChain
public import Rhone.Diffusion.BinomialChainMoments
public import Rhone.Diffusion.BinomialChainGeneratorLimit
public import Rhone.Diffusion.WrightFisher.Selection.MutationConvergence

/-!
# The classical selected and mutated Wright–Fisher path limit

Source: lucon2009_selection, Definitions 1.2–1.3, eq. (1)–(2), Lemma 1.1, pp. 1–2. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain Analysis
open scoped NNReal BoundedContinuousFunction

theorem wfClassicalSM_generatorLimit_polynomial
    (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    GeneratorLimit (Sₙ := fun N => Fin (N + 1))
      (fun N => wfClassicalSMChain s theta1 theta2 N) (fun N => (N : ℝ))
      (fun N i => ((i : ℕ) : ℝ) / N)
      (wfSelectionMutationGenerator s theta1 theta2) polynomialFunctions := by
  apply binomialChain_generatorLimit_polynomial
    (fun N => wfClassicalSMChain s theta1 theta2 N)
    (wfClassicalSMProb s theta1 theta2)
    (fun N x hx => wfClassicalSMProb_mem_Icc s theta1 theta2 N hx)
    (fun N i j => rfl)
    (3 * wfSMBound s theta1 theta2)
    (mul_nonneg (by norm_num) (wfSMBound_nonneg s theta1 theta2))
    (wfClassicalSMProb_shift_eventually s htheta1 htheta2)
    s theta1 theta2 (fun N => 4 * wfSMBound s theta1 theta2 ^ 2 / N)
    (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 * wfSMBound s theta1 theta2 + 1)] with N hN x hx
  exact wfClassicalSMProb_drift_error_le s htheta1 htheta2 hx hN

theorem wfClassicalSMChain_pathLaw_tendsto_wrightFisherDiffusion
    (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (F : C(ℝ≥0, ℝ) →ᵇ ℝ) :
    Tendsto (fun N : ℕ =>
      ∫ ω, F (rescaledPath (N : ℝ) fun m => ((ω m : ℕ) : ℝ) / N)
        ∂((wfClassicalSMChain s theta1 theta2 N).pathLaw (i N)))
      atTop (𝓝 (∫ w, F w ∂P)) := by
  have hy01 : ∀ N : ℕ, ∀ z : Fin (N + 1),
      ((z : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro N z
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · exact freq_mem_Icc hN z
  let B := 3 * wfSMBound s theta1 theta2
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (wfSMBound_nonneg s theta1 theta2)
  obtain ⟨hβ0, hv0, hq0⟩ := binomialChain_moment_bounds
    (fun N => wfClassicalSMChain s theta1 theta2 N)
    (wfClassicalSMProb s theta1 theta2)
    (fun N x hx => wfClassicalSMProb_mem_Icc s theta1 theta2 N hx)
    (fun N i j => rfl) B hB (wfClassicalSMProb_shift_eventually s htheta1 htheta2)
  let c := max B (1 / 4 + B ^ 2)
  let C4 := 3 / 2 + 8 * B ^ 4
  let e : ℕ → ℝ := fun N => C4 / N
  have hβ : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      |(wfClassicalSMChain s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) z -
        ((z : ℕ) : ℝ) / N| ≤ c / N := by
    filter_upwards [hβ0] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (le_max_left B (1 / 4 + B ^ 2))
      (Nat.cast_nonneg N))
  have hv : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (wfClassicalSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) z ≤ c / N := by
    filter_upwards [hv0] with N hN z
    exact (hN z).trans (div_le_div_of_nonneg_right (le_max_right B (1 / 4 + B ^ 2))
      (Nat.cast_nonneg N))
  have hq : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (wfClassicalSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) z ≤ e N / N := by
    filter_upwards [hq0] with N hN z
    refine (hN z).trans (le_of_eq ?_)
    dsimp only [e, C4]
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
  exact tendsto_integral_of_chains_of_drift
    (fun N => wfClassicalSMChain s theta1 theta2 N) (fun N z => ((z : ℕ) : ℝ) / N)
    (fun N => (N : ℝ)) i hy01 tendsto_natCast_atTop_atTop c e hβ hv hq he
    (wfClassicalSM_generatorLimit_polynomial s htheta1 htheta2) hD hx hP
    (fun _ hQ => IsWrightFisherSelectionMutationDiffusionLaw.unique
      htheta1 htheta2 hQ hP) F

theorem wfClassicalSMChain_pathLaw_converges
    (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x)) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P ∧
      ∀ F : C(ℝ≥0, ℝ) →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (rescaledPath (N : ℝ) fun m => ((ω m : ℕ) : ℝ) / N)
            ∂((wfClassicalSMChain s theta1 theta2 N).pathLaw (i N)))
          atTop (𝓝 (∫ w, F w ∂P)) := by
  have hy01 : ∀ N : ℕ, ((i N : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · exact freq_mem_Icc hN (i N)
  have hx01 : x ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall hy01)
  obtain ⟨P, hP⟩ := wrightFisherSelectionMutationDiffusionLaw_exists s htheta1 htheta2 hx01
  exact ⟨P, hP, fun F =>
    wfClassicalSMChain_pathLaw_tendsto_wrightFisherDiffusion s htheta1 htheta2 i hx hP F⟩

end Rhone.Diffusion
