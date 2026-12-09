/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.FixationProbability
public import Mathlib.Probability.ConditionalProbability

/-!
# Finite-cylinder density under literal selected fixation conditioning -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction

/--
Source: durrett2008, “Example 7.12”; durrett2008, eq. (7.20)–(7.21), p. 265; durrett2008, “sec. 7.9
opening h-transform transition display”; durrett2008, p. 287. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.integral_cond_first_one_cylinder
    {sigma x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 x P)
    (hx : 0 < x)
    (t : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0)
    (hr : ∀ j, r j ≤ t) (h : (Fin k → ℝ) →ᵇ ℝ) :
    (∫ w, h (fun j => w (r j))
      ∂ProbabilityTheory.cond P wfFirstOneBeforeZero) =
      (∫ w, kimuraFixationFn sigma (w t) *
        h (fun j => w (r j)) ∂P) / kimuraFixationFn sigma x := by
  have := hP.isProbabilityMeasure
  obtain ⟨hsmooth, m, M, hm, _, hgeometry⟩ := kimuraFixationFn_geometry sigma
  have hrange : ∀ z ∈ Icc (0 : ℝ) 1, kimuraFixationFn sigma z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    rcases hgeometry z hz with ⟨_, _, hlo, _, hclo, _⟩
    have hp := mul_nonneg hm.le (sub_nonneg.mpr hz.2)
    exact ⟨(mul_nonneg hm.le hz.1).trans hlo, by linarith only [hp, hclo]⟩
  have hxscale : 0 < kimuraFixationFn sigma x :=
    (mul_pos hm hx).trans_le (hgeometry x hP.start_mem).2.2.1
  let F := wfFirstOneBeforeZero
  have hF : MeasurableSet F := measurableSet_wfFirstOneBeforeZero
  have hmass : P F = ENNReal.ofReal (kimuraFixationFn sigma x) :=
    hP.first_one_before_zero_probability
  have hmasspos : P F ≠ 0 := by
    rw [hmass]
    exact (ENNReal.ofReal_pos.mpr hxscale).ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond P F) :=
    ProbabilityTheory.cond_isProbabilityMeasure hmasspos
  let H : C(ℝ≥0, ℝ) → ℝ := fun w => h (fun j => w (r j))
  let S : ℝ → ℝ := fun z => kimuraFixationFn sigma (clampUnit z)
  have hSc : Continuous S := hsmooth.continuous.comp continuous_clampUnit
  have hSb : ∀ z, ‖S z‖ ≤ 1 := by
    intro z
    have hz := hrange _ (clampUnit_mem z)
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hbound : ∀ u : ℝ≥0, ∀ w : C(ℝ≥0, ℝ), ‖S (w u) * H w‖ ≤ ‖h‖ := by
    intro u w
    calc
      _ ≤ ‖S (w u)‖ * ‖H w‖ := norm_mul_le _ _
      _ ≤ 1 * ‖h‖ := mul_le_mul (hSb _) (hHb _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hweighted : ∀ u : ℝ≥0, Integrable (fun w : C(ℝ≥0, ℝ) => S (w u) * H w) P :=
    fun u => (integrable_const ‖h‖).mono'
      ((hSc.comp (continuous_eval_const u)).mul hHc).aestronglyMeasurable
      (Eventually.of_forall (hbound u))
  have hraw : ∀ u : ℝ≥0, Integrable
      (fun w : C(ℝ≥0, ℝ) => kimuraFixationFn sigma (w u) * H w) P := by
    intro u
    apply (hweighted u).congr
    filter_upwards [hP.mem] with w hw
    simp only [S, clampUnit_of_mem (hw u)]
  have hzero : ∀ z, wfSelectionMutationGenerator sigma 0 0 (kimuraFixationFn sigma) z = 0 :=
    fun z => by
      simpa [wfSelectionMutationGenerator, wfGeneratorSel, mul_assoc] using
        wfGeneratorSel_kimuraFixationFn sigma z
  have hmean : ∀ u : ℝ≥0, t ≤ u →
      (∫ w, S (w u) * H w ∂P) = ∫ w, kimuraFixationFn sigma (w t) * H w ∂P := by
    intro u hu
    have hmart := hP.martingale_contDiff hsmooth t u hu k r hr h
    simp only [hzero, intervalIntegral.integral_zero, sub_zero] at hmart
    change (∫ w, (kimuraFixationFn sigma (w u) - kimuraFixationFn sigma (w t)) * H w ∂P) = 0
      at hmart
    simp_rw [sub_mul] at hmart
    rw [integral_sub (hraw u) (hraw t)] at hmart
    calc
      _ = ∫ w, kimuraFixationFn sigma (w u) * H w ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.mem] with w hw
        simp only [S, clampUnit_of_mem (hw u)]
      _ = _ := sub_eq_zero.mp hmart
  let U : ℕ → ℝ≥0 := fun n => t + (n : ℝ≥0)
  have hfuture : ∀ n, t ≤ U n := fun n => le_add_of_nonneg_right (by positivity)
  have hlimit : ∀ᵐ w ∂P, Tendsto (fun n => S (w (U n))) atTop
      (𝓝 (F.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [hP.boundary_absorbing_ae, hP.boundary_hit_ae] with w ha hh
    have hlate (s : ℝ≥0) (z : ℝ) (hz : ∀ u : ℝ≥0, s ≤ u → w u = z) :
        ∀ᶠ n in atTop, w (U n) = z := by
      obtain ⟨n, hn⟩ := exists_nat_ge s
      filter_upwards [eventually_ge_atTop n] with j hj
      apply hz
      have hnj : (n : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hj
      exact hn.trans (hnj.trans (le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ t from bot_le)))
    by_cases hwF : w ∈ F
    · have hFmem := hwF
      obtain ⟨s, hs, _⟩ := hFmem
      have he := hlate s 1 (fun u hu => ha.2 s u hu hs)
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp only [hn, S, Set.indicator_of_mem hwF,
        clampUnit_of_mem (show (1 : ℝ) ∈ Icc 0 1 by norm_num), kimuraFixationFn_one]
    · obtain ⟨s, hs | hs⟩ := hh
      · have he := hlate s 0 (fun u hu => ha.1 s u hu hs)
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        simp only [hn, S, Set.indicator_of_notMem hwF,
          clampUnit_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num), kimuraFixationFn_zero]
      · exact (hwF ⟨s, hs, fun u hu hzero => by
          have he := ha.1 u s hu hzero
          rw [hs] at he
          exact one_ne_zero he⟩).elim
  have hterminal := tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
    (fun n => (hweighted (U n)).aestronglyMeasurable) (integrable_const ‖h‖)
    (fun n => Eventually.of_forall (hbound (U n)))
    (hlimit.mono fun w hw => hw.mul_const (H w))
  have hpreserved : Tendsto (fun n => ∫ w, S (w (U n)) * H w ∂P) atTop
      (𝓝 (∫ w, kimuraFixationFn sigma (w t) * H w ∂P)) := by
    have he : ∀ n, (∫ w, S (w (U n)) * H w ∂P) =
        ∫ w, kimuraFixationFn sigma (w t) * H w ∂P :=
      fun n => hmean (U n) (hfuture n)
    simpa only [he] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ∫ w, kimuraFixationFn sigma (w t) * H w ∂P) atTop _)
  have hdensity : (∫ w, F.indicator H w ∂P) =
      ∫ w, kimuraFixationFn sigma (w t) * H w ∂P := by
    have he := tendsto_nhds_unique hterminal hpreserved
    calc
      _ = ∫ w, F.indicator (fun _ => (1 : ℝ)) w * H w ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w => by by_cases hw : w ∈ F <;> simp [hw]
      _ = _ := he
  change (∫ w, H w ∂ProbabilityTheory.cond P F) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, hmass,
    ENNReal.toReal_ofReal hxscale.le, smul_eq_mul, ← integral_indicator hF, hdensity]
  exact inv_mul_eq_div _ _

end Rhone.Diffusion
