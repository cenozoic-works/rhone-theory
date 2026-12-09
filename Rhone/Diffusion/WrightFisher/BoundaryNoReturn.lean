/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.HistoryDriftMaximal
public import Rhone.Diffusion.WrightFisher.Mutation.BoundaryBarrier

/-!
# No return to zero from a positive state at deterministic time

Source: durrett2008, 7.33, pp. 295–296. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_positive_no_return_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 1 ≤ theta1) (h2 : 0 ≤ theta2) (a : ℝ≥0) :
    ∀ᵐ w ∂P, 0 < w a → ∀ t : ℝ≥0, a ≤ t → 0 < w t := by
  classical
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let c : ℝ := |s|+theta2/2
  have hc : 0 ≤ c := add_nonneg (abs_nonneg s) (div_nonneg h2 (by norm_num))
  have hCut (T : ℝ≥0) (delta : ℝ) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
      ∀ᵐ w ∂P, delta ≤ w a → ∀ u : ℝ≥0, u ≤ T → 0 < w (a+u) := by
    let cut : ℝ → ℝ := fun z => min (max (2*z/delta-1) 0) 1
    have hcut0 (z : ℝ) : 0 ≤ cut z := le_min (le_max_right _ _) zero_le_one
    have hcut1 (z : ℝ) : cut z ≤ 1 := min_le_right _ _
    have hcutc : Continuous cut := by dsimp only [cut]; fun_prop
    let b : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup cut hcutc 1
      (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hcut0 z)]; exact hcut1 z)
    have hb0 (z : ℝ) : 0 ≤ b z := hcut0 z
    have hb1 (z : ℝ) : b z ≤ 1 := hcut1 z
    have hbzero (z : ℝ) (hz : z ≤ delta/2) : b z = 0 := by
      change min (max (2*z/delta-1) 0) 1 = 0
      have hr : 2*z/delta ≤ 1 := (div_le_one hdelta).mpr (by linarith)
      rw [max_eq_right (by linarith : 2*z/delta-1 ≤ 0)]
      exact min_eq_left zero_le_one
    have hbone (z : ℝ) (hz : delta ≤ z) : b z = 1 := by
      change min (max (2*z/delta-1) 0) 1 = 1
      have hr : 2 ≤ 2*z/delta := (le_div_iff₀ hdelta).mpr (by linarith)
      exact min_eq_right ((show 1 ≤ 2*z/delta-1 by linarith).trans (le_max_left _ _))
    let K : ℝ := 1-Real.log (delta/2)
    have hK : 0 ≤ K := by
      have hl : Real.log (delta/2) ≤ 0 := by
        simpa only [Real.log_one] using
          Real.log_le_log (half_pos hdelta) (show delta/2 ≤ 1 by linarith)
      dsimp only [K]
      linarith
    let bad : Set C(ℝ≥0, ℝ) :=
      {w | delta ≤ w a ∧ ∃ u : ℝ≥0, u ≤ T ∧ w (a+u) ≤ 0}
    have hb (n : ℕ) : P bad ≤ ENNReal.ofReal (2*(K+c*T)/((n : ℝ)+1)) := by
      let N : ℝ := (n : ℝ)+1
      have hN : 0 < N := by dsimp only [N]; positivity
      let eps : ℝ := Real.exp (-N)
      have heps : 0 < eps := Real.exp_pos _
      have heps1 : eps ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      obtain ⟨f, hf, hfeq, hfA⟩ :=
        wrightFisher_regularizedLog_barrier s theta1 theta2 eps h1 h2 heps
      have hnon (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ f z := by
        rw [hfeq z hz]
        exact sub_nonneg.mpr (Real.log_le_log (by linarith [hz.1]) (by linarith [hz.2]))
      have hInitial (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : b z*f z ≤ K := by
        by_cases hzd : z ≤ delta/2
        · rw [hbzero z hzd, zero_mul]
          exact hK
        · have hlog1 : Real.log (1+eps) ≤ 1 := by
            have hh := Real.log_le_sub_one_of_pos (show 0 < 1+eps by linarith)
            linarith
          have hlogz : Real.log (delta/2) ≤ Real.log (z+eps) :=
            Real.log_le_log (half_pos hdelta) (by linarith)
          have hfz : f z ≤ K := by
            rw [hfeq z hz]
            dsimp only [K]
            linarith
          exact (mul_le_of_le_one_left (hnon z hz) (hb1 z)).trans hfz
      have hzero : N/2 < f 0 := by
        rw [hfeq 0 (by constructor <;> norm_num), zero_add]
        have hl : 0 ≤ Real.log (1+eps) := Real.log_nonneg (by linarith)
        have he : Real.log eps = -N := Real.log_exp _
        linarith
      have hh := hP.weighted_shift_contDiff_crossing_probability_le f hf c hc hnon hfA
        b hb0 hb1 K hInitial a T (N/2) (by positivity)
      have hm : P bad ≤ P {w | ∃ u : ℝ≥0, u ≤ T ∧
          N/2 < b (w a)*(f (w (a+u))-f (w a))+K} := by
        apply measure_mono_ae
        filter_upwards [hP.mem] with w hw
        rintro ⟨hwa, u, hu, hwu⟩
        have he : w (a+u) = 0 := le_antisymm hwu (hw _).1
        refine ⟨u, hu, ?_⟩
        have hi := hInitial (w a) (hw a)
        rw [hbone (w a) hwa, one_mul] at hi
        rw [hbone (w a) hwa, he, one_mul]
        linarith
      apply (hm.trans hh).trans
      apply ENNReal.ofReal_le_ofReal
      dsimp only [N]
      field_simp
      exact le_rfl
    have hz : P bad = 0 := by
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (2*(K+c*T)/((n : ℝ)+1)))
          atTop (𝓝 0) := by
        have ht' : Tendsto (fun n : ℕ => 2*(K+c*T)/((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) := by
          simpa only [mul_zero, mul_one_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*(K+c*T))
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp ht'
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb) bot_le
    rw [ae_iff]
    simpa only [bad, not_forall, not_imp, not_lt, exists_prop] using hz
  have hAll : ∀ᵐ w ∂P, ∀ n m : ℕ, 1/((n : ℝ)+1) ≤ w a →
      ∀ u : ℝ≥0, u ≤ (m : ℝ≥0) → 0 < w (a+u) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun m =>
      hCut (m : ℝ≥0) (1/((n : ℝ)+1)) (by positivity)
        ((div_le_one (by positivity : 0 < (n : ℝ)+1)).mpr
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  filter_upwards [hAll] with w hw
  intro hwa t hat
  obtain ⟨n, hn⟩ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hwa)).exists
  obtain ⟨m, hm⟩ := exists_nat_ge (t-a)
  have hh := hw n m hn.le (t-a) hm
  simpa only [add_tsub_cancel_of_le hat] using hh

end Rhone.Diffusion
