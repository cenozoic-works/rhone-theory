/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Mutation.BoundaryNonattainment
public import Rhone.Diffusion.WrightFisher.Mutation.BoundaryBarrier
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection

/-!
# Nonattainment of Wright–Fisher boundaries at the critical mutation threshold

Source: durrett2008, 7.33, pp. 295–296. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.lower_boundary_unattainable_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 1 ≤ theta1) (h2 : 0 ≤ theta2) (hx : 0 < x) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < w t := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hxI : x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨w, hw, hw0⟩ := (hP.mem.and hP.start).exists
    simpa only [hw0] using hw 0
  let c : ℝ := |s| + theta2 / 2
  have hc : 0 ≤ c := add_nonneg (abs_nonneg s) (div_nonneg h2 (by norm_num))
  let K : ℝ := 1 - Real.log x
  have hfin (T : ℝ≥0) : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ T → 0 < w t := by
    let bad : Set C(ℝ≥0, ℝ) := {w | ∃ t : ℝ≥0, t ≤ T ∧ w t ≤ 0}
    have hb (n : ℕ) : P bad ≤ ENNReal.ofReal (2 * (K + c*T) / ((n : ℝ)+1)) := by
      let N : ℝ := (n : ℝ)+1
      have hN : 0 < N := by dsimp [N]; positivity
      let eps : ℝ := Real.exp (-N)
      have heps : 0 < eps := Real.exp_pos _
      have heps1 : eps ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      obtain ⟨f, hf, hfeq, hfA⟩ :=
        wrightFisher_regularizedLog_barrier s theta1 theta2 eps h1 h2 heps
      have hnon (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ f z := by
        rw [hfeq z hz]
        exact sub_nonneg.mpr (Real.log_le_log (by linarith [hz.1]) (by linarith [hz.2]))
      have hstart : f x ≤ K := by
        rw [hfeq x hxI]
        have hlog1 : Real.log (1+eps) ≤ 1 := by
          have hh := Real.log_le_sub_one_of_pos (show 0 < 1+eps by linarith)
          linarith
        have hlogx : Real.log x ≤ Real.log (x+eps) := Real.log_le_log hx (by linarith)
        dsimp only [K]
        linarith
      have hzero : N / 2 < f 0 := by
        rw [hfeq 0 (by constructor <;> norm_num), zero_add]
        have hlog : 0 ≤ Real.log (1+eps) := Real.log_nonneg (by linarith)
        have hloge : Real.log eps = -N := Real.log_exp _
        linarith
      have hh := hP.contDiff_crossing_probability_le f hf c hc hnon hfA T (N/2) (by positivity)
      have hm : P bad ≤ P {w | ∃ t : ℝ≥0, t ≤ T ∧ N/2 < f (w t)} := by
        apply measure_mono_ae
        filter_upwards [hP.mem] with w hw
        rintro ⟨t, ht, hwt⟩
        have he : w t = 0 := le_antisymm hwt (hw t).1
        exact ⟨t, ht, he ▸ hzero⟩
      apply (hm.trans hh).trans
      apply ENNReal.ofReal_le_ofReal
      have h := div_le_div_of_nonneg_right (add_le_add_right hstart (c*T)) (by positivity : 0 ≤ N/2)
      calc
        (f x + c*T)/(N/2) ≤ (K+c*T)/(N/2) := by simpa only [add_comm] using h
        _ = 2*(K+c*T)/((n : ℝ)+1) := by
          dsimp only [N]
          field_simp
    have hz : P bad = 0 := by
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (2*(K+c*T)/((n : ℝ)+1))) atTop (𝓝 0) := by
        have ht' : Tendsto (fun n : ℕ => 2*(K+c*T)/((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) := by
          simpa only [mul_zero, mul_one_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*(K+c*T))
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp ht'
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb) bot_le
    rw [ae_iff]
    simpa only [bad, not_forall, not_imp, not_lt, exists_prop] using hz
  have hall : ∀ᵐ w ∂P, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) → 0 < w t :=
    ae_all_iff.mpr fun n => hfin n
  filter_upwards [hall] with w hw
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hw n t hn

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.upper_boundary_unattainable_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h2 : 1 ≤ theta2) (hx : x < 1) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t < 1 := by
  have hr := hP.reflect.lower_boundary_unattainable_ae h2 h1 (by linarith : 0 < 1-x)
  have hap := ae_of_ae_map continuous_wfSMReflectPath.measurable.aemeasurable hr
  filter_upwards [hap] with w hw
  intro t
  have hh := hw t
  change 0 < 1 - w t at hh
  linarith

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.interior_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 1 ≤ theta1) (h2 : 1 ≤ theta2) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [hP.lower_boundary_unattainable_ae h1 (zero_le_one.trans h2) hx.1,
    hP.upper_boundary_unattainable_ae (zero_le_one.trans h1) h2 hx.2] with w hw0 hw1
  exact fun t => ⟨hw0 t, hw1 t⟩

end Rhone.Diffusion
