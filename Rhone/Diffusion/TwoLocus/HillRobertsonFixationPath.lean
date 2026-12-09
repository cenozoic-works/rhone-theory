/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.HillRobertson
public import Rhone.Diffusion.Boundary.ContinuousPathHitting
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Fixation events for the absorbed Hill–Robertson diffusion

Source: durrett2008, §8.3, Theorems 8.14–8.15, pp. 334–336. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal BoundedContinuousFunction

/-- Source: durrett2008, §8.3, equation (8.11) for covariance and (8.13) for drift. -/
structure IsHillRobertsonDiffusionLaw (σ p q : ℝ) (P : Measure C(ℝ≥0, ℝ × ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start : ∀ᵐ w ∂P, w 0 = (p, q)
  mem : ∀ᵐ w ∂P, ∀ t, 0 ≤ (w t).1 ∧ (w t).1 ≤ (w t).2 ∧ (w t).2 ≤ 1
  martingale : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2) →
    ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ × ℝ) →ᵇ ℝ,
        (∫ w, (f (w t).1 (w t).2 - f (w s).1 (w s).2 -
          (∫ u in (s : ℝ)..(t : ℝ), hillRobertsonGenerator σ f (w u.toNNReal).1 (w u.toNNReal).2)) *
            h (fun j => w (r j)) ∂P) = 0

theorem IsHillRobertsonDiffusionLaw.dynkin {σ p q : ℝ} {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : IsHillRobertsonDiffusionLaw σ p q P) :
    ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2) →
      ∀ t : ℝ≥0, (∫ w, f (w t).1 (w t).2 - f (w 0).1 (w 0).2 -
        (∫ u in (0 : ℝ)..(t : ℝ), hillRobertsonGenerator σ f (w u.toNNReal).1 (w u.toNNReal).2) ∂P) = 0 := by
  intro f hf t
  simpa only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] using
    hP.martingale f hf 0 t bot_le 0 Fin.elim0 (fun i => i.elim0) (.const _ 1)

/-- Source: durrett2008, §8.3, Theorems 8.14–8.15. -/
theorem hillRobertson_first_hit_probability_of_boundary_absorption
    {σ p q : ℝ} {P : Measure C(ℝ≥0, ℝ × ℝ)} [IsProbabilityMeasure P]
    (hstart : ∀ᵐ w ∂P, w 0 = (p, q))
    (hmem : ∀ᵐ w ∂P, ∀ t, 0 ≤ (w t).1 ∧ (w t).1 ≤ (w t).2 ∧ (w t).2 ≤ 1)
    (hdynkin : ∀ f : ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2) →
      ∀ t : ℝ≥0, (∫ w, f (w t).1 (w t).2 - f (w 0).1 (w 0).2 -
        (∫ u in (0 : ℝ)..(t : ℝ), hillRobertsonGenerator σ f (w u.toNNReal).1 (w u.toNNReal).2) ∂P) = 0)
    (hhit : ∀ᵐ w ∂P, ∃ t, (w t).1 = 0 ∨ (w t).1 = 1)
    (habs : ∀ᵐ w ∂P, ∀ s t, s ≤ t → ((w s).1 = 0 ∨ (w s).1 = 1) → (w t).1 = (w s).1) :
    P {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0} =
      ENNReal.ofReal (hillRobertsonFixation σ p q) := by
  obtain ⟨f, hf, hfzero, hfnonzero, hgen⟩ := exists_hillRobertsonFixation_contDiff_harmonic σ
  have heq (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : f x y = hillRobertsonFixation σ x y := by
    by_cases hy : y = 0
    · exact hfzero x y hy (le_antisymm (hy ▸ hxy) hx)
    · exact hfnonzero x y hy
  have hzero (x : ℝ) : hillRobertsonFixation σ 0 x = 0 := by
    by_cases hx : x = 0 <;> simp [hillRobertsonFixation, hx]
  have hone : hillRobertsonFixation σ 1 1 = 1 := by simp [hillRobertsonFixation, kimuraFixationFn_one]
  have hbound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      hillRobertsonFixation σ x y ∈ Icc 0 1 := by
    have hy0 := hx.trans hxy
    by_cases h0 : y = 0
    · simp [hillRobertsonFixation, h0]
    have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
    obtain ⟨_, m, _, hm, _, hgeometry⟩ := kimuraFixationFn_geometry σ
    obtain ⟨_, _, hlow, _, hhigh, _⟩ := hgeometry y ⟨hy0, hy⟩
    have hs : kimuraFixationFn σ y ∈ Icc 0 1 := by
      constructor
      · exact (mul_nonneg hm.le hy0).trans hlow
      · exact sub_nonneg.mp ((mul_nonneg hm.le (sub_nonneg.mpr hy)).trans hhigh)
    rw [hillRobertsonFixation, ite_eq_right h0]
    refine ⟨mul_nonneg (div_nonneg hx hy0) hs.1, ?_⟩
    calc
      _ ≤ 1 * kimuraFixationFn σ y := mul_le_mul_of_nonneg_right ((div_le_one hypos).2 hxy) hs.1
      _ ≤ 1 := by simpa only [one_mul] using hs.2
  let E := C(ℝ≥0, ℝ × ℝ)
  let A : Set E := {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ s : ℝ≥0, s ≤ t → (w s).1 ≠ 0}
  have hA : MeasurableSet A := measurableSet_wfFirstOneBeforeZero.preimage
    ((⟨Prod.fst, continuous_fst⟩ : C(ℝ × ℝ, ℝ)).continuous_postcomp.measurable)
  let H (t : ℝ≥0) (w : E) := f (w t).1 (w t).2
  have hHc (t : ℝ≥0) : Continuous (H t) := hf.continuous.comp (continuous_eval_const t)
  have hHN (t : ℝ≥0) : ∀ᵐ w ∂P, ‖H t w‖ ≤ 1 := by
    filter_upwards [hmem] with w hw
    obtain ⟨h0, hab, h1⟩ := hw t
    change ‖f (w t).1 (w t).2‖ ≤ 1
    rw [heq _ _ h0 hab, Real.norm_eq_abs, abs_of_nonneg (hbound _ _ h0 hab h1).1]
    exact (hbound _ _ h0 hab h1).2
  have hInt (t : ℝ≥0) : Integrable (H t) P :=
    (integrable_const (1 : ℝ)).mono' (hHc t).aestronglyMeasurable (hHN t)
  have hmean (t : ℝ≥0) : (∫ w, H t w ∂P) = hillRobertsonFixation σ p q := by
    have he : ∀ᵐ w ∂P, (∫ u in (0 : ℝ)..(t : ℝ),
        hillRobertsonGenerator σ f (w u.toNNReal).1 (w u.toNNReal).2) = 0 := by
      filter_upwards [hmem] with w hw
      simp only [fun u : ℝ => hgen _ _ (hw u.toNNReal).1
        (hw u.toNNReal).2.1 (hw u.toNNReal).2.2, intervalIntegral.integral_zero]
    have heq' : (∫ w, H t w - H 0 w ∂P) = 0 := by
      calc
        _ = ∫ w, f (w t).1 (w t).2 - f (w 0).1 (w 0).2 -
            (∫ u in (0 : ℝ)..(t : ℝ), hillRobertsonGenerator σ f
              (w u.toNNReal).1 (w u.toNNReal).2) ∂P := by
          apply integral_congr_ae
          filter_upwards [he] with w hw
          rw [hw, sub_zero]
        _ = 0 := hdynkin f hf t
    rw [integral_sub (hInt t) (hInt 0), sub_eq_zero] at heq'
    have hstart' : ∀ᵐ w ∂P, H 0 w = hillRobertsonFixation σ p q := by
      filter_upwards [hstart, hmem] with w hw hm
      obtain ⟨h0, hxy, _⟩ := hm 0
      change f (w 0).1 (w 0).2 = _
      rw [heq _ _ h0 hxy, hw]
    rw [heq', integral_congr_ae hstart']
    simp
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => H (n : ℝ≥0) w) atTop
      (𝓝 (A.indicator (fun _ => (1 : ℝ)) w)) := by
    filter_upwards [hhit, habs, hmem] with w hwh hwa hwm
    obtain ⟨t, ht⟩ := hwh
    have hterminal : ∀ᶠ n : ℕ in atTop, (w (n : ℝ≥0)).1 = (w t).1 := by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (eventually_ge_atTop n).mono (fun m hm => hwa t m (hn.trans (by exact_mod_cast hm)) ht)
    have hclose : ∀ᶠ n : ℕ in atTop, H (n : ℝ≥0) w = A.indicator (fun _ => (1 : ℝ)) w := by
      filter_upwards [hterminal] with n hn
      obtain ⟨h0, hxy, h1⟩ := hwm n
      change f (w (n : ℝ≥0)).1 (w (n : ℝ≥0)).2 = _
      rw [heq _ _ h0 hxy]
      rcases ht with ht0 | ht1
      · have wh : w ∉ A := by
          rintro ⟨u, hu, hbefore⟩
          rcases le_total t u with htu | hut
          · exact hbefore t htu ht0
          · have hw := hwa u t hut (Or.inr hu)
            rw [ht0, hu] at hw
            norm_num at hw
        rw [hn, ht0, hzero, indicator_of_notMem wh]
      · have wh : w ∈ A := by
          refine ⟨t, ht1, fun s hs hz => ?_⟩
          have hw := hwa s t hs (Or.inl hz)
          rw [ht1, hz] at hw
          norm_num at hw
        have hq1 : (w (n : ℝ≥0)).2 = 1 := le_antisymm h1 (by simpa [hn, ht1] using hxy)
        rw [hn, ht1, hq1, hone, indicator_of_mem wh]
    exact tendsto_const_nhds.congr' (hclose.mono fun _ hn => hn.symm)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : E => (1 : ℝ))
    (fun n : ℕ => (hHc (n : ℝ≥0)).aestronglyMeasurable) (integrable_const _) (fun n => hHN n) hlim
  have he : (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = hillRobertsonFixation σ p q := by
    have hc : Tendsto (fun n : ℕ => ∫ w, H (n : ℝ≥0) w ∂P) atTop
        (𝓝 (hillRobertsonFixation σ p q)) := by
      rw [show (fun n : ℕ => ∫ w, H (n : ℝ≥0) w ∂P) =
        (fun _ : ℕ => hillRobertsonFixation σ p q) from funext (fun n => hmean n)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconv hc
  have he' : (P A).toReal = hillRobertsonFixation σ p q := by
    rw [integral_indicator hA, setIntegral_const] at he
    simpa only [smul_eq_mul, mul_one, Measure.real] using he
  change P A = _
  rw [← he', ENNReal.ofReal_toReal (measure_ne_top P A)]

end Rhone.Diffusion
